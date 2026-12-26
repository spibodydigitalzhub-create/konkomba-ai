// Konkomba AI backend: Vercel Go serverless function.
// Chat/translate use the standard library plus Gemini; accounts use
// bcrypt passwords in Postgres (Neon) behind a JWT session cookie.
//
// Endpoints:
//
//	GET  /api/health
//	GET  /api/phrases?source=Taught&search=thank
//	POST /api/chat       {"messages":[{"role":"user","content":"Adoon"}]}
//	POST /api/translate  {"text":"thank you","to":"likpakpaln"}
//	POST /api/auth/signup|login|logout|forgot|reset
//	GET  /api/auth/me
//	GET  /api/conversations/latest
//	POST /api/conversations
//
// Gemini is used only when GEMINI_API_KEY is set in the environment, and is
// fenced to the embedded dictionary. Without a key, or on any Gemini error,
// the pure rule-based dictionary engine answers instead. No key is ever
// accepted from, or returned to, a client.
package handler

import (
	"bytes"
	"context"
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha256"
	"crypto/subtle"
	"database/sql"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"html"
	"io"
	"net/http"
	"net/mail"
	"net/url"
	"os"
	"sort"
	"strings"
	"sync"
	"time"
	"unicode"

	_ "github.com/jackc/pgx/v5/stdlib"
	"golang.org/x/crypto/bcrypt"
)

type Entry struct {
	Likpakpaln    string `json:"likpakpaln"`
	English       string `json:"english"`
	Category      string `json:"category"`
	Note          string `json:"note,omitempty"`
	Source        string `json:"source"`
	Pronunciation string `json:"pronunciation,omitempty"`
}

func sourceRank(s string) int {
	switch strings.ToLower(s) {
	case "taught":
		return 0
	case "bible":
		return 1
	case "online":
		return 2
	case "baasari":
		return 3
	}
	return 4
}

func normalize(s string) string {
	s = strings.ToLower(strings.TrimSpace(s))
	s = strings.ReplaceAll(s, "ɔ", "o")
	s = strings.ReplaceAll(s, "ŋ", "gn")
	s = strings.ReplaceAll(s, "ɛ", "e")
	var b strings.Builder
	lastSpace := false
	for _, r := range s {
		if unicode.IsLetter(r) || unicode.IsDigit(r) {
			b.WriteRune(r)
			lastSpace = false
		} else if !lastSpace {
			b.WriteRune(' ')
			lastSpace = true
		}
	}
	return strings.TrimSpace(b.String())
}

// canonicalQuery normalizes case and punctuation and folds aliases:
// thanks / thankyou / thank u all mean the taught "thank you".
func canonicalQuery(s string) string {
	q := normalize(s)
	q = " " + q + " "
	q = strings.ReplaceAll(q, " thankyou ", " thank you ")
	q = strings.ReplaceAll(q, " thank u ", " thank you ")
	q = strings.ReplaceAll(q, " thanks ", " thank you ")
	return strings.TrimSpace(q)
}

// searchPhrases returns entries matching source (optional) and search
// (optional, matches Likpakpaln or English), authority-ranked:
// exact matches first, then a known phrase inside a longer sentence,
// then the query inside a longer entry; ties break
// Taught > Bible > Online > Baasari.
func searchPhrases(source, search string) []Entry {
	q := canonicalQuery(search)
	padded := " " + q + " "
	type scored struct {
		e     Entry
		score int
	}
	var out []scored
	for _, e := range dictionary {
		if source != "" && !strings.EqualFold(e.Source, source) {
			continue
		}
		score := 0
		if q == "" {
			score = 1
		}
		for _, field := range []string{e.Likpakpaln, e.English} {
			for _, variant := range strings.Split(field, "/") {
				v := normalize(variant)
				if v == "" || q == "" {
					continue
				}
				switch {
				case v == q:
					if score < 1000 {
						score = 1000
					}
				// Partial phrase: known phrase inside a longer
				// sentence, e.g. "please say thank you to her".
				case len(v) >= 3 && strings.Contains(padded, " "+v+" "):
					if s := 500 + len(v); score < s {
						score = s
					}
				// Query inside a longer entry, e.g. "thank".
				case strings.Contains(" "+v+" ", " "+q+" ") || (len(q) >= 4 && strings.Contains(v, q)):
					if score < 300 {
						score = 300
					}
				}
			}
		}
		if score > 0 {
			out = append(out, scored{e, score})
		}
	}
	sort.SliceStable(out, func(i, j int) bool {
		if out[i].score != out[j].score {
			return out[i].score > out[j].score
		}
		if ri, rj := sourceRank(out[i].e.Source), sourceRank(out[j].e.Source); ri != rj {
			return ri < rj
		}
		return out[i].e.Likpakpaln < out[j].e.Likpakpaln
	})
	res := make([]Entry, len(out))
	for i, s := range out {
		res[i] = s.e
	}
	return res
}

func editDistance(a, b string) int {
	ra, rb := []rune(a), []rune(b)
	prev := make([]int, len(rb)+1)
	for j := range prev {
		prev[j] = j
	}
	for i := 1; i <= len(ra); i++ {
		cur := []int{i}
		for j := 1; j <= len(rb); j++ {
			cost := 0
			if ra[i-1] != rb[j-1] {
				cost = 1
			}
			cur = append(cur, min3(cur[j-1]+1, prev[j]+1, prev[j-1]+cost))
		}
		prev = cur
	}
	return prev[len(rb)]
}

func min3(a, b, c int) int {
	m := a
	if b < m {
		m = b
	}
	if c < m {
		m = c
	}
	return m
}

// closest returns near-miss dictionary entries for gentle correction.
func closest(q string, limit int) []Entry {
	q = normalize(q)
	type cand struct {
		e Entry
		d int
	}
	var cs []cand
	for _, e := range dictionary {
		for _, part := range strings.Split(e.Likpakpaln, "/") {
			d := editDistance(q, normalize(part))
			if d > 0 && d <= 2 {
				cs = append(cs, cand{e, d})
				break
			}
		}
	}
	sort.SliceStable(cs, func(i, j int) bool {
		if cs[i].d != cs[j].d {
			return cs[i].d < cs[j].d
		}
		return sourceRank(cs[i].e.Source) < sourceRank(cs[j].e.Source)
	})
	var out []Entry
	seen := map[string]bool{}
	for _, c := range cs {
		if seen[c.e.Likpakpaln] {
			continue
		}
		seen[c.e.Likpakpaln] = true
		out = append(out, c.e)
		if len(out) >= limit {
			break
		}
	}
	return out
}

// describe is the plain chat form: no source label, no dictionary note.
func describe(e Entry) string {
	return fmt.Sprintf("%s — %s.", e.Likpakpaln, strings.TrimRight(e.English, "?.!"))
}

func categoryLesson(cat, label string) string {
	var rows []Entry
	for _, e := range dictionary {
		if e.Category == cat {
			rows = append(rows, e)
		}
	}
	sort.SliceStable(rows, func(i, j int) bool { return sourceRank(rows[i].Source) < sourceRank(rows[j].Source) })
	if len(rows) == 0 {
		return unknownReply(label)
	}
	if len(rows) > 8 {
		rows = rows[:8]
	}
	var b strings.Builder
	b.WriteString(label + ":\n")
	for _, e := range rows {
		b.WriteString("• " + describe(e) + "\n")
	}
	b.WriteString("Ask me any of them, or say quiz me.")
	return b.String()
}

func numbersLesson() string {
	var parts []string
	for _, v := range []string{"1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "20", "100"} {
		for _, e := range dictionary {
			found := false
			for _, variant := range strings.Split(e.English, "/") {
				if normalize(variant) == v {
					parts = append(parts, strings.TrimSpace(strings.Split(e.Likpakpaln, "/")[0])+" = "+v)
					found = true
					break
				}
			}
			if found {
				break
			}
		}
	}
	return "Numbers:\n" + strings.Join(parts, "\n") + "\nSay quiz me to practise."
}

var numWords = map[string]string{
	"one": "1", "two": "2", "three": "3", "four": "4", "five": "5",
	"six": "6", "seven": "7", "eight": "8", "nine": "9", "ten": "10",
	"eleven": "11", "twelve": "12", "thirteen": "13", "fourteen": "14",
	"fifteen": "15", "sixteen": "16", "seventeen": "17", "eighteen": "18",
	"nineteen": "19", "twenty": "20", "hundred": "100", "thousand": "1000",
}

// ruleChat is the offline dictionary engine. It never invents Likpakpaln.
func ruleChat(input string) string {
	text := strings.TrimSpace(input)
	q := canonicalQuery(text)
	if q == "" {
		return "Adoon. Ask me a word in Likpakpaln or English, for example: thank you, Adoon, or what does Ani Litunl mean?"
	}
	// Teach / correction / quiz / help commands.
	if strings.HasPrefix(strings.ToLower(text), "teach:") {
		rest := strings.TrimSpace(text[len("teach:"):])
		if i := strings.Index(rest, "="); i > 0 {
			return "Ani Litunl. I have learned: " + strings.TrimSpace(rest[:i]) + " — " + strings.TrimSpace(rest[i+1:]) + ". (In the app this is remembered on your device.)"
		}
		return "Teach me like this: teach: word = meaning."
	}
	for _, p := range []string{"correct me:", "correct me ", "correct:"} {
		if strings.HasPrefix(strings.ToLower(text), p) {
			target := strings.TrimSpace(text[len(p):])
			if hits := searchPhrases("", target); len(hits) > 0 && normalize(strings.Split(hits[0].Likpakpaln, "/")[0]) == normalize(target) {
				return "That is correct: " + describe(hits[0])
			}
			if near := closest(target, 1); len(near) > 0 {
				return "Did you mean " + strings.TrimSpace(strings.Split(near[0].Likpakpaln, "/")[0]) + "? " + describe(near[0])
			}
			return unknownReply(target)
		}
	}
	switch q {
	case "quiz me", "start quiz", "quiz":
		return "Quiz: What does \"Adoon\" mean? (Reply with the English meaning.)"
	case "help", "menu", "what can you do", "commands":
		return "I can chat in Likpakpaln and English. Try:\n• Adoon / Ni bi men?\n• How do you say thank you?\n• Teach me numbers / family / school / greetings\n• Quiz me\n• Correct me: Adon\n• teach: word = meaning"
	case "what is my name", "do you know my name":
		return "You have not told me yet in this chat. Say: my name is ..."
	}
	if strings.HasPrefix(q, "my name is ") && len(strings.Fields(q)) <= 6 {
		name := strings.TrimSpace(text[strings.Index(strings.ToLower(text), "my name is")+len("my name is"):])
		name = strings.Trim(name, " .!?")
		if name != "" && !map[string]bool{"fine": true, "happy": true, "sad": true, "sick": true, "tired": true}[strings.ToLower(name)] {
			return "Ani Nsen, " + name + ". Welcome. Ni bi men?"
		}
	}
	// Greetings and courtesy, answered from taught entries.
	switch {
	case strings.Contains(" "+q+" ", " thank you "):
		return "Ani Litunl. You are welcome."
	case q == "ani litunl":
		return "Aani Litunl — Thank you. You are welcome."
	case q == "hello" || q == "hi" || q == "hey":
		return "Adoon. Hello. Ni bi men?"
	case q == "adoon" || strings.Contains(q, "good morning"):
		return "Adoon. Good morning. Ni bi men?"
	case q == "ani nwiin" || strings.Contains(q, "good afternoon"):
		return "Ani Nwiin. Good afternoon. Ni bi men?"
	case q == "kijook pua" || q == "ani kijook" || strings.Contains(q, "good evening"):
		return "Kijook pua. Good evening. Ni bi men?"
	case q == "ni soor":
		return "Ni soor — I am better. I am glad you are better. Ani Litunl."
	case strings.Contains(q, "how are you") || strings.Contains(q, "ni bi men") || strings.Contains(q, "awuin bi men") || q == "ngen baa" || q == "a puaa":
		return "Lafe bi. I am fine. Ni bi men? You can reply Lafe bi, or Ni soor — I am better."
	case q == "i am fine" || q == "lafe bi" || q == "ngen bi" || q == "ngem bi" || q == "i am well" || q == "i am okay":
		return "Lafe bi. I am glad you are fine. What shall we learn today?"
	case q == "ani nsen" || q == "welcome":
		return "Ani Nsen. Welcome."
	case strings.Contains(q, "goodbye") || strings.Contains(q, "uwumbor ncheen si"):
		return "Uwumbor Ncheen si. Goodbye. May God accompany you."
	case strings.Contains(q, "your name"):
		return "I am Konkomba AI. Bi yin si mein? What is your name?"
	case strings.Contains(q, "who are you") || strings.Contains(q, "what are you"):
		return "I am Konkomba AI. I can chat with you in Likpakpaln and English, teach you words, and quiz you. Say help to see what I can do."
	}
	// Feelings: only known Likpakpaln, never invented.
	switch {
	case strings.Contains(q, "happy") || strings.Contains(q, "happiness"):
		return "Nmuanor nmuen — Happiness. I am glad you are happy."
	case strings.Contains(q, "sad") || strings.Contains(q, "unhappy"):
		return "I am sorry you feel sad. I do not know the Likpakpaln word for sad yet. Apoppin — Peace. I am here with you."
	case strings.Contains(q, "sick") || strings.Contains(q, "unwell"):
		return "Nbuin — I am sick. I am sorry. Please rest and get care if you need it. Lafe bi — there is health."
	case strings.Contains(q, "sleepy") || strings.Contains(q, "tired"):
		return "Ngen jo mi — I am feeling sleepy. Rest well."
	case strings.Contains(q, "hungry"):
		return "Tijir — food. I do not know the Likpakpaln word for hungry yet."
	case strings.Contains(q, "lonely"):
		return "I am here with you. Njo — my friend. Let us learn a word together: Ani Nsen, welcome."
	}
	// Numbers and lessons by topic.
	if strings.Contains(q, "teach me numbers") || q == "numbers" || q == "count" || strings.Contains(q, "how do you count") {
		return numbersLesson()
	}
	if v, ok := numWords[q]; ok {
		if hits := searchPhrases("", v); len(hits) > 0 {
			return describe(hits[0])
		}
	}
	topics := map[string][2]string{
		"teach me greetings":  {"Greetings", "Greetings"},
		"teach me family":     {"Family", "Family words"},
		"teach me school":     {"School", "School words"},
		"teach me animals":    {"Animals", "Animals"},
		"teach me colours":    {"Colours", "Colours"},
		"teach me colors":     {"Colours", "Colours"},
		"teach me bible":      {"Bible", "Bible words"},
		"teach me daily life": {"Daily Life", "Daily life words"},
		"teach me sentences":  {"Sentences", "Sentences"},
	}
	if t, ok := topics[q]; ok {
		return categoryLesson(t[0], t[1])
	}
	if q == "teach me" || q == "learn likpakpaln" || q == "teach me likpakpaln" {
		return categoryLesson("Greetings", "Let us start with greetings")
	}
	// "what does X mean" / "translate X" / "how do you say X"
	for _, p := range []string{"what does ", "what is ", "translate ", "how do you say ", "meaning of "} {
		if strings.HasPrefix(q, p) {
			rest := strings.TrimSuffix(strings.TrimPrefix(q, p), " mean")
			rest = strings.TrimSuffix(rest, " in konkomba")
			rest = strings.TrimSuffix(rest, " in likpakpaln")
			rest = strings.TrimSuffix(rest, " in english")
			if hits := searchPhrases("", strings.TrimSpace(rest)); len(hits) > 0 {
				return describe(hits[0])
			}
			return unknownReply(strings.TrimSpace(rest))
		}
	}
	// Exact dictionary lookup either direction.
	if hits := searchPhrases("", text); len(hits) > 0 && (normalize(hits[0].Likpakpaln) == q || normalize(hits[0].English) == q) {
		return describe(hits[0])
	}
	// Gentle correction for a near miss.
	if near := closest(text, 3); len(near) > 0 && len(strings.Fields(q)) <= 4 {
		return fmt.Sprintf("Did you mean %s? %s", near[0].Likpakpaln, describe(near[0]))
	}
	// Keyword lookup inside a longer English question.
	if hits := searchPhrases("", text); len(hits) > 0 {
		return describe(hits[0])
	}
	return unknownReply(text)
}

func unknownReply(text string) string {
	msg := fmt.Sprintf("Sorry, I don't know %q yet.", text)
	if near := closest(text, 3); len(near) > 0 {
		var parts []string
		for _, e := range near {
			parts = append(parts, describe(e))
		}
		msg += " Closest I know: " + strings.Join(parts, "; ") + "."
	}
	return msg + " You can teach me with: teach: word = meaning."
}

// ruleTranslate translates by dictionary lookup only.
func ruleTranslate(text, to string) (string, bool) {
	if v, ok := numWords[normalize(text)]; ok && !strings.Contains(strings.ToLower(to), "english") {
		text = v
	}
	hits := searchPhrases("", text)
	if len(hits) == 0 {
		return "", false
	}
	e := hits[0]
	if strings.Contains(strings.ToLower(to), "english") || strings.EqualFold(to, "en") {
		return strings.TrimSpace(strings.Split(e.English, "/")[0]), true
	}
	return strings.TrimSpace(strings.Split(e.Likpakpaln, "/")[0]), true
}

// ruleChatHistory adds name memory and quiz answers from the conversation.
func ruleChatHistory(messages []chatMessage) string {
	if len(messages) == 0 {
		return ruleChat("")
	}
	last := messages[len(messages)-1].Content
	q := canonicalQuery(last)
	if q == "what is my name" || q == "do you know my name" {
		for i := len(messages) - 2; i >= 0; i-- {
			if messages[i].Role != "user" {
				continue
			}
			low := strings.ToLower(messages[i].Content)
			if idx := strings.Index(low, "my name is"); idx >= 0 {
				name := strings.Trim(strings.TrimSpace(messages[i].Content[idx+len("my name is"):]), " .!?")
				if name != "" {
					return "Your name is " + name + "."
				}
			}
		}
	}
	// Quiz: previous assistant asked Quiz: What does "X" mean?
	for i := len(messages) - 2; i >= 0; i-- {
		if messages[i].Role == "assistant" || messages[i].Role == "model" {
			prev := messages[i].Content
			if strings.HasPrefix(prev, "Quiz: What does \"") {
				rest := prev[len("Quiz: What does \""):]
				if j := strings.Index(rest, "\""); j > 0 {
					lik := rest[:j]
					if hits := searchPhrases("", lik); len(hits) > 0 {
						ans := normalize(hits[0].English)
						if q == ans || strings.Contains(" "+ans+" ", " "+q+" ") && len(q) >= 3 {
							return "Correct. " + describe(hits[0]) + " Say quiz me for another."
						}
						return "Not quite. " + describe(hits[0]) + " Say quiz me for another."
					}
				}
			}
			break
		}
	}
	return ruleChat(last)
}

func dictionaryContext() string {
	var b strings.Builder
	for _, e := range searchPhrases("", "") {
		if e.Source == "Baasari" {
			continue
		}
		b.WriteString(fmt.Sprintf("%s = %s [%s]", e.Likpakpaln, e.English, e.Source))
		if e.Note != "" {
			b.WriteString(" (" + e.Note + ")")
		}
		b.WriteString("\n")
	}
	return b.String()
}

func systemPrompt() string {
	return "You are Konkomba AI, a friendly real AI tutor built by Nignantoni Nathaniel Ntefuni, " +
		"a native Likpakpaln speaker from Juashei, under Bimbilla, Ghana. " +
		"CONVERSATION: Talk naturally like a normal AI assistant and friend. Respond to the meaning of what the user said, " +
		"usually in 2 to 4 short sentences, and often end with one simple follow-up question so the conversation continues. " +
		"Reply mainly in the language the user used: if they write English, answer in clear simple English and weave in one or two known Likpakpaln words with their meaning. " +
		"If they write Likpakpaln, reply with known Likpakpaln plus a short English meaning so a learner follows. Never reply with only one unexplained word unless they asked for a single translation. " +
		"STRICT LANGUAGE RULES: For Likpakpaln use ONLY exact words and sentences marked Taught, Bible or Online in the DICTIONARY below. " +
		"Taught entries always win. Do NOT use Baasari entries in chat at all: Baasari is a different dialect and is not Nignantoni's Konkomba. " +
		"NEVER invent, guess, combine or change a Likpakpaln word, spelling or grammar pattern. Do not build new Likpakpaln sentences from separate words. " +
		"If the user asks for a word that is not in the dictionary, say in English: I don't know that word in my Konkomba yet. Then offer a closest known taught word only if one truly exists. " +
		"Examples: thank you is Ani Litunl. Good morning is Adoon. How are you is Ni bi men, and a reply is Lafe bi or Ni soor. " +
		"If the user misspells a known word, gently correct it first, for example: Small correction: Adoon, not Adon. Then continue the conversation. " +
		"Note: gn represents the letter \u014b on Nignantoni's keyboard. " +
		"Plain text only: no markdown, no bold, no emojis. Do NOT mention sources, labels, the dictionary, who taught the words, " +
		"authority ranking or entry counts, unless the user asks about them directly.\n\nDICTIONARY:\n" + dictionaryContext()
}

// Gemini client. Base URL and HTTP client are variables so tests can mock it.
var (
	geminiBaseURL = "https://generativelanguage.googleapis.com/v1beta"
	httpClient    = &http.Client{Timeout: 25 * time.Second}
)

type chatMessage struct {
	Role    string `json:"role"`
	Content string `json:"content"`
}

// cleanEnvValue tolerates keys pasted into Vercel with surrounding
// whitespace or quotes, a common silent cause of Gemini auth failures.
func cleanEnvValue(v string) string {
	v = strings.TrimSpace(v)
	for len(v) >= 2 {
		if (v[0] == '"' && v[len(v)-1] == '"') || (v[0] == '\'' && v[len(v)-1] == '\'') {
			v = strings.TrimSpace(v[1 : len(v)-1])
			continue
		}
		break
	}
	return strings.TrimSpace(v)
}

func geminiModels() []string {
	seen := map[string]bool{}
	var models []string
	for _, m := range []string{cleanEnvValue(os.Getenv("GEMINI_MODEL")), "gemini-3.5-flash-lite", "gemini-3.5-flash", "gemini-2.5-flash"} {
		if m != "" && !seen[m] {
			seen[m] = true
			models = append(models, m)
		}
	}
	return models
}

// geminiErrorReason extracts Google's error message safely: status plus a
// truncated message, with the API key redacted if it ever appears.
func geminiErrorReason(status int, data []byte, key string) string {
	var parsed struct {
		Error struct {
			Code    int    `json:"code"`
			Message string `json:"message"`
			Status  string `json:"status"`
		} `json:"error"`
	}
	msg := ""
	if err := json.Unmarshal(data, &parsed); err == nil {
		msg = strings.TrimSpace(parsed.Error.Message)
		if parsed.Error.Status != "" {
			if msg != "" {
				msg = parsed.Error.Status + ": " + msg
			} else {
				msg = parsed.Error.Status
			}
		}
	}
	if key != "" {
		msg = strings.ReplaceAll(msg, key, "[redacted]")
	}
	msg = strings.Join(strings.Fields(msg), " ")
	if r := []rune(msg); len(r) > 240 {
		msg = string(r[:240]) + "..."
	}
	if msg == "" {
		return fmt.Sprintf("gemini status %d", status)
	}
	return fmt.Sprintf("gemini status %d: %s", status, msg)
}

func geminiReply(ctx context.Context, messages []chatMessage, instruction string) (string, string, error) {
	key := cleanEnvValue(os.Getenv("GEMINI_API_KEY"))
	if key == "" {
		return "", "", fmt.Errorf("no GEMINI_API_KEY configured")
	}
	type part struct {
		Text string `json:"text"`
	}
	type content struct {
		Role  string `json:"role,omitempty"`
		Parts []part `json:"parts"`
	}
	// Gemini expects the conversation to start with a user turn and to
	// alternate roles. The chat history starts with the AI welcome message,
	// so drop leading model turns and merge consecutive same-role turns.
	var contents []content
	for _, m := range messages {
		text := strings.TrimSpace(m.Content)
		if text == "" {
			continue
		}
		role := "user"
		if m.Role == "assistant" || m.Role == "model" {
			role = "model"
		}
		if len(contents) == 0 && role == "model" {
			continue
		}
		if n := len(contents); n > 0 && contents[n-1].Role == role {
			contents[n-1].Parts[0].Text += "\n\n" + text
			continue
		}
		contents = append(contents, content{Role: role, Parts: []part{{Text: text}}})
	}
	if len(contents) == 0 {
		return "", "", fmt.Errorf("no user message to send to gemini")
	}
	payload := map[string]any{
		"systemInstruction": map[string]any{"parts": []part{{Text: instruction}}},
		"contents":          contents,
		"generationConfig": map[string]any{
			"temperature":     0.7,
			"maxOutputTokens": 800,
		},
	}
	body, _ := json.Marshal(payload)

	models := geminiModels()
	var lastErr error
	for i, model := range models {
		url := geminiBaseURL + "/models/" + model + ":generateContent"
		req, err := http.NewRequestWithContext(ctx, http.MethodPost, url, bytes.NewReader(body))
		if err != nil {
			return "", model, err
		}
		req.Header.Set("Content-Type", "application/json")
		req.Header.Set("x-goog-api-key", key)
		resp, err := httpClient.Do(req)
		if err != nil {
			return "", model, err
		}
		data, _ := io.ReadAll(io.LimitReader(resp.Body, 1<<20))
		resp.Body.Close()
		if resp.StatusCode != http.StatusOK {
			lastErr = fmt.Errorf("%s", geminiErrorReason(resp.StatusCode, data, key))
			// A wrong/unavailable model name is worth retrying on the next
			// model; auth, quota and server errors are not.
			if (resp.StatusCode == http.StatusBadRequest || resp.StatusCode == http.StatusNotFound) && i < len(models)-1 {
				continue
			}
			return "", model, lastErr
		}
		var parsed struct {
			Candidates []struct {
				Content struct {
					Parts []part `json:"parts"`
				} `json:"content"`
			} `json:"candidates"`
		}
		if err := json.Unmarshal(data, &parsed); err != nil {
			return "", model, err
		}
		var sb strings.Builder
		if len(parsed.Candidates) > 0 {
			for _, pt := range parsed.Candidates[0].Content.Parts {
				sb.WriteString(pt.Text)
			}
		}
		reply := strings.TrimSpace(sb.String())
		if reply == "" {
			return "", model, fmt.Errorf("empty gemini reply")
		}
		return reply, model, nil
	}
	return "", models[len(models)-1], lastErr
}

// ---------------------------------------------------------------------------
// Accounts: Go password backend.
//
// Email/password accounts are handled here, in Go, never in the browser.
// Passwords are bcrypt-hashed (cost 12) and stored in Postgres (Neon free
// tier) reached only through the DATABASE_URL environment variable. A
// successful sign-in sets an HttpOnly, Secure, SameSite=Lax cookie carrying
// an HS256 JWT signed with AUTH_SECRET; no token, password or hash is ever
// returned to a client or written to a log. Guest chat never depends on any
// of this: when DATABASE_URL or AUTH_SECRET is missing, the account
// endpoints answer 503 and chat/health keep working exactly as before.
// ---------------------------------------------------------------------------

const (
	authCookieName   = "konkomba_session"
	authCookieMaxAge = 30 * 24 * time.Hour
	bcryptCost       = 12
	resetTokenTTL    = time.Hour
	resetLinkBase    = "https://konkomba-ai-gbvu.vercel.app/?reset="
)

// dummyBcryptHash is a real cost-12 bcrypt hash of a random throwaway
// password. Login compares against it when the email is unknown, so an
// unknown email takes the same time as a wrong password.
const dummyBcryptHash = "$2a$12$cANuxAJ8l.3GMlAEqYgqpuAqoH3azYT1oPaUji25/hR.1/MDaMbAS"

var (
	errAuthNotConfigured    = errors.New("accounts are being connected")
	errUserExists           = errors.New("user already exists")
	errUserNotFound         = errors.New("user not found")
	errNoConversation       = errors.New("no conversation")
	errResetTokenInvalid    = errors.New("reset token invalid or expired")
	errInvalidCredentials   = errors.New("invalid credentials")
	errAuthStoreUnavailable = errors.New("account store unavailable")
)

type authUser struct {
	ID           string
	Name         string
	Email        string
	PasswordHash string
	CreatedAt    time.Time
}

// publicUser is the only user shape ever sent to a client.
func publicUser(u authUser) map[string]any {
	return map[string]any{"id": u.ID, "name": u.Name, "email": u.Email}
}

type conversationRecord struct {
	ID        string
	UserID    string
	Title     string
	Messages  []chatMessage
	UpdatedAt time.Time
}

func publicConversation(c conversationRecord) map[string]any {
	msgs := c.Messages
	if msgs == nil {
		msgs = []chatMessage{}
	}
	return map[string]any{
		"id":        c.ID,
		"title":     c.Title,
		"messages":  msgs,
		"updatedAt": c.UpdatedAt.UTC().Format(time.RFC3339),
	}
}

type passwordResetRecord struct {
	TokenHash string
	UserID    string
	ExpiresAt time.Time
}

// authStore is the persistence boundary. Production uses Postgres; tests
// substitute an in-memory store through authStoreOverride.
type authStore interface {
	CreateUser(ctx context.Context, u authUser) error
	UserByEmail(ctx context.Context, email string) (authUser, error)
	UserByID(ctx context.Context, id string) (authUser, error)
	CreatePasswordReset(ctx context.Context, rec passwordResetRecord) error
	// ResetPassword atomically consumes the token (single use, unexpired)
	// and sets the new password hash.
	ResetPassword(ctx context.Context, tokenHash, newPasswordHash string, now time.Time) error
	LatestConversation(ctx context.Context, userID string) (conversationRecord, error)
	UpsertLatestConversation(ctx context.Context, rec conversationRecord) (conversationRecord, error)
}

// authStoreOverride is set only by tests.
var authStoreOverride authStore

func authDatabaseURL() string { return cleanEnvValue(os.Getenv("DATABASE_URL")) }
func authSecret() string      { return cleanEnvValue(os.Getenv("AUTH_SECRET")) }

// authConfigured reports whether accounts can work at all. It reveals only
// a boolean, never a value.
func authConfigured() bool {
	if authStoreOverride != nil {
		return authSecret() != ""
	}
	return authDatabaseURL() != "" && authSecret() != ""
}

var (
	pgMu        sync.Mutex
	pgCached    *postgresStore
	pgCachedKey string
)

// getAuthStore returns the test store when injected, otherwise a cached
// Postgres store. The cache key is a hash of the connection string so the
// secret itself is never kept as a map key or logged.
func getAuthStore(ctx context.Context) (authStore, error) {
	if authStoreOverride != nil {
		if authSecret() == "" {
			return nil, errAuthNotConfigured
		}
		return authStoreOverride, nil
	}
	dsn := authDatabaseURL()
	if dsn == "" || authSecret() == "" {
		return nil, errAuthNotConfigured
	}
	sum := sha256.Sum256([]byte(dsn))
	key := hex.EncodeToString(sum[:])
	pgMu.Lock()
	defer pgMu.Unlock()
	if pgCached != nil && pgCachedKey == key {
		return pgCached, nil
	}
	db, err := sql.Open("pgx", dsn)
	if err != nil {
		return nil, errAuthStoreUnavailable
	}
	db.SetMaxOpenConns(4)
	db.SetMaxIdleConns(1)
	db.SetConnMaxLifetime(5 * time.Minute)
	store := &postgresStore{db: db}
	pingCtx, cancel := context.WithTimeout(ctx, 8*time.Second)
	defer cancel()
	if err := db.PingContext(pingCtx); err != nil {
		_ = db.Close()
		return nil, errAuthStoreUnavailable
	}
	if err := store.ensureSchema(pingCtx); err != nil {
		_ = db.Close()
		return nil, errAuthStoreUnavailable
	}
	if pgCached != nil {
		_ = pgCached.db.Close()
	}
	pgCached = store
	pgCachedKey = key
	return store, nil
}

type postgresStore struct{ db *sql.DB }

func (s *postgresStore) ensureSchema(ctx context.Context) error {
	const schema = `
CREATE TABLE IF NOT EXISTS users (
	id TEXT PRIMARY KEY,
	name TEXT NOT NULL,
	email TEXT NOT NULL UNIQUE,
	password_hash TEXT NOT NULL,
	created_at TIMESTAMPTZ NOT NULL DEFAULT now()
);
CREATE TABLE IF NOT EXISTS conversations (
	id TEXT PRIMARY KEY,
	user_id TEXT NOT NULL REFERENCES users(id) ON DELETE CASCADE,
	title TEXT NOT NULL DEFAULT 'New chat',
	messages JSONB NOT NULL DEFAULT '[]'::jsonb,
	updated_at TIMESTAMPTZ NOT NULL DEFAULT now()
);
CREATE INDEX IF NOT EXISTS conversations_user_updated_idx
	ON conversations (user_id, updated_at DESC);
CREATE TABLE IF NOT EXISTS password_resets (
	token_hash TEXT PRIMARY KEY,
	user_id TEXT NOT NULL REFERENCES users(id) ON DELETE CASCADE,
	expires_at TIMESTAMPTZ NOT NULL,
	used_at TIMESTAMPTZ
);
CREATE INDEX IF NOT EXISTS password_resets_user_idx
	ON password_resets (user_id);`
	_, err := s.db.ExecContext(ctx, schema)
	return err
}

func isUniqueViolation(err error) bool {
	return err != nil && strings.Contains(err.Error(), "duplicate key")
}

func (s *postgresStore) CreateUser(ctx context.Context, u authUser) error {
	_, err := s.db.ExecContext(ctx,
		`INSERT INTO users (id, name, email, password_hash, created_at)
		 VALUES ($1, $2, $3, $4, $5)`,
		u.ID, u.Name, u.Email, u.PasswordHash, u.CreatedAt)
	if isUniqueViolation(err) {
		return errUserExists
	}
	return err
}

func scanUser(row interface{ Scan(dest ...any) error }) (authUser, error) {
	var u authUser
	err := row.Scan(&u.ID, &u.Name, &u.Email, &u.PasswordHash, &u.CreatedAt)
	if errors.Is(err, sql.ErrNoRows) {
		return authUser{}, errUserNotFound
	}
	return u, err
}

func (s *postgresStore) UserByEmail(ctx context.Context, email string) (authUser, error) {
	return scanUser(s.db.QueryRowContext(ctx,
		`SELECT id, name, email, password_hash, created_at FROM users WHERE email = $1`, email))
}

func (s *postgresStore) UserByID(ctx context.Context, id string) (authUser, error) {
	return scanUser(s.db.QueryRowContext(ctx,
		`SELECT id, name, email, password_hash, created_at FROM users WHERE id = $1`, id))
}

func (s *postgresStore) CreatePasswordReset(ctx context.Context, rec passwordResetRecord) error {
	_, err := s.db.ExecContext(ctx,
		`INSERT INTO password_resets (token_hash, user_id, expires_at) VALUES ($1, $2, $3)`,
		rec.TokenHash, rec.UserID, rec.ExpiresAt)
	return err
}

func (s *postgresStore) ResetPassword(ctx context.Context, tokenHash, newPasswordHash string, now time.Time) error {
	tx, err := s.db.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer func() { _ = tx.Rollback() }()
	var userID string
	err = tx.QueryRowContext(ctx,
		`UPDATE password_resets SET used_at = $2
		 WHERE token_hash = $1 AND used_at IS NULL AND expires_at > $2
		 RETURNING user_id`, tokenHash, now).Scan(&userID)
	if errors.Is(err, sql.ErrNoRows) {
		return errResetTokenInvalid
	}
	if err != nil {
		return err
	}
	if _, err := tx.ExecContext(ctx,
		`UPDATE users SET password_hash = $2 WHERE id = $1`, userID, newPasswordHash); err != nil {
		return err
	}
	// Any other outstanding reset links for this user die with the reset.
	if _, err := tx.ExecContext(ctx,
		`UPDATE password_resets SET used_at = $2
		 WHERE user_id = $1 AND used_at IS NULL`, userID, now); err != nil {
		return err
	}
	return tx.Commit()
}

func (s *postgresStore) LatestConversation(ctx context.Context, userID string) (conversationRecord, error) {
	var c conversationRecord
	var raw []byte
	err := s.db.QueryRowContext(ctx,
		`SELECT id, user_id, title, messages, updated_at FROM conversations
		 WHERE user_id = $1 ORDER BY updated_at DESC LIMIT 1`, userID).
		Scan(&c.ID, &c.UserID, &c.Title, &raw, &c.UpdatedAt)
	if errors.Is(err, sql.ErrNoRows) {
		return conversationRecord{}, errNoConversation
	}
	if err != nil {
		return conversationRecord{}, err
	}
	if len(raw) > 0 {
		if err := json.Unmarshal(raw, &c.Messages); err != nil {
			return conversationRecord{}, err
		}
	}
	return c, nil
}

func (s *postgresStore) UpsertLatestConversation(ctx context.Context, rec conversationRecord) (conversationRecord, error) {
	raw, err := json.Marshal(rec.Messages)
	if err != nil {
		return conversationRecord{}, err
	}
	tx, err := s.db.BeginTx(ctx, nil)
	if err != nil {
		return conversationRecord{}, err
	}
	defer func() { _ = tx.Rollback() }()
	// Serialize saves for one user so two tabs cannot insert two "latest"
	// rows at the same moment.
	if _, err := tx.ExecContext(ctx, `SELECT pg_advisory_xact_lock(hashtext($1))`, rec.UserID); err != nil {
		return conversationRecord{}, err
	}
	var existingID string
	err = tx.QueryRowContext(ctx,
		`SELECT id FROM conversations WHERE user_id = $1 ORDER BY updated_at DESC LIMIT 1`,
		rec.UserID).Scan(&existingID)
	switch {
	case err == nil:
		rec.ID = existingID
		err = tx.QueryRowContext(ctx,
			`UPDATE conversations SET title = $2, messages = $3, updated_at = $4
			 WHERE id = $1 RETURNING updated_at`,
			rec.ID, rec.Title, string(raw), rec.UpdatedAt).Scan(&rec.UpdatedAt)
		if err != nil {
			return conversationRecord{}, err
		}
	case errors.Is(err, sql.ErrNoRows):
		if rec.ID == "" {
			rec.ID = newUUID()
		}
		err = tx.QueryRowContext(ctx,
			`INSERT INTO conversations (id, user_id, title, messages, updated_at)
			 VALUES ($1, $2, $3, $4, $5) RETURNING updated_at`,
			rec.ID, rec.UserID, rec.Title, string(raw), rec.UpdatedAt).Scan(&rec.UpdatedAt)
		if err != nil {
			return conversationRecord{}, err
		}
	default:
		return conversationRecord{}, err
	}
	if err := tx.Commit(); err != nil {
		return conversationRecord{}, err
	}
	return rec, nil
}

// --- Validation and small helpers ---

func normalizeEmail(raw string) (string, bool) {
	email := strings.ToLower(strings.TrimSpace(raw))
	if email == "" || len(email) > 254 || strings.ContainsAny(email, " \t\r\n") {
		return "", false
	}
	addr, err := mail.ParseAddress(email)
	if err != nil || addr.Address != email {
		return "", false
	}
	at := strings.LastIndex(email, "@")
	if at < 1 || !strings.Contains(email[at+1:], ".") {
		return "", false
	}
	return email, true
}

func validName(raw string) (string, bool) {
	name := strings.Join(strings.Fields(raw), " ")
	if name == "" || len([]rune(name)) > 80 {
		return "", false
	}
	for _, r := range name {
		if unicode.IsControl(r) {
			return "", false
		}
	}
	return name, true
}

// validPassword enforces 8..72 bytes. 72 is bcrypt's own input limit;
// longer passwords would be silently truncated by bcrypt, so reject them.
func validPassword(pw string) bool {
	return len(pw) >= 8 && len(pw) <= 72
}

func newUUID() string {
	var b [16]byte
	if _, err := rand.Read(b[:]); err != nil {
		// crypto/rand failing is effectively impossible; fall back to time
		// so account creation still works rather than crashing.
		n := time.Now().UnixNano()
		for i := range b {
			b[i] = byte(n >> (8 * (i % 8)))
		}
	}
	b[6] = (b[6] & 0x0f) | 0x40
	b[8] = (b[8] & 0x3f) | 0x80
	return fmt.Sprintf("%x-%x-%x-%x-%x", b[0:4], b[4:6], b[6:8], b[8:10], b[10:16])
}

func decodeJSONBody(w http.ResponseWriter, r *http.Request, limit int64, dst any) bool {
	dec := json.NewDecoder(io.LimitReader(r.Body, limit))
	dec.DisallowUnknownFields()
	if err := dec.Decode(dst); err != nil {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "invalid JSON body"})
		return false
	}
	return true
}

// sameOriginPost rejects cross-origin POSTs to account endpoints. The
// session cookie is SameSite=Lax, and this is the second lock on the door.
func sameOriginPost(r *http.Request) bool {
	origin := r.Header.Get("Origin")
	if origin == "" {
		return true
	}
	u, err := url.Parse(origin)
	return err == nil && u.Host == r.Host
}

func requireJSONPost(w http.ResponseWriter, r *http.Request) bool {
	if r.Method != http.MethodPost {
		writeJSON(w, http.StatusMethodNotAllowed, map[string]any{"error": "POST only"})
		return false
	}
	if !sameOriginPost(r) {
		writeJSON(w, http.StatusForbidden, map[string]any{"error": "cross-origin request refused"})
		return false
	}
	if ct := r.Header.Get("Content-Type"); ct != "" && !strings.HasPrefix(ct, "application/json") {
		writeJSON(w, http.StatusUnsupportedMediaType, map[string]any{"error": "send JSON"})
		return false
	}
	return true
}

// --- JWT session cookie (HS256, standard library HMAC) ---

type sessionClaims struct {
	Subject   string `json:"sub"`
	Name      string `json:"name"`
	Email     string `json:"email"`
	IssuedAt  int64  `json:"iat"`
	ExpiresAt int64  `json:"exp"`
}

func signSession(u authUser, now time.Time) (string, error) {
	secret := authSecret()
	if secret == "" {
		return "", errAuthNotConfigured
	}
	header, _ := json.Marshal(map[string]string{"alg": "HS256", "typ": "JWT"})
	claims, _ := json.Marshal(sessionClaims{
		Subject:   u.ID,
		Name:      u.Name,
		Email:     u.Email,
		IssuedAt:  now.Unix(),
		ExpiresAt: now.Add(authCookieMaxAge).Unix(),
	})
	enc := base64.RawURLEncoding
	unsigned := enc.EncodeToString(header) + "." + enc.EncodeToString(claims)
	mac := hmac.New(sha256.New, []byte(secret))
	mac.Write([]byte(unsigned))
	return unsigned + "." + enc.EncodeToString(mac.Sum(nil)), nil
}

func verifySession(token string, now time.Time) (sessionClaims, error) {
	secret := authSecret()
	if secret == "" {
		return sessionClaims{}, errAuthNotConfigured
	}
	parts := strings.Split(token, ".")
	if len(parts) != 3 {
		return sessionClaims{}, errInvalidCredentials
	}
	enc := base64.RawURLEncoding
	headerRaw, err := enc.DecodeString(parts[0])
	if err != nil {
		return sessionClaims{}, errInvalidCredentials
	}
	var header struct {
		Alg string `json:"alg"`
	}
	if err := json.Unmarshal(headerRaw, &header); err != nil || header.Alg != "HS256" {
		return sessionClaims{}, errInvalidCredentials
	}
	sig, err := enc.DecodeString(parts[2])
	if err != nil {
		return sessionClaims{}, errInvalidCredentials
	}
	mac := hmac.New(sha256.New, []byte(secret))
	mac.Write([]byte(parts[0] + "." + parts[1]))
	if subtle.ConstantTimeCompare(sig, mac.Sum(nil)) != 1 {
		return sessionClaims{}, errInvalidCredentials
	}
	claimsRaw, err := enc.DecodeString(parts[1])
	if err != nil {
		return sessionClaims{}, errInvalidCredentials
	}
	var claims sessionClaims
	if err := json.Unmarshal(claimsRaw, &claims); err != nil {
		return sessionClaims{}, errInvalidCredentials
	}
	if claims.Subject == "" || claims.ExpiresAt <= now.Unix() {
		return sessionClaims{}, errInvalidCredentials
	}
	return claims, nil
}

func setSessionCookie(w http.ResponseWriter, u authUser) error {
	now := time.Now()
	token, err := signSession(u, now)
	if err != nil {
		return err
	}
	http.SetCookie(w, &http.Cookie{
		Name:     authCookieName,
		Value:    token,
		Path:     "/",
		Expires:  now.Add(authCookieMaxAge),
		MaxAge:   int(authCookieMaxAge / time.Second),
		HttpOnly: true,
		Secure:   true,
		SameSite: http.SameSiteLaxMode,
	})
	return nil
}

func clearSessionCookie(w http.ResponseWriter) {
	http.SetCookie(w, &http.Cookie{
		Name:     authCookieName,
		Value:    "",
		Path:     "/",
		Expires:  time.Unix(0, 0),
		MaxAge:   -1,
		HttpOnly: true,
		Secure:   true,
		SameSite: http.SameSiteLaxMode,
	})
}

// sessionUser resolves the cookie to a real stored user, so a deleted
// account or a forged cookie never passes.
func sessionUser(ctx context.Context, store authStore, r *http.Request) (authUser, error) {
	cookie, err := r.Cookie(authCookieName)
	if err != nil || cookie.Value == "" {
		return authUser{}, errInvalidCredentials
	}
	claims, err := verifySession(cookie.Value, time.Now())
	if err != nil {
		return authUser{}, err
	}
	user, err := store.UserByID(ctx, claims.Subject)
	if err != nil {
		return authUser{}, errInvalidCredentials
	}
	return user, nil
}

// authStoreOr503 resolves the store or writes the honest 503. Account
// endpoints never leak why the store is unavailable.
func authStoreOr503(w http.ResponseWriter, r *http.Request) (authStore, bool) {
	store, err := getAuthStore(r.Context())
	if err != nil {
		writeJSON(w, http.StatusServiceUnavailable, map[string]any{"error": "Accounts are being connected"})
		return nil, false
	}
	return store, true
}

func authRateLimitOr429(w http.ResponseWriter, r *http.Request, bucket string) bool {
	// Stricter than the general limit: 10 attempts per 15 minutes per IP
	// per account endpoint.
	if rateLimitedBucket(r, "auth:"+bucket, 10, 15*time.Minute) {
		writeJSON(w, http.StatusTooManyRequests, map[string]any{"error": "Too many attempts. Wait a few minutes and try again."})
		return false
	}
	return true
}

// --- Account endpoints ---

func handleAuthSignup(w http.ResponseWriter, r *http.Request) {
	if !requireJSONPost(w, r) {
		return
	}
	if !authRateLimitOr429(w, r, "signup") {
		return
	}
	store, ok := authStoreOr503(w, r)
	if !ok {
		return
	}
	var req struct {
		Name     string `json:"name"`
		Email    string `json:"email"`
		Password string `json:"password"`
	}
	if !decodeJSONBody(w, r, 16<<10, &req) {
		return
	}
	name, nameOK := validName(req.Name)
	if !nameOK {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "Enter your name."})
		return
	}
	email, emailOK := normalizeEmail(req.Email)
	if !emailOK {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "Enter a valid email address."})
		return
	}
	if !validPassword(req.Password) {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "Password must be at least 8 characters."})
		return
	}
	hash, err := bcrypt.GenerateFromPassword([]byte(req.Password), bcryptCost)
	if err != nil {
		writeJSON(w, http.StatusInternalServerError, map[string]any{"error": "Could not create your account. Try again."})
		return
	}
	user := authUser{
		ID:           newUUID(),
		Name:         name,
		Email:        email,
		PasswordHash: string(hash),
		CreatedAt:    time.Now().UTC(),
	}
	if err := store.CreateUser(r.Context(), user); err != nil {
		if errors.Is(err, errUserExists) {
			writeJSON(w, http.StatusConflict, map[string]any{"error": "This email already has an account. Sign in instead."})
			return
		}
		writeJSON(w, http.StatusServiceUnavailable, map[string]any{"error": "Accounts are being connected"})
		return
	}
	if err := setSessionCookie(w, user); err != nil {
		writeJSON(w, http.StatusServiceUnavailable, map[string]any{"error": "Accounts are being connected"})
		return
	}
	writeJSON(w, http.StatusCreated, map[string]any{"user": publicUser(user)})
}

func handleAuthLogin(w http.ResponseWriter, r *http.Request) {
	if !requireJSONPost(w, r) {
		return
	}
	if !authRateLimitOr429(w, r, "login") {
		return
	}
	store, ok := authStoreOr503(w, r)
	if !ok {
		return
	}
	var req struct {
		Email    string `json:"email"`
		Password string `json:"password"`
	}
	if !decodeJSONBody(w, r, 16<<10, &req) {
		return
	}
	email, emailOK := normalizeEmail(req.Email)
	// One generic error for unknown email and wrong password alike, and a
	// dummy bcrypt comparison for unknown emails so timing matches.
	invalid := func() {
		writeJSON(w, http.StatusUnauthorized, map[string]any{"error": "Email or password is not correct."})
	}
	if !emailOK || len(req.Password) > 72 {
		_ = bcrypt.CompareHashAndPassword([]byte(dummyBcryptHash), []byte(req.Password))
		invalid()
		return
	}
	user, err := store.UserByEmail(r.Context(), email)
	if err != nil {
		_ = bcrypt.CompareHashAndPassword([]byte(dummyBcryptHash), []byte(req.Password))
		invalid()
		return
	}
	if bcrypt.CompareHashAndPassword([]byte(user.PasswordHash), []byte(req.Password)) != nil {
		invalid()
		return
	}
	if err := setSessionCookie(w, user); err != nil {
		writeJSON(w, http.StatusServiceUnavailable, map[string]any{"error": "Accounts are being connected"})
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{"user": publicUser(user)})
}

func handleAuthLogout(w http.ResponseWriter, r *http.Request) {
	if !requireJSONPost(w, r) {
		return
	}
	clearSessionCookie(w)
	if _, ok := authStoreOr503(w, r); !ok {
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{"ok": true})
}

func handleAuthMe(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		writeJSON(w, http.StatusMethodNotAllowed, map[string]any{"error": "GET only"})
		return
	}
	store, ok := authStoreOr503(w, r)
	if !ok {
		return
	}
	user, err := sessionUser(r.Context(), store, r)
	if err != nil {
		writeJSON(w, http.StatusUnauthorized, map[string]any{"error": "Not signed in", "user": nil})
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{"user": publicUser(user)})
}

// passwordResetSender delivers the reset link. It is a variable so tests
// can capture the token without sending real email. Production sends via
// Brevo only when BREVO_API_KEY and AUTH_FROM_EMAIL are set; otherwise it
// quietly does nothing and the endpoint still answers generically.
var passwordResetSender = sendBrevoResetEmail

func sendBrevoResetEmail(ctx context.Context, user authUser, token string) error {
	apiKey := cleanEnvValue(os.Getenv("BREVO_API_KEY"))
	from := cleanEnvValue(os.Getenv("AUTH_FROM_EMAIL"))
	if apiKey == "" || from == "" {
		return nil
	}
	link := resetLinkBase + url.QueryEscape(token)
	payload := map[string]any{
		"sender":  map[string]any{"name": "Konkomba AI", "email": from},
		"to":      []map[string]any{{"email": user.Email, "name": user.Name}},
		"subject": "Reset your Konkomba AI password",
		"textContent": "Adoon " + user.Name + ",\n\n" +
			"Use this link within 1 hour to choose a new Konkomba AI password:\n" + link + "\n\n" +
			"If you did not ask for this, ignore this email. Your password stays the same.\n\n" +
			"Konkomba AI, by Spibody Digitalz Hub. Building from scratch.",
		"htmlContent": "<p>Adoon " + html.EscapeString(user.Name) + ",</p>" +
			"<p>Use this link within 1 hour to choose a new Konkomba AI password:</p>" +
			"<p><a href=\"" + html.EscapeString(link) + "\">Reset your password</a></p>" +
			"<p>If you did not ask for this, ignore this email. Your password stays the same.</p>" +
			"<p>Konkomba AI, by Spibody Digitalz Hub. Building from scratch.</p>",
	}
	body, _ := json.Marshal(payload)
	req, err := http.NewRequestWithContext(ctx, http.MethodPost,
		"https://api.brevo.com/v3/smtp/email", bytes.NewReader(body))
	if err != nil {
		return err
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set("Accept", "application/json")
	req.Header.Set("api-key", apiKey)
	client := &http.Client{Timeout: 10 * time.Second}
	resp, err := client.Do(req)
	if err != nil {
		return err
	}
	defer resp.Body.Close()
	_, _ = io.Copy(io.Discard, io.LimitReader(resp.Body, 64<<10))
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return fmt.Errorf("brevo status %d", resp.StatusCode)
	}
	return nil
}

func handleAuthForgot(w http.ResponseWriter, r *http.Request) {
	if !requireJSONPost(w, r) {
		return
	}
	if !authRateLimitOr429(w, r, "forgot") {
		return
	}
	store, ok := authStoreOr503(w, r)
	if !ok {
		return
	}
	var req struct {
		Email string `json:"email"`
	}
	if !decodeJSONBody(w, r, 16<<10, &req) {
		return
	}
	// Always the same answer, whether or not the account exists.
	generic := func() {
		writeJSON(w, http.StatusOK, map[string]any{
			"ok":      true,
			"message": "If an account exists for that email, a reset link is on its way.",
		})
	}
	email, emailOK := normalizeEmail(req.Email)
	if !emailOK {
		generic()
		return
	}
	user, err := store.UserByEmail(r.Context(), email)
	if err != nil {
		generic()
		return
	}
	raw := make([]byte, 32)
	if _, err := rand.Read(raw); err != nil {
		generic()
		return
	}
	token := base64.RawURLEncoding.EncodeToString(raw)
	sum := sha256.Sum256([]byte(token))
	rec := passwordResetRecord{
		TokenHash: hex.EncodeToString(sum[:]),
		UserID:    user.ID,
		ExpiresAt: time.Now().Add(resetTokenTTL).UTC(),
	}
	if err := store.CreatePasswordReset(r.Context(), rec); err != nil {
		generic()
		return
	}
	// A mail failure must not reveal that the account exists, and the
	// token is never logged.
	_ = passwordResetSender(r.Context(), user, token)
	generic()
}

func handleAuthReset(w http.ResponseWriter, r *http.Request) {
	if !requireJSONPost(w, r) {
		return
	}
	if !authRateLimitOr429(w, r, "reset") {
		return
	}
	store, ok := authStoreOr503(w, r)
	if !ok {
		return
	}
	var req struct {
		Token    string `json:"token"`
		Password string `json:"password"`
	}
	if !decodeJSONBody(w, r, 16<<10, &req) {
		return
	}
	if !validPassword(req.Password) {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "Password must be at least 8 characters."})
		return
	}
	token := strings.TrimSpace(req.Token)
	if token == "" || len(token) > 128 {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "This reset link is invalid or has expired. Ask for a new one."})
		return
	}
	hash, err := bcrypt.GenerateFromPassword([]byte(req.Password), bcryptCost)
	if err != nil {
		writeJSON(w, http.StatusInternalServerError, map[string]any{"error": "Could not reset your password. Try again."})
		return
	}
	sum := sha256.Sum256([]byte(token))
	err = store.ResetPassword(r.Context(), hex.EncodeToString(sum[:]), string(hash), time.Now().UTC())
	if errors.Is(err, errResetTokenInvalid) {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "This reset link is invalid or has expired. Ask for a new one."})
		return
	}
	if err != nil {
		writeJSON(w, http.StatusServiceUnavailable, map[string]any{"error": "Accounts are being connected"})
		return
	}
	// Resetting signs out any existing session on this device; the user
	// signs in fresh with the new password.
	clearSessionCookie(w)
	writeJSON(w, http.StatusOK, map[string]any{"ok": true, "message": "Password updated. Sign in with your new password."})
}

func handleConversationLatest(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodGet {
		writeJSON(w, http.StatusMethodNotAllowed, map[string]any{"error": "GET only"})
		return
	}
	store, ok := authStoreOr503(w, r)
	if !ok {
		return
	}
	user, err := sessionUser(r.Context(), store, r)
	if err != nil {
		writeJSON(w, http.StatusUnauthorized, map[string]any{"error": "Not signed in"})
		return
	}
	conv, err := store.LatestConversation(r.Context(), user.ID)
	if errors.Is(err, errNoConversation) {
		writeJSON(w, http.StatusOK, map[string]any{"conversation": nil})
		return
	}
	if err != nil {
		writeJSON(w, http.StatusServiceUnavailable, map[string]any{"error": "Accounts are being connected"})
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{"conversation": publicConversation(conv)})
}

func handleConversationSave(w http.ResponseWriter, r *http.Request) {
	if !requireJSONPost(w, r) {
		return
	}
	store, ok := authStoreOr503(w, r)
	if !ok {
		return
	}
	user, err := sessionUser(r.Context(), store, r)
	if err != nil {
		writeJSON(w, http.StatusUnauthorized, map[string]any{"error": "Not signed in"})
		return
	}
	var req struct {
		Title    string        `json:"title"`
		Messages []chatMessage `json:"messages"`
	}
	if !decodeJSONBody(w, r, 256<<10, &req) {
		return
	}
	if len(req.Messages) == 0 {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "send messages"})
		return
	}
	if len(req.Messages) > 100 {
		req.Messages = req.Messages[len(req.Messages)-100:]
	}
	messages := make([]chatMessage, 0, len(req.Messages))
	for _, m := range req.Messages {
		role := "assistant"
		if m.Role == "user" {
			role = "user"
		}
		content := strings.TrimSpace(m.Content)
		if content == "" {
			continue
		}
		if len(content) > 8000 {
			content = content[:8000]
		}
		messages = append(messages, chatMessage{Role: role, Content: content})
	}
	if len(messages) == 0 {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "send messages"})
		return
	}
	title := strings.Join(strings.Fields(req.Title), " ")
	if title == "" {
		for _, m := range messages {
			if m.Role == "user" {
				title = m.Content
				break
			}
		}
	}
	if r := []rune(title); len(r) > 80 {
		title = string(r[:80])
	}
	if title == "" {
		title = "New chat"
	}
	saved, err := store.UpsertLatestConversation(r.Context(), conversationRecord{
		UserID:    user.ID,
		Title:     title,
		Messages:  messages,
		UpdatedAt: time.Now().UTC(),
	})
	if err != nil {
		writeJSON(w, http.StatusServiceUnavailable, map[string]any{"error": "Accounts are being connected"})
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{"conversation": publicConversation(saved)})
}

// Basic per-IP rate limit, best effort in memory. The general limit
// protects chat/translate; account endpoints use stricter buckets.
var (
	rateMu   sync.Mutex
	rateHits = map[string][]time.Time{}
)

func clientIP(r *http.Request) string {
	ip := r.Header.Get("X-Forwarded-For")
	if i := strings.Index(ip, ","); i >= 0 {
		ip = ip[:i]
	}
	ip = strings.TrimSpace(ip)
	if ip == "" {
		ip = r.RemoteAddr
	}
	return ip
}

func rateLimitedBucket(r *http.Request, bucket string, limit int, window time.Duration) bool {
	key := bucket + "|" + clientIP(r)
	now := time.Now()
	cutoff := now.Add(-window)
	rateMu.Lock()
	defer rateMu.Unlock()
	var recent []time.Time
	for _, t := range rateHits[key] {
		if t.After(cutoff) {
			recent = append(recent, t)
		}
	}
	recent = append(recent, now)
	rateHits[key] = recent
	if len(rateHits) > 5000 {
		rateHits = map[string][]time.Time{key: recent}
	}
	return len(recent) > limit
}

func rateLimited(r *http.Request) bool {
	return rateLimitedBucket(r, "general", 30, time.Minute)
}

func writeJSON(w http.ResponseWriter, status int, v any) {
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(v)
}

func counts() map[string]int {
	c := map[string]int{"total": len(dictionary)}
	for _, e := range dictionary {
		c[strings.ToLower(e.Source)]++
	}
	return c
}

// Handler is the Vercel entry point. Routing is by path suffix so it works
// behind the vercel.json rewrite and when run locally.
func Handler(w http.ResponseWriter, r *http.Request) {
	w.Header().Set("Access-Control-Allow-Origin", "*")
	w.Header().Set("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
	w.Header().Set("Access-Control-Allow-Headers", "Content-Type")
	w.Header().Set("X-Content-Type-Options", "nosniff")
	w.Header().Set("Referrer-Policy", "no-referrer")
	w.Header().Set("Cache-Control", "no-store")
	if r.Method == http.MethodOptions {
		w.WriteHeader(http.StatusNoContent)
		return
	}
	if rateLimited(r) {
		writeJSON(w, http.StatusTooManyRequests, map[string]any{"error": "rate limit exceeded, try again in a minute"})
		return
	}
	path := r.URL.Path
	switch {
	case strings.HasSuffix(path, "/health") || path == "/api" || path == "/":
		writeJSON(w, http.StatusOK, map[string]any{
			"ok": true, "service": "konkomba-ai-go",
			"geminiConfigured": cleanEnvValue(os.Getenv("GEMINI_API_KEY")) != "",
			"authConfigured":   authConfigured(),
			"counts":           counts(),
			"authority":        "Taught > Bible > Online > Baasari",
		})
	case strings.HasSuffix(path, "/auth/signup"):
		handleAuthSignup(w, r)
	case strings.HasSuffix(path, "/auth/login"):
		handleAuthLogin(w, r)
	case strings.HasSuffix(path, "/auth/logout"):
		handleAuthLogout(w, r)
	case strings.HasSuffix(path, "/auth/me"):
		handleAuthMe(w, r)
	case strings.HasSuffix(path, "/auth/forgot"):
		handleAuthForgot(w, r)
	case strings.HasSuffix(path, "/auth/reset"):
		handleAuthReset(w, r)
	case strings.HasSuffix(path, "/conversations/latest"):
		handleConversationLatest(w, r)
	case strings.HasSuffix(path, "/conversations"):
		handleConversationSave(w, r)
	case strings.HasSuffix(path, "/phrases"):
		if r.Method != http.MethodGet {
			writeJSON(w, http.StatusMethodNotAllowed, map[string]any{"error": "GET only"})
			return
		}
		entries := searchPhrases(r.URL.Query().Get("source"), r.URL.Query().Get("search"))
		writeJSON(w, http.StatusOK, map[string]any{"count": len(entries), "entries": entries})
	case strings.HasSuffix(path, "/chat"):
		handleChat(w, r)
	case strings.HasSuffix(path, "/translate"):
		handleTranslate(w, r)
	default:
		writeJSON(w, http.StatusNotFound, map[string]any{"error": "not found", "endpoints": []string{"/api/health", "/api/phrases", "/api/chat", "/api/translate", "/api/auth/signup", "/api/auth/login", "/api/auth/logout", "/api/auth/me", "/api/auth/forgot", "/api/auth/reset", "/api/conversations/latest", "/api/conversations"}})
	}
}

func handleChat(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		writeJSON(w, http.StatusMethodNotAllowed, map[string]any{"error": "POST only"})
		return
	}
	var req struct {
		Message  string        `json:"message"`
		Messages []chatMessage `json:"messages"`
	}
	if err := json.NewDecoder(io.LimitReader(r.Body, 1<<20)).Decode(&req); err != nil {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "invalid JSON body"})
		return
	}
	if req.Message != "" && len(req.Messages) == 0 {
		req.Messages = []chatMessage{{Role: "user", Content: req.Message}}
	}
	if len(req.Messages) == 0 {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "send message or messages"})
		return
	}
	if len(req.Messages) > 20 {
		req.Messages = req.Messages[len(req.Messages)-20:]
	}
	for _, m := range req.Messages {
		if len(m.Content) > 2000 {
			writeJSON(w, http.StatusBadRequest, map[string]any{"error": "message too long (max 2000 characters)"})
			return
		}
	}
	if strings.TrimSpace(req.Messages[len(req.Messages)-1].Content) == "" {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "send a non-empty message"})
		return
	}
	_ = req.Messages[len(req.Messages)-1].Content
	reply, model, err := geminiReply(r.Context(), req.Messages, systemPrompt())
	if err == nil {
		writeJSON(w, http.StatusOK, map[string]any{"reply": reply, "mode": "gemini", "model": model})
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{"reply": ruleChatHistory(req.Messages), "mode": "rule-based", "fallbackReason": err.Error()})
}

func handleTranslate(w http.ResponseWriter, r *http.Request) {
	if r.Method != http.MethodPost {
		writeJSON(w, http.StatusMethodNotAllowed, map[string]any{"error": "POST only"})
		return
	}
	var req struct {
		Text string `json:"text"`
		To   string `json:"to"`
		From string `json:"from"`
	}
	if err := json.NewDecoder(io.LimitReader(r.Body, 1<<20)).Decode(&req); err != nil || strings.TrimSpace(req.Text) == "" || len(req.Text) > 2000 {
		writeJSON(w, http.StatusBadRequest, map[string]any{"error": "send text"})
		return
	}
	if req.To == "" {
		req.To = "likpakpaln"
	}
	instruction := systemPrompt() + "\nTranslate the user text to " + req.To +
		" using only dictionary words. Reply with the translation only, no labels or notes. " +
		"If any needed word is not in the dictionary, say simply that you don't know it yet."
	reply, model, err := geminiReply(r.Context(), []chatMessage{{Role: "user", Content: req.Text}}, instruction)
	if err == nil {
		writeJSON(w, http.StatusOK, map[string]any{"translation": reply, "mode": "gemini", "model": model})
		return
	}
	if tr, ok := ruleTranslate(req.Text, req.To); ok {
		writeJSON(w, http.StatusOK, map[string]any{"translation": tr, "mode": "rule-based", "entries": searchPhrases("", req.Text), "fallbackReason": err.Error()})
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{"translation": "", "mode": "rule-based", "reply": unknownReply(req.Text), "fallbackReason": err.Error()})
}

// Code generated from Nignantoni dictionary (271 entries) plus Baasari phrasebook. DO NOT EDIT BY HAND.
// Authority ranking: Taught > Bible > Online > Baasari.

var dictionary = []Entry{
	{Likpakpaln: "Adoon / Ndoo pua", English: "Good morning", Category: "Greetings", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ani Nwiin", English: "Good afternoon", Category: "Greetings", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Kijook pua / Ani Kijook", English: "Good evening", Category: "Greetings", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ngen baa?", English: "Are you fine? / Is there sleep?", Category: "Greetings", Note: "Ngen = sleep", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ngen", English: "sleep", Category: "Greetings", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ngen jo mi", English: "I am feeling sleepy", Category: "Greetings", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Lafe bi", English: "There is health / I am fine", Category: "Greetings", Note: "Reply to a greeting", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ngen bi", English: "I'm fine", Category: "Greetings", Note: "Variant reply to a greeting, alongside Lafe bi", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ngem bi", English: "I'm fine", Category: "Greetings", Note: "Variant reply to a greeting, alongside Lafe bi", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "A puaa?", English: "Are you fine? / Are you okay?", Category: "Greetings", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ni bi men / Awuin bi men", English: "How are you?", Category: "Greetings", Note: "Awuin = your body (A-wu-in). Literally: how is your body?", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ni soor", English: "better / I am better", Category: "Greetings", Note: "Reply when asked Ni bi men (how are you)", Source: "Taught", Pronunciation: "nee sohr"},
	{Likpakpaln: "Awuin", English: "your body", Category: "Greetings", Note: "Pronounced A-wu-in", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ani Litunl", English: "Thank you", Category: "Greetings", Note: "Pronounced li-tu-nl", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ani Nsen", English: "Welcome", Category: "Greetings", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Uwumbor Ncheen si", English: "Goodbye", Category: "Greetings", Note: "Literally: May God accompany you", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ngangn si", English: "Please", Category: "Greetings", Note: "Pronounced n-gan-gn si", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Gafrra / Gafara", English: "Sorry", Category: "Greetings", Note: "Pronunciation varies among Konkombas", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "mm / ehn (sound)", English: "Yes", Category: "Greetings", Note: "A sound, not a written word", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "nn nn (sound) / Debii", English: "No", Category: "Greetings", Note: "A sound; Debii adopted from Twi", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Uwumbor", English: "God", Category: "Greetings", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "N-nah", English: "my mother", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Anah", English: "your mother", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ntii", English: "my father", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Atii", English: "your father", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nbeel / Nbel", English: "my brother", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Abel", English: "your brother", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "N-ninpken", English: "my sister", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Aninkpen", English: "your sister", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Uja / Uninja", English: "man", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Upii / Uninpu", English: "woman", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "N-yaja", English: "my grandfather", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Yaja", English: "grandfather", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ayaja", English: "your grandpa", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "N-yah", English: "my grandmother", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ayah", English: "your grandma", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ubu", English: "child / kid", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Njo / Njua", English: "my friend", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ajua", English: "your friend", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Jo / Jua", English: "friend", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "nbaa", English: "1", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "nle", English: "2", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "ntaa", English: "3", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "n-naa", English: "4", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "ngmoo", English: "5", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "nluu", English: "6", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "nluil", English: "7", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "n-niin", English: "8", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "nwe", English: "9", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "kipik / kipuik", English: "10", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "kipuik ni ubaa", English: "11", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "kipuik ni bile", English: "12", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "kipuik ni bitaa", English: "13", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "kipuik ni binaa", English: "14", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "kipuik ni bigmo", English: "15", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "kipuik ni bilu", English: "16", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "kipuik ni beluil", English: "17", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "kipuik ni biniin", English: "18", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "kipuik ni biwe", English: "19", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "nmonlku", English: "20", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Sikuul", English: "school", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Sikuul abinbim", English: "school life", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nbinbim", English: "life", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ngben", English: "book", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Uwonmol / Umomok", English: "teacher", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Usikuulbu", English: "student", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Bem / Bei", English: "learn", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Kanl / Ken / Kam", English: "read", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Gman / Gmam", English: "write", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Lidichanl", English: "house", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Tijir", English: "food", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "N-nyin / N-nyuin", English: "water", Category: "School", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nla si / Ngee si / N-neen si", English: "I love you", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Bi yin si mein / men / main", English: "What is your name?", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Bi yin mi kee Nathaniel / Mayinbil nsen Nathaniel", English: "My name is Nathaniel", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Achala bu?", English: "Where are you going?", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ncha sikuul a", English: "I am going to school", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Uwumbor nbin abu / apu", English: "God bless you", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Uwumbor bin", English: "God has blessed", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Yesu a marwin", English: "Merry Christmas", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Usapuan", English: "Lady", Category: "People", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Usen usapuan", English: "She is a lady", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nla si pam", English: "I love you so much", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Amu la maa?", English: "Do you love me too?", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ncha church asori", English: "I am going to church", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nwiin", English: "day", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Iwiin", English: "days", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Udin", English: "enemy", Category: "People", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Kiwankuk", English: "animal", Category: "Animals", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Timovnawen", English: "Something coming from bush", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ndaan", English: "drink", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ugno", English: "Goat", Category: "Animals", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Upi", English: "Sheep", Category: "Animals", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Una", English: "Cow", Category: "Animals", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ugber", English: "Pig", Category: "Animals", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nweja", English: "uncle (mother's brother)", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ntowa", English: "uncle (father's brother)", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nnawa", English: "Aunty (mother's sister)", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Npuv", English: "Aunty (father's sister)", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "A la kpu", English: "You will die", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ujov", English: "Fowl", Category: "Animals", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Unayuk", English: "Thief", Category: "People", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Udagov", English: "Prostitute", Category: "People", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Uwanmer", English: "beggar", Category: "People", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Udidiv", English: "follower", Category: "People", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ufanyur", English: "Smoker", Category: "People", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Lichakiti gen", English: "go and sleep", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Tibunbun", English: "Sickness", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nbuin", English: "I am sick", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nimo", English: "It's sweet / it's fine", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nimo pam", English: "It is very sweet", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Apuv", English: "You are old", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "A boin", English: "You are dirty", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nibonbon", English: "black", Category: "Colours", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nimanman", English: "red", Category: "Colours", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nikusoon", English: "green", Category: "Colours", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ndiyuin", English: "yellow", Category: "Colours", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nkuk", English: "100 / hundred", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Lichur", English: "thousand", Category: "Numbers", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Bisaa", English: "food", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ji Tijir", English: "eat food", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nmuanor nmuen", English: "Happiness", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Apoppin", English: "Peace", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Tijikar", English: "food", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Tiyikpir", English: "hair", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ujikpicher", English: "Barber", Category: "People", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Litunl", English: "work", Category: "Daily Life", Note: "Ani Litunl = thank you", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ukosal", English: "Hen", Category: "Animals", Note: "Female fowl", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ukoja", English: "He-cock (rooster)", Category: "Animals", Note: "Male fowl", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ukulo", English: "fowl / chicken (general name for all)", Category: "Animals", Note: "General name for all fowl", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ukoninkpel", English: "Chicken", Category: "Animals", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nban ke n-yor si uninpu", English: "I want to marry you as my wife", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nban ke n-yor si upii", English: "I want to marry you as my wife", Category: "Sentences", Note: "Variant of: Nban ke n-yor si uninpu", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Likul", English: "hoe", Category: "Daily Life", Note: "Taught variant; online spelling: Likuul", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Unyi", English: "crocodile", Category: "Animals", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Utakpaja", English: "lizard", Category: "Animals", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Npuan", English: "strength", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ala mala chala?", English: "Where are you in hurry to?", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Mala", English: "fast / hurry", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Gna mala", English: "hurry up / be fast", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Lichinl", English: "yard", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Lininbasanl", English: "Mercy", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ndindan", English: "my Lord", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ubua", English: "dog", Category: "Animals", Note: "Taught; online word: Kiboko", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ubonyindan", English: "someone who likes talking about people's matter", Category: "People", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Chapin", English: "forgiveness", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Chapin mi", English: "forgive me", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ayil kaa gnen", English: "you aren't lucky", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ukpi", English: "someone died", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Unyaan", English: "good one", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Tiwanyan", English: "good thing", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Tibonyan", English: "good matter / good talk", Category: "Daily Life", Note: "Also a person's name", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Asun a?", English: "Have you forgotten?", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Dicha", English: "forget", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Dilii", English: "leave it", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Licha", English: "leave", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nchal", English: "my husband", Category: "Family", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ntakpopuan", English: "motivation", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ngna baa?", English: "What did I do?", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ngna men", English: "what do I do", Category: "Sentences", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Lisibil", English: "insult", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Limobunl", English: "word", Category: "Daily Life", Note: "Bible spelling: limɔboln", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nyun", English: "time", Category: "Daily Life", Note: "", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Uwumbor Atuun", English: "God's Angel", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Kinimbogn", English: "devil", Category: "Bible", Note: "Taught by Nignantoni; Bible form: kinimbɔŋ", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nteetsakpin", English: "a big forest", Category: "Bible", Note: "Taught by Nignantoni; Bible form: nteersakpiin", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Aajapuan", English: "your son", Category: "Bible", Note: "Taught by Nignantoni; Bible form: aajapɔɔn", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Gnitakpal", English: "stones", Category: "Bible", Note: "Taught by Nignantoni; singular: Litakpal = stone. Bible form: ŋitakpal", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Tijikaar", English: "food", Category: "Bible", Note: "Taught by Nignantoni; variant of Tijikar", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Unii / Unul", English: "person", Category: "Bible", Note: "Taught by Nignantoni; Bible form: unii", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Limofal", English: "nose / life", Category: "Bible", Note: "Taught by Nignantoni; both meanings: nose, and life. Bible form: limɔfal", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Mob", English: "end", Category: "Bible", Note: "Taught by Nignantoni; Bible form: mɔb", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Lik", English: "look", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Joo", English: "holding", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Pak", English: "respect", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ligongoln / Liganganl", English: "drum", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nmaal", English: "family", Category: "Bible", Note: "Taught by Nignantoni; Bible form: aamaal = your family", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Aamaal", English: "your family", Category: "Bible", Note: "Taught by Nignantoni; Nmaal = family", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Aayaabil", English: "your son's child / grandchild", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ponn", English: "new", Category: "Bible", Note: "Taught by Nignantoni; Bible form: ponn", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ubor", English: "King", Category: "Bible", Note: "Taught by Nignantoni; Bible form: ubɔr", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Aachal", English: "your husband", Category: "Bible", Note: "Taught by Nignantoni; Nchal = my husband", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Aanileekoo", English: "the chosen one", Category: "Bible", Note: "Taught by Nignantoni; example: Uwumbor aanileekoo Kristo = God's chosen one, Christ", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Lipuul", English: "stomach / pregnancy", Category: "Bible", Note: "Taught by Nignantoni; also referred to as pregnancy: aakpa lipuul = you are pregnant", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Aafuur", English: "you rested", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Uninyaan", English: "a good person", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Inimoon / Inimuaan", English: "shy / shyness", Category: "Bible", Note: "Taught by Nignantoni; Bible form: inimɔɔn", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Tibor", English: "talk", Category: "Bible", Note: "Taught by Nignantoni; Bible form: tibɔr", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Bui / Lein", English: "said", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Aatign", English: "your land", Category: "Bible", Note: "Taught by Nignantoni; Bible form: aatiŋ (gn = ŋ)", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Gnun", English: "head", Category: "Bible", Note: "Taught by Nignantoni; Bible form: ŋun (gn = ŋ)", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Muk", English: "worried", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Kaal", English: "sit", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Yidaan", English: "head / leader", Category: "Bible", Note: "Taught by Nignantoni; Uyidaan = headmaster, head of state", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Aanib", English: "your people", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Koo", English: "entered", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Gnaan", English: "that", Category: "Bible", Note: "Taught by Nignantoni; example: aanib gnaan = that your people (those people of yours)", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Doon", English: "lay down", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Ipiin", English: "gift", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Salmaa", English: "gold", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Tulalee / Tubalee", English: "perfume", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Nsan", English: "path", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Kun", English: "went home", Category: "Bible", Note: "Taught by Nignantoni", Source: "Taught", Pronunciation: ""},
	{Likpakpaln: "Linuul", English: "yam", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Chapiln", English: "forgive", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Da", English: "buy", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Kpe", English: "add", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Falaa", English: "suffering", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Gaa", English: "take", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Gbi", English: "dig", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Haali", English: "even", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Ipii", English: "sheep (plural)", Category: "Animals", Note: "Plural; taught singular: Upi. Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Kijuk", English: "knife", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Kiyiik", English: "calabash", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Lafee", English: "health", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Limual", English: "river", Category: "Nature", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Ngaan / Ŋaan", English: "cook / boil", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Lijol", English: "mountain / plateau / highland", Category: "Nature", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Mok / Mɔk", English: "show / teach", Category: "School", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Ipaar", English: "benefit / profit", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Kisaak", English: "farm", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Litakpaal", English: "stone / rock", Category: "Nature", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Likuul", English: "hoe", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Liyimbil", English: "name", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Nlan", English: "song", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Busu", English: "tree", Category: "Nature", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Nyaan", English: "salt", Category: "Daily Life", Note: "Source: Wikipedia", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Unil", English: "person", Category: "People", Note: "Source: Terraverba", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Dinimbil", English: "eye", Category: "Body", Note: "Source: Terraverba", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Ditafal", English: "ear", Category: "Body", Note: "Source: Terraverba", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Dimonfal", English: "nose", Category: "Body", Note: "Source: Terraverba", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Dilimbil", English: "tongue", Category: "Body", Note: "Source: Terraverba", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Fatiku", English: "blood", Category: "Body", Note: "Source: Terraverba", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Dikpabil", English: "bone", Category: "Body", Note: "Source: Terraverba", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Kiboko", English: "dog", Category: "Animals", Note: "Source: Terraverba", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Ujom", English: "fish", Category: "Animals", Note: "Source: Terraverba", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Ubopɔɔn", English: "baby", Category: "People", Note: "Source: Zosha", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Ubijabo", English: "boy", Category: "People", Note: "Source: Zosha", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Upiibo", English: "girl", Category: "People", Note: "Source: Zosha", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Saafii", English: "key", Category: "Daily Life", Note: "Source: Zosha", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Ji / Jin", English: "to eat", Category: "Daily Life", Note: "Taught phrase: Ji Tijir = eat food. Source: Zosha", Source: "Online", Pronunciation: ""},
	{Likpakpaln: "Uwumbɔr", English: "God (Bible spelling)", Category: "Bible", Note: "Bible spelling; taught form: Uwumbor", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Yesu", English: "Jesus", Category: "Bible", Note: "Confirmed by Nignantoni", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Kristo", English: "Christ", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Yesu Kristo", English: "Jesus Christ", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Uwumbɔr aagbaŋ", English: "God's book / the Bible", Category: "Bible", Note: "Title of the Likpakpaln Bible", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Kigbaŋ", English: "book", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Binib", English: "people", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Dulnyaa", English: "world / earth", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Paacham", English: "heaven", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Uwumbɔr aanaan", English: "God's kingdom", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Tibɔnyaan", English: "good news", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Mpɔɔn", English: "power / strength", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Waadidiliib", English: "his disciples", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Kinipaak", English: "crowd", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Matiu", English: "Matthew", Category: "Bible", Note: "Bible book name", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Mak", English: "Mark", Category: "Bible", Note: "Bible book name", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Luk", English: "Luke", Category: "Bible", Note: "Bible book name", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Jɔnn", English: "John", Category: "Bible", Note: "Bible name", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Piita", English: "Peter", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Pɔɔl", English: "Paul", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Mari", English: "Mary", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Josef", English: "Joseph", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Jerusalem", English: "Jerusalem", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Galilee", English: "Galilee", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Babiloŋ", English: "Babylon", Category: "Bible", Note: "", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Tite Uwumbɔr", English: "Our Father (God)", Category: "Bible", Note: "Lord's Prayer", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "cha saanaan dan", English: "Thy kingdom come", Category: "Bible", Note: "Lord's Prayer", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Tiin timi din aawiin aajikaar", English: "Give us today our daily bread", Category: "Bible", Note: "Lord's Prayer", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Cha timi aatunwanbir pinn timi", English: "Forgive us our sins", Category: "Bible", Note: "Lord's Prayer", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Taa cha ti kan ntɔŋ", English: "Lead us not into temptation", Category: "Bible", Note: "Lord's Prayer", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Uwumbɔr aanyoor bi bi pu", English: "God's blessing is on them", Category: "Bible", Note: "Beatitudes (Matthew 5)", Source: "Bible", Pronunciation: ""},
	{Likpakpaln: "Mbɔɔti / Mbo", English: "Hello / Greetings", Category: "Greetings", Note: "A widely used everyday greeting; tone and spelling vary slightly across Konkomba communities.", Source: "Baasari", Pronunciation: "mm-BAW-tee / mm-BOH"},
	{Likpakpaln: "N-kpakpaan, ni bu ni ki?", English: "Good morning, how did you wake up?", Category: "Greetings", Note: "Traditional morning inquiry asking about the well-being of the household.", Source: "Baasari", Pronunciation: "n-kpah-KPAHN, nee boo nee kee"},
	{Likpakpaln: "A bu ni ki?", English: "How are you?", Category: "Greetings", Note: "Friendly singular check-in used in daily conversation.", Source: "Baasari", Pronunciation: "ah boo nee kee"},
	{Likpakpaln: "M bi laafee", English: "I am well / I am in peace", Category: "Greetings", Note: "Common response expressing good health and peace (\"laafee\").", Source: "Baasari", Pronunciation: "mm bee lah-FEH"},
	{Likpakpaln: "Ni mɔmɔk, ti puur", English: "Welcome to everyone", Category: "Greetings", Note: "Warm hospitality greeting when receiving guests or visitors.", Source: "Baasari", Pronunciation: "nee maw-MAWK, tee poor"},
	{Likpakpaln: "Ni tii m pa", English: "Thank you", Category: "Courtesy", Note: "Everyday expression of gratitude; elders are addressed respectfully.", Source: "Baasari", Pronunciation: "nee tee mm pah"},
	{Likpakpaln: "Uwumbɔr ŋa liŋal", English: "Thank you very much (May God bless you)", Category: "Courtesy", Note: "Deep gratitude invoking Uwumbɔr (God), widely used in formal and community settings.", Source: "Baasari", Pronunciation: "oo-woom-BAWR ngah lee-ngahl"},
	{Likpakpaln: "Gaafara", English: "Excuse me / Sorry", Category: "Courtesy", Note: "Polite pardon used across northern Ghana when passing or apologizing.", Source: "Baasari", Pronunciation: "gah-fah-RAH"},
	{Likpakpaln: "Ti kan ki gbaa", English: "We will see each other again", Category: "Courtesy", Note: "Parting phrase emphasizing continued relationship rather than a final goodbye.", Source: "Baasari", Pronunciation: "tee kahn kee gbah"},
	{Likpakpaln: "Ba li yin aa?", English: "What is your name?", Category: "Conversation", Note: "Direct question used when first meeting someone.", Source: "Baasari", Pronunciation: "bah lee yeen ah"},
	{Likpakpaln: "M yin ...", English: "My name is ...", Category: "Conversation", Note: "Replace the ellipsis with your name.", Source: "Baasari", Pronunciation: "mm yeen ..."},
	{Likpakpaln: "M gɔr Likpakpaln", English: "I understand Konkomba (Likpakpaln)", Category: "Conversation", Note: "Likpakpaln is the autonym of the Konkomba language.", Source: "Baasari", Pronunciation: "mm gawr lee-kpah-kpahln"},
	{Likpakpaln: "M ban m bɔr Likpakpaln", English: "I want to learn Konkomba", Category: "Conversation", Note: "Useful opener for learners and language-preservation apps.", Source: "Baasari", Pronunciation: "mm bahn mm bawr lee-kpah-kpahln"},
	{Likpakpaln: "A yaab bi laafee?", English: "Is your family well?", Category: "Community", Note: "Asking about someone’s household is a central sign of respect in Bikpakpaam culture.", Source: "Baasari", Pronunciation: "ah yahb bee lah-FEH"},
	{Likpakpaln: "Ti laafee puur", English: "Peace be with us all", Category: "Community", Note: "Used when opening gatherings, community meetings, and radio broadcasts.", Source: "Baasari", Pronunciation: "tee lah-FEH poor"},
}
