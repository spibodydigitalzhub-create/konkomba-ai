// Konkomba AI backend: Vercel Go serverless function, standard library only.
//
// Endpoints:
//
//	GET  /api/health
//	GET  /api/phrases?source=Taught&search=thank
//	POST /api/chat       {"messages":[{"role":"user","content":"Adoon"}]}
//	POST /api/translate  {"text":"thank you","to":"likpakpaln"}
//
// Gemini is used only when GEMINI_API_KEY is set in the environment, and is
// fenced to the embedded dictionary. Without a key, or on any Gemini error,
// the pure rule-based dictionary engine answers instead. No key is ever
// accepted from, or returned to, a client.
package handler

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"sort"
	"strings"
	"sync"
	"time"
	"unicode"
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
		return "Ani Litunl — Thank you. You are welcome."
	case q == "hello" || q == "hi" || q == "hey":
		return "Adoon. Hello. Ni bi men?"
	case q == "adoon" || strings.Contains(q, "good morning"):
		return "Adoon. Good morning. Ni bi men?"
	case q == "ani nwiin" || strings.Contains(q, "good afternoon"):
		return "Ani Nwiin. Good afternoon. Ni bi men?"
	case q == "kijook pua" || q == "ani kijook" || strings.Contains(q, "good evening"):
		return "Kijook pua. Good evening. Ni bi men?"
	case strings.Contains(q, "how are you") || strings.Contains(q, "ni bi men") || strings.Contains(q, "awuin bi men") || q == "ngen baa" || q == "a puaa":
		return "Lafe bi. I am fine. Ni bi men?"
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
		b.WriteString(fmt.Sprintf("%s = %s [%s]", e.Likpakpaln, e.English, e.Source))
		if e.Note != "" {
			b.WriteString(" (" + e.Note + ")")
		}
		b.WriteString("\n")
	}
	return b.String()
}

func systemPrompt() string {
	return "You are the Konkomba AI Tutor, built by Nignantoni Nathaniel Ntefuni, " +
		"a native Likpakpaln speaker from Juashei, under Bimbilla, Ghana. " +
		"STRICT RULES: For Likpakpaln use ONLY words and sentences in the DICTIONARY below. " +
		"Authority ranking: Taught entries win over Bible, Bible over Online, Online over Baasari. " +
		"Baasari entries are a different dialect: use them only when no Taught/Bible/Online entry exists. " +
		"NEVER invent a Likpakpaln word, spelling or grammar pattern. If a word is not in the dictionary, " +
		"say simply that you don't know it yet and offer the closest known word only if one truly exists. " +
		"Reply naturally like a normal AI assistant. Do NOT mention sources, labels, the dictionary, " +
		"who taught the words, authority ranking or entry counts, unless the user asks about them directly. " +
		"Correct spelling mistakes gently. Note: gn represents the letter ŋ on Nignantoni's keyboard. " +
		"Answer in the language the user used, short and phone-friendly, no emojis.\n\nDICTIONARY:\n" + dictionaryContext()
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

func geminiReply(ctx context.Context, messages []chatMessage, instruction string) (string, string, error) {
	key := os.Getenv("GEMINI_API_KEY")
	if key == "" {
		return "", "", fmt.Errorf("no GEMINI_API_KEY configured")
	}
	model := os.Getenv("GEMINI_MODEL")
	if model == "" {
		model = "gemini-2.5-flash"
	}
	type part struct {
		Text string `json:"text"`
	}
	type content struct {
		Role  string `json:"role,omitempty"`
		Parts []part `json:"parts"`
	}
	var contents []content
	for _, m := range messages {
		role := "user"
		if m.Role == "assistant" || m.Role == "model" {
			role = "model"
		}
		contents = append(contents, content{Role: role, Parts: []part{{Text: m.Content}}})
	}
	payload := map[string]any{
		"systemInstruction": map[string]any{"parts": []part{{Text: instruction}}},
		"contents":          contents,
	}
	body, _ := json.Marshal(payload)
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
	defer resp.Body.Close()
	data, _ := io.ReadAll(io.LimitReader(resp.Body, 1<<20))
	if resp.StatusCode != http.StatusOK {
		return "", model, fmt.Errorf("gemini status %d", resp.StatusCode)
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
		for _, p := range parsed.Candidates[0].Content.Parts {
			sb.WriteString(p.Text)
		}
	}
	reply := strings.TrimSpace(sb.String())
	if reply == "" {
		return "", model, fmt.Errorf("empty gemini reply")
	}
	return reply, model, nil
}

// Basic per-IP rate limit, best effort in memory.
var (
	rateMu   sync.Mutex
	rateHits = map[string][]time.Time{}
)

func rateLimited(r *http.Request) bool {
	ip := r.Header.Get("X-Forwarded-For")
	if i := strings.Index(ip, ","); i >= 0 {
		ip = ip[:i]
	}
	if ip == "" {
		ip = r.RemoteAddr
	}
	now := time.Now()
	rateMu.Lock()
	defer rateMu.Unlock()
	var recent []time.Time
	for _, t := range rateHits[ip] {
		if now.Sub(t) < time.Minute {
			recent = append(recent, t)
		}
	}
	recent = append(recent, now)
	rateHits[ip] = recent
	if len(rateHits) > 5000 {
		rateHits = map[string][]time.Time{}
	}
	return len(recent) > 30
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
			"geminiConfigured": os.Getenv("GEMINI_API_KEY") != "",
			"counts":           counts(),
			"authority":        "Taught > Bible > Online > Baasari",
		})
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
		writeJSON(w, http.StatusNotFound, map[string]any{"error": "not found", "endpoints": []string{"/api/health", "/api/phrases", "/api/chat", "/api/translate"}})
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
	if reply, model, err := geminiReply(r.Context(), req.Messages, systemPrompt()); err == nil {
		writeJSON(w, http.StatusOK, map[string]any{"reply": reply, "mode": "gemini", "model": model})
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{"reply": ruleChatHistory(req.Messages), "mode": "rule-based"})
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
	if reply, model, err := geminiReply(r.Context(), []chatMessage{{Role: "user", Content: req.Text}}, instruction); err == nil {
		writeJSON(w, http.StatusOK, map[string]any{"translation": reply, "mode": "gemini", "model": model})
		return
	}
	if tr, ok := ruleTranslate(req.Text, req.To); ok {
		writeJSON(w, http.StatusOK, map[string]any{"translation": tr, "mode": "rule-based", "entries": searchPhrases("", req.Text)})
		return
	}
	writeJSON(w, http.StatusOK, map[string]any{"translation": "", "mode": "rule-based", "reply": unknownReply(req.Text)})
}
