package handler

import (
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"
	"testing"
)

func TestCountsAndRanking(t *testing.T) {
	c := counts()
	if c["taught"] != 202 || c["bible"] != 31 || c["online"] != 38 {
		t.Fatalf("unexpected counts %v", c)
	}
	if c["baasari"] == 0 {
		t.Fatalf("baasari entries missing")
	}
	hits := searchPhrases("", "thank you")
	if len(hits) == 0 || hits[0].Likpakpaln != "Ani Litunl" || hits[0].Source != "Taught" {
		t.Fatalf("taught thank-you must rank first, got %+v", hits)
	}
	for _, h := range searchPhrases("Baasari", "") {
		if h.Source != "Baasari" {
			t.Fatalf("source filter leaked %s", h.Source)
		}
	}
	if got := searchPhrases("", "Adoon"); len(got) == 0 || got[0].English != "Good morning" {
		t.Fatalf("Adoon lookup failed %+v", got)
	}
}

func TestRuleChatCorrectionAndUnknown(t *testing.T) {
	if r := ruleChat("Adon"); !strings.Contains(r, "Adoon") {
		t.Fatalf("correction failed: %s", r)
	}
	if r := ruleChat("quantum blockchain banana"); !strings.Contains(r, "don't know") {
		t.Fatalf("unknown honesty failed: %s", r)
	}
	if r := ruleChat("thank you"); !strings.Contains(r, "Ani Litunl") {
		t.Fatalf("thank you failed: %s", r)
	}
	for _, q := range []string{"thank you", "hello", "who are you", "what does Ani Nsen mean", "quantum blockchain banana"} {
		r := ruleChat(q)
		for _, bad := range []string{"[Taught]", "[Bible]", "[Online]", "[Baasari]", "taught by", "dictionary"} {
			if strings.Contains(r, bad) {
				t.Fatalf("chat reply for %q leaks %q: %s", q, bad, r)
			}
		}
	}
}

func TestThankYouLookup(t *testing.T) {
	// Case, punctuation, aliases and partial phrases must all find
	// the taught Ani Litunl, never "don't know".
	for _, q := range []string{
		"thank you", "Thank you!", "THANK YOU.", "thanks", "Thanks a lot",
		"thankyou", "thank u", "How do you say thank you?",
		"please say thank you to her", "thank you very much",
	} {
		if r := ruleChat(q); !strings.Contains(r, "Ani Litunl") || strings.Contains(r, "don't know") {
			t.Fatalf("ruleChat(%q) = %q, want Ani Litunl", q, r)
		}
		if hits := searchPhrases("", q); len(hits) == 0 || hits[0].Likpakpaln != "Ani Litunl" || hits[0].Source != "Taught" {
			t.Fatalf("searchPhrases(%q) top hit wrong: %+v", q, hits)
		}
		if tr, ok := ruleTranslate(q, "likpakpaln"); !ok || tr != "Ani Litunl" {
			t.Fatalf("ruleTranslate(%q) = %q,%v want Ani Litunl", q, tr, ok)
		}
	}
	for _, q := range []string{"Ani Litunl", "ani litunl!", "ANI LITUNL", "Ani Litunl, my friend"} {
		if r := ruleChat(q); !strings.Contains(r, "Thank you") {
			t.Fatalf("ruleChat(%q) = %q, want Thank you", q, r)
		}
		if tr, ok := ruleTranslate(q, "english"); !ok || tr != "Thank you" {
			t.Fatalf("ruleTranslate(%q) = %q,%v want Thank you", q, tr, ok)
		}
	}
}

func TestChatFallbackWithoutKey(t *testing.T) {
	os.Unsetenv("GEMINI_API_KEY")
	req := httptest.NewRequest(http.MethodPost, "/api/chat", strings.NewReader(`{"message":"Adoon"}`))
	rec := httptest.NewRecorder()
	Handler(rec, req)
	var out map[string]any
	if err := json.Unmarshal(rec.Body.Bytes(), &out); err != nil {
		t.Fatal(err)
	}
	if out["mode"] != "rule-based" {
		t.Fatalf("expected rule-based fallback, got %v", out)
	}
}

func TestGeminiMock(t *testing.T) {
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Header.Get("x-goog-api-key") != "test-key" {
			t.Errorf("key header missing")
		}
		body := make([]byte, 1<<20)
		n, _ := r.Body.Read(body)
		if !strings.Contains(string(body[:n]), "NEVER invent") || !strings.Contains(string(body[:n]), "Do NOT mention sources") {
			t.Errorf("fenced prompt missing")
		}
		w.Header().Set("Content-Type", "application/json")
		_, _ = w.Write([]byte(`{"candidates":[{"content":{"parts":[{"text":"Ani Litunl [Taught]"}]}}]}`))
	}))
	defer srv.Close()
	old := geminiBaseURL
	geminiBaseURL = srv.URL
	defer func() { geminiBaseURL = old }()
	t.Setenv("GEMINI_API_KEY", "test-key")
	req := httptest.NewRequest(http.MethodPost, "/api/chat", strings.NewReader(`{"message":"thank you"}`))
	rec := httptest.NewRecorder()
	Handler(rec, req)
	var out map[string]any
	if err := json.Unmarshal(rec.Body.Bytes(), &out); err != nil {
		t.Fatal(err)
	}
	if out["mode"] != "gemini" || !strings.Contains(out["reply"].(string), "Ani Litunl") {
		t.Fatalf("gemini mock failed: %v", out)
	}
}

func TestHealthAndPhrases(t *testing.T) {
	for _, path := range []string{"/api/health", "/api/phrases?source=Taught&search=thank"} {
		rec := httptest.NewRecorder()
		Handler(rec, httptest.NewRequest(http.MethodGet, path, nil))
		if rec.Code != http.StatusOK {
			t.Fatalf("%s status %d", path, rec.Code)
		}
	}
}

func TestAuditIntents(t *testing.T) {
	cases := map[string]string{
		"hello": "Adoon", "good afternoon": "Ani Nwiin", "good evening": "Kijook pua",
		"how are you": "Lafe bi", "Ni bi men?": "Lafe bi", "I am fine": "glad",
		"what is your name": "Konkomba AI", "my name is Nathaniel": "Ani Nsen, Nathaniel",
		"who are you": "Konkomba AI", "I am happy": "Nmuanor nmuen",
		"I am sad": "Apoppin", "I am sick": "Nbuin", "I am tired": "Ngen jo mi",
		"school": "Sikuul", "my mother": "N-nah", "family": "Nmaal",
		"Teach me numbers": "nbaa = 1", "Teach me family": "N-nah",
		"Teach me school": "Sikuul", "one": "nbaa", "ten": "kipik",
		"correct me: Adon": "Did you mean Adoon", "correct me: Adoon": "That is correct",
		"quiz me": "Quiz:", "help": "Teach me numbers",
		"teach: Testword = hello": "I have learned",
		"goodbye":                 "Uwumbor Ncheen si", "God": "Uwumbor",
	}
	for q, want := range cases {
		if r := ruleChat(q); !strings.Contains(r, want) {
			t.Errorf("ruleChat(%q) = %q, want containing %q", q, r, want)
		}
	}
	if r := ruleChat("one"); strings.Contains(r, "gossip") || strings.Contains(r, "talking about") {
		t.Errorf("one substring bug: %q", r)
	}
	// Name memory + quiz via history
	hist := []chatMessage{{Role: "user", Content: "my name is Nathaniel"}, {Role: "assistant", Content: "Ani Nsen, Nathaniel."}, {Role: "user", Content: "what is my name"}}
	if r := ruleChatHistory(hist); !strings.Contains(r, "Nathaniel") {
		t.Errorf("name recall failed: %q", r)
	}
	quiz := []chatMessage{{Role: "user", Content: "quiz me"}, {Role: "assistant", Content: ruleChat("quiz me")}, {Role: "user", Content: "Good morning"}}
	if r := ruleChatHistory(quiz); !strings.Contains(r, "Correct") {
		t.Errorf("quiz answer failed: %q", r)
	}
}

func TestAuditTranslatorAndEndpoints(t *testing.T) {
	for _, c := range []struct{ text, to, want string }{
		{"thank you", "likpakpaln", "Ani Litunl"},
		{"Ani Litunl", "english", "Thank you"},
		{"welcome", "likpakpaln", "Ani Nsen"},
		{"Ani Nsen", "english", "Welcome"},
		{"school", "likpakpaln", "Sikuul"},
		{"one", "likpakpaln", "nbaa"},
		{"Adoon", "english", "Good morning"},
	} {
		if tr, ok := ruleTranslate(c.text, c.to); !ok || tr != c.want {
			t.Errorf("ruleTranslate(%q,%q)=%q,%v want %q", c.text, c.to, tr, ok, c.want)
		}
	}
	if _, ok := ruleTranslate("unknownzz", "likpakpaln"); ok {
		t.Errorf("unknown translation must fail honestly")
	}
	// Method + validation + unknown route
	for _, c := range []struct {
		method, path, body string
		want               int
	}{
		{"GET", "/api/health", "", 200},
		{"GET", "/api/phrases?source=Baasari", "", 200},
		{"GET", "/api/phrases?search=thank", "", 200},
		{"POST", "/api/chat", `{"message":"Adoon"}`, 200},
		{"POST", "/api/chat", `{"message":""}`, 400},
		{"POST", "/api/chat", `not json`, 400},
		{"GET", "/api/chat", "", 405},
		{"POST", "/api/translate", `{"text":"thank you","to":"likpakpaln"}`, 200},
		{"POST", "/api/translate", `{"text":""}`, 400},
		{"GET", "/api/nope", "", 404},
		{"OPTIONS", "/api/chat", "", 204},
	} {
		var body *strings.Reader
		if c.body != "" {
			body = strings.NewReader(c.body)
		} else {
			body = strings.NewReader("")
		}
		rec := httptest.NewRecorder()
		Handler(rec, httptest.NewRequest(c.method, c.path, body))
		if rec.Code != c.want {
			t.Errorf("%s %s = %d want %d body %s", c.method, c.path, rec.Code, c.want, rec.Body.String())
		}
	}
}
