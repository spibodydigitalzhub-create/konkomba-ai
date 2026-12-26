# Konkomba AI — Likpakpaln Voice AI

**Chat, translate and learn Likpakpaln (Konkomba) by text or voice.**
A complete product in one deploy: a static frontend plus a Go API backend,
hosted together on Vercel. No npm, no Vite, no build step.

Built by **Nignantoni Nathaniel Ntefuni** (Juashei, under Bimbilla, Ghana),
founder of Spibody Digitalz Hub. Slogan: *Building from scratch.*

## What is inside

- **Playground** — chat in Likpakpaln or English, microphone input,
  Listen buttons with phonetic pronunciation, suggestion chips.
  Chat understands greetings, name memory, feelings, numbers and topic
  lessons (`Teach me family`), gentle correction (`Correct me: Adon`),
  a scored quiz (`Quiz me`), and learning new words on the device
  (`teach: word = meaning`). Say `help` in chat for the full list.
  These exact commands run locally, so they work with or without a
  Gemini key; free conversation uses Gemini when configured and the
  dictionary engine otherwise.
- **Translator** — English to Likpakpaln and back, dictionary-true.
- **Phrasebook** — all 287 entries embedded in the page, works fully
  offline, search plus category and source filters.
- **API Explorer** — run live requests against the backend, see JSON.
- **Integrate** — deploy steps and curl / JavaScript / Go snippets.
- **Go backend** in `api/` — standard library only, zero dependencies.

## The dictionary: 287 entries, honest sources

| Source | Count | Meaning |
|---|---|---|
| Taught | 203 | Taught directly by Nignantoni, a native speaker. The authority. |
| Bible | 31 | Likpakpaln Bible vocabulary, credited below. |
| Online | 38 | Credited public sources, listed below. |
| Baasari | 15 | A different dialect. Always labelled, never mixed silently. |

**Authority order everywhere: Taught > Bible > Online > Baasari.**
The AI never invents a Likpakpaln word. When a word has not been taught
yet, it says so honestly and offers the closest known word only if one
truly exists. Note: `gn` represents the letter ŋ on Nignantoni's keyboard.

## Deploy on Vercel (one deploy, frontend + API)

1. Push this whole folder to a GitHub repository, structure exactly as it
   is: `index.html` at the root, Go files inside `api/`, plus
   `vercel.json` and `go.mod` at the root.
   **Delete any old `package.json`, `server.ts`, `src/` or Vite files**
   from the repository first — leftover npm files make Vercel run an npm
   install that fails, and they are not needed here.
2. On vercel.com: Add New Project, choose the repository, change no
   build settings, Deploy.
3. Optional AI brain: create a free Gemini key at
   https://aistudio.google.com/apikey, then in Vercel Project Settings >
   Environment Variables add `GEMINI_API_KEY` (and optionally
   `GEMINI_MODEL=gemini-2.5-flash`). Paste the key only into Vercel,
   never into GitHub or chat.
4. Redeploy so the function picks up the key. Without a key, the
   rule-based dictionary engine answers instead, so the site never
   breaks on quota or key problems.
5. Test `https://YOUR-PROJECT.vercel.app/api/health`, then open the root
   URL and chat.

Hosting the page elsewhere, for example GitHub Pages? Open the page,
go to **Tools > Settings**, and paste the Vercel URL. The phrasebook
works offline either way.

## API

```text
GET  /api/health
GET  /api/phrases?source=Taught&search=thank
POST /api/chat       {"message":"Adoon"}
POST /api/chat       {"messages":[{"role":"user","content":"Adoon"}]}
POST /api/translate  {"text":"thank you","to":"likpakpaln"}
```

Responses include a `mode` field: `"gemini"` when the AI brain answered
(fenced to the dictionary by system prompt), `"rule-based"` when the
dictionary engine answered. CORS is open. Basic rate limit: 30
requests per minute per IP.

```bash
curl -X POST https://YOUR-PROJECT.vercel.app/api/chat \
  -H "Content-Type: application/json" \
  -d '{"message":"Adoon"}'
```

## Run the backend tests

```bash
go vet ./...
go test ./...
```

The test suite covers dictionary counts and authority ranking, chat
intents (greetings, name, feelings, numbers, lessons, correction,
quiz, teach, help), translator both directions, unknown-word honesty,
endpoint methods and validation, and a mocked Gemini call.

## Sources and credits

- Taught entries: Nignantoni Nathaniel Ntefuni, native Likpakpaln speaker.
  The native speaker is the final authority on every word.
- Bible entries: Likpakpaln Bible (*Uwumbor aagban*), (c) 2014 Wycliffe
  Bible Translators, CC BY-NC-ND, noncommercial learning use. Short
  vocabulary and phrases only, each marked Bible.
- Online entries: Wikipedia "Konkomba language" (CC BY-SA), Zosha
  Likpakpaanl school vocabulary, Terraverba. Each marked Online.
- Baasari entries: phrasebook from the earlier Konkomba-ai site, a
  different dialect, each marked Baasari.

## Honest limits

This is a dictionary-fenced tutor, not a fluent native speaker. With a
Gemini key it converses naturally but is instructed to use only
dictionary words and admit unknowns; a model can still err, and
Nignantoni's ear remains the check. Pronunciation respelling is
approximate. Growing the taught dictionary is how it gets smarter.
