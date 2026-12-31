# Konkomba AI — Likpakpaln Tutor

**A Likpakpaln (Konkomba) tutor and translator only: learn, translate and practise Konkomba by text or voice. It does no other work.**
A complete product in one deploy: a static frontend plus a Go API backend,
hosted together on Vercel. No npm, no Vite, no build step.

Built by **Nignantoni Nathaniel Ntefuni** (Juashei, under Bimbilla, Ghana),
founder of Spibody Digitalz Hub. Slogan: *Building from scratch.*

## What is inside

- **Chat** — clean, minimal, full-screen Likpakpaln tutor chat: learn words, phrases and grammar, translate, and practise conversation in Likpakpaln or English. General requests (coding, business, planning, homework) are politely declined and redirected to learning Konkomba.
  with microphone input and phonetic voice replies. Everything else
  (tools, account, voice and theme settings, install) lives in the
  slide-in menu drawer, so the chat itself stays uncluttered.
- **Themes** — Auto / Light / Dark toggle in the drawer, persisted on
  the device and following the system setting in Auto.
- **Installable web app (PWA)** — `manifest.json`, `sw.js`, the
  Konkomba AI logo (`logo.svg`) and generated icons. The service
  worker caches the app shell so the offline dictionary chat opens
  without internet; API and account traffic is never cached.
  Chat understands greetings, name memory, feelings, numbers and topic
  lessons (`Teach me family`), gentle correction (`Correct me: Adon`),
  a scored quiz (`Quiz me`), and learning new words on the device
  (`teach: word = meaning`). Say `help` in chat for the full list.
  These exact commands run locally, so they work with or without a
  Gemini key; free conversation uses Gemini when configured and the
  dictionary engine otherwise.
- **Translator** — English to Likpakpaln and back, dictionary-true.
- **Accounts (optional)** — our own Go password backend: create
  account, sign in, forgot/reset password, and per-user chat history
  (the app opens on a fresh chat; old chats wait in the menu drawer,
  and guest chats are kept on the device only). Passwords are bcrypt-hashed (cost 12) in Postgres
  (Neon free tier); sign-in sets an HttpOnly, Secure, SameSite=Lax
  cookie carrying an HS256 JWT signed with `AUTH_SECRET`. No Google
  button, no third-party auth service, no password or token ever
  stored in the browser. Guest chat always works with no account.
  Setup: `SETUP-AUTH.md`.
- **Go backend** in `api/` — one file, `api/index.go` (the dictionary
  is merged into it; Vercel treats every Go file in `api/` as its own
  function). Dependencies are only `pgx` (Postgres) and `bcrypt`,
  locked in `go.mod` / `go.sum`.

## The dictionary: 1000 entries, honest sources

| Source | Count | Meaning |
|---|---|---|
| Taught | 248 | Taught directly by Nignantoni, a native speaker. The authority. |
| Bible | 700 | Likpakpaln Bible vocabulary, credited below. |
| Online | 37 | Credited public sources, listed below. |
| Baasari | 15 | A different dialect. Always labelled, never mixed silently. |

**Authority order everywhere: Taught > Bible > Online > Baasari.**
The AI never invents a Likpakpaln word. When a word has not been taught
yet, it says so honestly and offers the closest known word only if one
truly exists. Note: `gn` represents the letter ŋ on Nignantoni's keyboard.

## Deploy on Vercel (one deploy, frontend + API)

1. Push this whole folder to a GitHub repository, structure exactly as it
   is: `index.html`, `manifest.json`, `sw.js`, `logo.svg` and the PNG
   icons at the root, Go files inside `api/`, plus `vercel.json` and
   `go.mod` at the root.
   **Delete any old `package.json`, `server.ts`, `src/` or Vite files**
   from the repository first — leftover npm files make Vercel run an npm
   install that fails, and they are not needed here.
2. On vercel.com: Add New Project, choose the repository, change no
   build settings, Deploy.
3. Optional AI brain: create a free Gemini key at
   https://aistudio.google.com/apikey, then in Vercel Project Settings >
   Environment Variables add `GEMINI_API_KEY` (and optionally
   `GEMINI_MODEL=gemini-3.5-flash-lite`). Paste the key only into Vercel,
   never into GitHub or chat.
4. Redeploy so the function picks up the key. Without a key, the
   rule-based dictionary engine answers instead, so the site never
   breaks on quota or key problems.
5. Test `https://YOUR-PROJECT.vercel.app/api/health`, then open the root
   URL and chat.
6. Optional accounts: follow `SETUP-AUTH.md` (free Neon Postgres,
   then `DATABASE_URL` and a long random `AUTH_SECRET` in Vercel
   Environment Variables, optional Brevo variables for reset emails,
   redeploy). Tables are created automatically. Until then, Sign in
   honestly says accounts are being connected and guest chat works.

Hosting the page elsewhere, for example GitHub Pages? Open the page,
open the menu drawer, then **Settings**, and paste the Vercel URL. The offline dictionary chat
works either way.

## API

```text
GET  /api/health
GET  /api/phrases?source=Taught&search=thank
POST /api/chat       {"message":"Aadoon"}
POST /api/chat       {"messages":[{"role":"user","content":"Aadoon"}]}
POST /api/translate  {"text":"thank you","to":"likpakpaln"}
POST /api/auth/signup {"name":"...","email":"...","password":"..."}
POST /api/auth/login  {"email":"...","password":"..."}
POST /api/auth/logout
GET  /api/auth/me
POST /api/auth/forgot {"email":"..."}
POST /api/auth/reset  {"token":"...","password":"..."}
GET    /api/conversations                 (your chats, newest first)
GET    /api/conversations/{id}            (open one saved chat)
POST   /api/conversations {"title":"...","messages":[...]}
POST   /api/conversations {"id":"...","title":"...","messages":[...]}  (update)
DELETE /api/conversations/{id}
GET    /api/conversations/latest          (backwards compatible)
```

Responses include a `mode` field: `"gemini"` when the AI brain answered
(fenced to the dictionary by system prompt), `"rule-based"` when the
dictionary engine answered. `/api/health` also reports
`geminiConfigured` and `authConfigured` booleans (never values).
Account endpoints need `DATABASE_URL` + `AUTH_SECRET`; without them
they answer 503 and guest chat is unaffected. Login errors are
generic, forgot-password answers never reveal whether an account
exists, and reset tokens are single-use, expire in 1 hour, and are
stored only as SHA-256 hashes. Basic rate limit: 30 requests per
minute per IP, stricter (10 per 15 minutes) on account endpoints.

```bash
curl -X POST https://YOUR-PROJECT.vercel.app/api/chat \
  -H "Content-Type: application/json" \
  -d '{"message":"Aadoon"}'
```

## Run the backend tests

```bash
go vet ./...
go test ./...
```

The test suite covers dictionary counts and authority ranking, chat
intents (greetings, name, feelings, numbers, lessons, correction,
quiz, teach, help), translator both directions, unknown-word honesty,
endpoint methods and validation, a mocked Gemini call, and the full
account flow (signup, duplicate email, generic login errors, cookie
flags, me, logout, saved-conversation upsert, forgot/reset with
single-use tokens, and the missing-config 503) against an in-memory
store.

## Sources and credits

- Taught entries: Nignantoni Nathaniel Ntefuni, native Likpakpaln speaker.
  The native speaker is the final authority on every word.
- Bible entries: Likpakpaln Bible (*Uwumbor aagban*), (c) 2014 Wycliffe
  Bible Translators, CC BY-NC-ND, noncommercial learning use. Short
  vocabulary and phrases only, each marked Bible.
- Online entries: Wikipedia "Konkomba language" (CC BY-SA), Zosha
  Likpakpaanl school vocabulary, Terraverba. Each marked Online.
- Baasari entries: entries from the earlier Konkomba-ai site, a
  different dialect, each marked Baasari.

## Honest limits

For Likpakpaln this is a dictionary-fenced tutor, not a fluent native speaker. For general tasks it is a capable assistant; it cannot browse live, send messages, or act outside the chat, and says so honestly. With a
Gemini key it converses naturally but is instructed to use only
dictionary words and admit unknowns; a model can still err, and
Nignantoni's ear remains the check. Pronunciation respelling is
approximate. Growing the taught dictionary is how it gets smarter.
