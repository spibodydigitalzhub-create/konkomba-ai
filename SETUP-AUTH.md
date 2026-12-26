# Konkomba AI accounts: Go password backend setup (phone friendly)

Accounts are handled by our own Go backend. Passwords are hashed with
bcrypt and stored in a free Neon Postgres database. Sign-in sets a
secure HttpOnly cookie. There is no Google button and no third-party
auth service.

Guest chat works with no account and no setup. Until you finish these
steps, the Sign in button honestly says accounts are being connected,
and guest chat, voice and tools continue as normal.

You only paste secrets into **Vercel Environment Variables**. Never
paste them into GitHub, chat, or the app.

## 1. Create the free Neon database

1. Open https://neon.tech on your phone and sign in (GitHub login is
   easiest).
2. Tap **Create project** / **New project**.
3. Name the project `konkomba-ai`.
4. If Neon asks for a database name, use `konkomba-ai`. If it creates
   a default database for you, that is fine too.
5. Pick the region closest to Ghana that Neon offers (an EU region is
   usually closest) and create the project.
6. On the project dashboard, find **Connection string** (it may be
   under **Connect**). Choose the **pooled** connection if Neon offers
   pooled and direct choices.
7. Copy the whole connection string. It starts with `postgres://` or
   `postgresql://` and contains a password inside it.

Treat that connection string like a password. Do not send it to
anyone, including in chat.

You do **not** need to paste any SQL. The Go backend creates the
`users`, `conversations`, and `password_resets` tables automatically
the first time an account endpoint is used.

## 2. Add the two secrets in Vercel

1. Open https://vercel.com and open the **konkomba-ai-gbvu** project.
2. Go to **Settings > Environment Variables**.
3. Add this variable:

   - Name: `DATABASE_URL`
   - Value: paste the Neon connection string from step 1.
   - Environments: Production (and Preview too, if offered).

4. Add a second variable:

   - Name: `AUTH_SECRET`
   - Value: a long random private value, at least 32 characters.
     Use a password manager or a random password generator on your
     phone. Do not use your name, birthday, or a normal password.
   - Environments: Production (and Preview too, if offered).

   `AUTH_SECRET` signs the sign-in cookie. Save it privately. If you
   ever change it, everyone is signed out and must sign in again;
   their accounts and saved chats stay safe.

5. Save both variables.

## 3. Optional: password reset emails with Brevo

Sign-up and sign-in work without this step. It is only for the
**Forgot password?** email.

1. In Brevo, make sure you have a verified sender address.
2. Create a Brevo API key.
3. In Vercel Environment Variables, add:

   - `BREVO_API_KEY` — the Brevo API key.
   - `AUTH_FROM_EMAIL` — the verified Brevo sender address.

Without these two, the app still answers forgot-password requests
politely, but no reset email is actually sent. Set them up before
real users depend on password reset.

## 4. Upload the new files to GitHub

Upload or replace these files in the repository, keeping the same
structure:

- `index.html` (root)
- `api/index.go` (inside the `api` folder — it must stay the only Go
  file in `api/`)
- `go.mod` (root)
- `go.sum` (root — new, it locks the bcrypt and Postgres libraries)
- `README.md` and `SETUP-AUTH.md` (root, for the record)

If an old account schema file was ever uploaded to the repository,
delete it. It is not used anymore; tables are created automatically.

Commit to `main`. Vercel redeploys automatically. Wait until the
deployment shows **Ready**.

## 5. Check accounts are connected

Open this address:

```text
https://konkomba-ai-gbvu.vercel.app/api/health
```

You should see `"authConfigured": true`. If it says `false`, one of
`DATABASE_URL` or `AUTH_SECRET` is missing in Vercel, or the site has
not redeployed since you added them. Fix that first.

## 6. Test it like a judge

1. Open https://konkomba-ai-gbvu.vercel.app and chat as guest first.
2. Tap **Sign in > Create account**. Enter your name, email, and a
   password of at least 8 characters.
3. Chat a little, wait two seconds, then reload the page. You should
   still be signed in, with your name in the header, and your
   conversation should load back.
4. Tap **New chat**, chat again, reload: the new chat loads.
5. Open **Tools > Settings** to see your account, then **Sign out**.
   Guest chat must still work.
6. Sign in again with the same email and password.
7. If Brevo is set up: sign out, tap **Forgot password?**, open the
   email link, choose a new password, and sign in with it.

## Safety rules

- `DATABASE_URL`, `AUTH_SECRET`, `BREVO_API_KEY`, and `GEMINI_API_KEY`
  live only in Vercel Environment Variables.
- Never put any of them in `index.html`, GitHub, screenshots, or chat.
- Passwords are never stored as plain text: the database holds only
  bcrypt hashes, and reset links are stored only as hashes too.
- If sign-in fails after setup, check in this order:
  `authConfigured` is true, the Neon connection string was copied
  completely, the deployment is Ready, and you are testing on the
  https Vercel address (the secure cookie needs https).
