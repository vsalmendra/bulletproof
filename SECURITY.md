# Security

## Reporting a problem

Please do not write about a security problem in a public issue.

Choose ["Report a vulnerability"](https://github.com/vsalmendra/bulletproof/security/advisories/new) under "Security" in this repository. Only the owner of the project sees what you write. If GitHub does not offer that button, open an issue that only says that you found a security problem, without details, and you will be asked for them in private.

Say what you did, what happened, and the version, which the app shows next to its logo. Never send an outline, a password, a recovery code or a file from your Google Drive.

This is a free project of one person, without a promised time to answer and without rewards. Only the newest version is fixed, because everyone gets it by opening the app.

## What the app protects

- **Your data stays with you.** There is no server. Outlines are in the browser and in your own Google Drive, and the app can only reach the files that it made there.
- **Nothing is loaded from other sites**, except the sign-in of Google. A content security policy makes browsers refuse the rest.
- **What you write or paste is shown as text**, and never run. Links only go to web and mail addresses.
- **An encrypted outline** can only be read with the password, the recovery code or a passkey. That holds for someone who gets into your Google account, for Google, and for someone who copies the files of the browser while the outline is locked. The README says [how it works and what stays readable](README.md#encryption).
- **Changes to encrypted files are noticed**, and so is an older state of the folder, by a browser that has seen the newer one.

## What it does not protect against

- **Someone at your open outline**, or malware and browser extensions that can read the page. Lock the outline when you leave.
- **Google Drive, for outlines that are not encrypted.** Whoever gets into the Google account can read, change and delete them.
- **Another app in the place of this one.** Each time it is opened, a web app is what its address delivers. Someone who takes over the GitHub account of the project could put a page there that sends away what you write, also from an encrypted outline. The section below is for finding that out, and cannot prevent it.
- **Forgetting.** Without the password, the recovery code and a passkey, an encrypted outline is lost for good.
- **What stays in memory.** A browser gives no way to erase a password or a text for certain.

The [proofs](README.md#what-is-proved) cover the logic, such as that turning encryption on never writes a readable file to an encrypted folder. They do not cover the ciphers, which are from the [noble libraries](https://github.com/paulmillr/noble-ciphers), the browser, or the handwritten JavaScript. Nobody independent has reviewed this app so far.

## Checking what is online

Building the code gives the same files on every computer, so anyone can compare them with the site. You need [Dafny 4.11](https://github.com/dafny-lang/dafny/releases/tag/v4.11.0) and Node 22. Take the version that the app shows:

```sh
git clone https://github.com/vsalmendra/bulletproof && cd bulletproof
git checkout v0.24.1
npm ci && npm run build
node scripts/online.mjs
```

It loads every file of the site, and lists those that are not what the code gives. This tells what your computer got at that moment. It cannot tell what the site gives to others.
