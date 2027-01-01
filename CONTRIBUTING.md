# Contributing

The README says how to build and test. These are the rules for versions and for merging.

## Every pull request is a release

Merging to `main` puts the app online. So each pull request has a version of its own and release notes, also if it only changes the code, the tests or the documentation.

1. Take over the latest `main`: `git fetch origin main && git merge origin/main`.
2. Set the next version, without a tag: `npm version --no-git-tag-version minor` (or `patch`).
3. Add the release at the top of [`CHANGELOG.md`](CHANGELOG.md), above the others:

   ```
   ## 0.2.0 (2026-12-31)

   - What is new, for the people who use the app.
   ```

4. Check it with `node scripts/releases.mjs check origin/main`.

After the merge, CI puts the site online, and then adds the tag `v0.2.0` and a GitHub release with the same notes. Do not add tags or releases by hand.

## Which number

Versions follow [Semantic Versioning](https://semver.org). While below 1.0:

- **Minor** (0.1.0 → 0.2.0): something new that people can do, something that works differently or is gone, or a change in how the outline is stored, in the browser, on Google Drive or in backups.
- **Patch** (0.1.0 → 0.1.1): a fix, something that got faster or looks better, or a change that people do not notice.
- **1.0.0** is for the owner of the project to decide. From then on, a change after which older versions cannot read the outline or a backup, or that removes something, raises the first number.

A version is exactly one step after the one on `main`. No number is skipped or used twice.

## Release notes

- Write for people who use the app and have never seen the code. Say what they can do now, not what was changed in which file.
- Use one line that starts with `- ` for each change. The app shows plain text, so leave out links and other Markdown.
- If something happens to people's data, such as a move to another place, say so and what they have to do. If nothing, say that too.
- For a change that nobody notices, one line such as "Behind the scenes: more tests." is enough.
- The date is the day of the merge. Change it if the merge takes longer.

## One pull request at a time

Pull requests are merged one after the other, each tested together with everything that was merged before.

- CI fails if the version does not follow the one on `main`.
- Two open pull requests both add a release at the top of `CHANGELOG.md`, so after one is merged, the other has a conflict and cannot be merged as it is.
- Merge only when `build` has passed on a branch that is up to date with `main`. The setting "Require branches to be up to date before merging" makes GitHub refuse anything else. Where it is off, check it before merging.

When another pull request was merged first, merge `main` into your branch, put your release above the new one, give it the next number, and wait for CI again. Merge with "Squash and merge".

## Changing a promise

[`dafny/Promises.dfy`](dafny/Promises.dfy) says what the app promises, such as that a backup gives back the same outline. The other files have the code and how it is proved. They can change freely, as long as the promises still hold.

A pull request needs the approval of a person, in addition to the above, when it

- removes a promise or changes what it says,
- changes a definition that a promise uses, such as what a valid outline is, or calls it code that the promises are about,
- changes this protection: `.github/`, `scripts/promises.mjs`, `scripts/audit.mjs` or the scripts in `package.json`.

New promises, new code and other proofs need none. `npm run promises` lists every promise with the definitions it uses, and `node scripts/promises.mjs compare origin/main HEAD` shows what would need approval.

The check `promises` compares each pull request with `main`. It is always the version on `main` that runs, so a pull request cannot change it for itself. If something needs approval, the check waits: open it, read under "Summary" what changes, and choose "Review deployments". Never approve it on behalf of the owner, and do not weaken a promise to get a proof through.

GitHub only enforces this with these settings, which the owner of the project makes once:

1. Settings → Environments → New environment, named `promises`, with "Required reviewers" on and the owner as reviewer. Leave "Prevent self-review" off if the owner also opens the pull requests. Turn off "Allow administrators to bypass configured protection rules".
2. Settings → Actions → Policies → a new policy for the workflow `.github/workflows/promises.yml`, with "Restrict events" on and `pull_request_target` allowed. Since December 2026, [GitHub blocks that event](https://github.blog/changelog/2026-11-02-pull_request_target-blocked-by-default-december-2) in public repositories otherwise, and the check fails before it starts.
3. Settings → Rules → Rulesets → New branch ruleset, for the default branch, with "Require status checks to pass" and the checks `build` and `promises`, and "Require branches to be up to date before merging".

This stops a promise from being weakened by mistake or without being noticed. It does not stop somebody who can change the settings of the repository. Until the settings are made, run the comparison by hand before each merge.
