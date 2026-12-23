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
