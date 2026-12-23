# Bulletproof

An outliner in the style of Workflowy that runs entirely in the browser. There is no server and no account: the outline is kept in the browser's storage, and the app regularly offers to download a backup.

What sets it apart is that the outliner itself is written in [Dafny](https://dafny.org), with specifications that are checked by a theorem prover. The JavaScript that runs in the browser is generated from that code.

## What it does

- Nested items: Enter adds or splits, Tab and Shift+Tab indent and outdent, Backspace joins.
- Move items with the keyboard or by dragging the bullet, select several at once, duplicate, delete.
- Collapse and expand, zoom into any item, breadcrumbs, and the browser's back button.
- Complete items, and hide completed ones.
- Notes under an item, `#tags`, `@mentions` and links.
- Search that ignores case, in Latin, Greek and Cyrillic.
- Undo and redo for everything, including a restore.
- Paste indented text, bulleted or numbered lists, HTML lists (Google Docs, Word, web pages) and OPML. Copied items paste into other applications as nested lists.
- Backups are OPML files, which other outliners can open. Restoring accepts those of other outliners too.

The menu has a list of keyboard shortcuts. They follow Workflowy's.

Compared to Workflowy it leaves out sharing, sync, mirrors, boards, formatting, headings and other item types, comments, attachments, starred pages, "move to", links to items, and search operators.

## What is proved

| File | Contents | Main results |
| --- | --- | --- |
| `Outline.dfy` | Items and how they nest | Inserting and removing never changes how other items are nested |
| `Edits.dfy` | Every change to an outline | The result is always a valid outline. Moving, indenting and outdenting keep every item and its content |
| `View.dfy` | What is on screen | A row is listed exactly when no folded or hidden item contains it, or, in a search, when it matches or leads to a match |
| `Markup.dfy`, `Opml.dfy` | Backup format | Reading a written outline gives back every item, with its text, note, state, metadata and place |
| `Paste.dfy` | Clipboard | Pasted lines are nested exactly as their indentation shows |
| `App.dfy` | State, commands and undo | No command can make the outline invalid. Undo gives back the outline from before the last command. The cursor is always at a visible row |
| `Tree.dfy` | Not part of the app | Rows with depths are the same thing as trees |

Nothing is assumed: there are no `assume` statements, axioms or external functions, and CI fails if one appears. `Base.dfy` has one run-time check, which stops the program if a sequence has more than 2³² elements.

What the proofs do not cover:

- Dafny itself: the verifier, the translation to JavaScript, its runtime library and bignumber.js.
- `web/`, the handwritten JavaScript for drawing, keys, the clipboard, storage and files. `web/core.js` replaces one function of Dafny's runtime (joining sequences), because the original fails on long texts.
- Whether the specifications say the right thing. For example, which part of a split item keeps the note is a choice, not a theorem.

The tests in `test/` run the generated code on examples from other applications, and the whole app in a browser.

## Working on it

You need [Dafny 4.11](https://github.com/dafny-lang/dafny/releases/tag/v4.11.0) and Node 22.

```sh
npm ci
npm run verify        # check the proofs, about half a minute
npm run build         # generate the JavaScript and put the site in dist/
npm run serve         # http://localhost:8123
npm test              # test the generated code
npx playwright install chromium && npm run test:browser
```

The generated JavaScript is not committed. `.github/workflows/site.yml` checks the proofs, generates it, runs the tests, and deploys `main` to GitHub Pages. For that, set the source to "GitHub Actions" under Settings → Pages.

## License

[GNU Affero General Public License, version 3](LICENSE). The licenses of the libraries that the site includes are in [`web/notices.txt`](web/notices.txt).
