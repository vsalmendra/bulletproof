# Bulletproof

An outliner in the style of Workflowy that runs entirely in the browser. There is no server: outlines are kept in your own Google Drive, with a copy in the browser's storage. The app regularly offers to download a backup.

What sets it apart is that the outliner itself is written in [Dafny](https://dafny.org), with specifications that are checked by a theorem prover. The JavaScript that runs in the browser is generated from that code.

## What it does

- Nested items: Enter adds or splits, Tab and Shift+Tab indent and outdent, Backspace joins.
- Move items with the keyboard or by dragging the bullet, select several at once, duplicate, delete.
- Move items to another place by typing part of its name ("Move to…").
- Go to any item by typing part of its name (Ctrl+J, ⌘J, or the star in the bar). Before anything is typed, the list shows the items and searches with a star. Starred searches are the items under "Starred searches", so they can be edited, moved and synced like the rest of the outline.
- Type `/` in an item to choose a command, such as a date, a note or "Move to…".
- Collapse and expand, zoom into any item, breadcrumbs, and the browser's back button.
- Complete items, and hide completed ones.
- A code block shows its code in colours. The language is the first word of the item, such as `js`, `python`, `sql` or `json`. With `mermaid`, the code is drawn as a [Mermaid](https://mermaid.js.org) diagram. A click on it goes back to the code. The part that draws diagrams is large, so it is loaded with the first one, and works without a connection after that.
- A Markdown note is a code block whose first word is `markdown`: type `/markdown`. It shows headings, lists, to-dos, quotes, tables, code, links and styles. In the outline it has a frame, and a long one is cut off, with a button for all of it. On its own page only the note is shown, under the name of the item that it is in. A click on a part goes back to the text, at that part. Pictures are shown as links, and HTML as text.
- Bold, italic, underline, strikethrough, code, links, and highlight and text colours, for selected text or several items. Formatting is kept when text is pasted, split, joined and backed up.
- Headings, to-dos with a box to tick, numbered items, quotes, code blocks and dividers: type `/` and the name, or choose "Turn into…" in the menu of an item. Enter after a to-do or a numbered item makes another one, and Backspace at the start makes it an ordinary item. The code of a code block is its note. Other applications get all of these as ordinary items.
- Notes under an item. Notes have no formatting.
- `#tags` and `@mentions`, suggested while typing. Clicking one searches for it, and `#art` does not find `#article`.
- Mirrors: the same item in several places. See below.
- Search that ignores case, in Latin, Greek and Cyrillic. All words have to be there, in any order. `milk OR bread` finds either, `-milk` leaves out what has the word, `"fresh milk"` finds exactly that, `is:complete` completed items (also while they are hidden), `is:todo` to-dos, `has:note` items with a note, and `shop > milk` what is somewhere under an item with "shop". `-` works before all of them, and `shop >` finds everything under "shop".
- "Read only" in the menu shows the outline without letting anything change by accident. A tap on an item then does not open the keyboard of a phone. The setting belongs to the browser. Timers go on, and other devices still send their changes.
- "Text size" in the menu makes the text of the outline larger or smaller, from 75% to 200%. Ctrl+Shift+. and Ctrl+Shift+, (⌘⇧. and ⌘⇧,) do the same. The setting belongs to the browser, so a phone can have another one.
- Link to another item: type `[[` and a part of its text, or choose "Copy link" in its menu and paste it. A click goes there, and the page of an item lists the items that link to it under "Linked from". A link keeps working when its item is renamed or moved. It is an ordinary web address that ends in `#item=` and a number, so it also opens the item from other programs. When the item is deleted, the text stays and the app says that the item is gone.
- On a phone, the search is an icon that opens over the whole bar, and the calendar and the time pane come up from the bottom. A tap on the outline closes them. Hold a finger on a bullet, or press the three dots above the keyboard, for the menu of an item.
- When a new version is online, an open page reloads itself after a minute without use, and shows what it showed before. Opening the page gets the newest version if there is a connection. An open page waits while a session is running.
- Undo and redo for everything, including a restore. The history is still there after a reload, and only takes back your own changes and not those of other tabs and devices.
- Paste indented text, bulleted or numbered lists, HTML lists (Google Docs, Word, web pages) and OPML. A Markdown text with headings, code or tables becomes items too: what follows a heading is nested under it. Ctrl+Shift+V (⌘⇧V) pastes a text as it is, and several lines as one code block.
- "Copy as Markdown" in the menu of an item, and "Download as Markdown" in the main menu, for the open page with everything in it. Headings, to-dos, numbers, quotes, code, notes, links and most styles are kept. Colours, underlining, mirrors and tracked time are not, so it does not replace a backup. Copied items paste into other applications as nested lists.
- Backups are OPML files, which other outliners can open, though they show the text without its formatting. Restoring accepts those of other outliners too.

- Show an item as a board: type `/board`, or use "Show as a board" in its menu. The items under it are columns and theirs are cards. Drag them, or move them with Alt+Shift+← → (⌃⇧← →). They stay ordinary items, which the outline shows where they were.
- Two places side by side, on screens with room for them: "Open at the side" in the menu of an item, or "Side by side" in the main menu. To the outline, the second place is like one more tab: each side has its own page, cursor and undo history, and shows what the other changes.
- A calendar that collects every item with a date. See below.
- Track time on projects, count down a session, and time tasks. See below.

The menu has a list of keyboard shortcuts. They follow Workflowy's.

Compared to Workflowy it leaves out sharing, comments, and attachments.

## Installing it

Bulletproof can be installed as an app, with an icon and a window of its own. Installed or not, it opens without a connection after the first visit.

- **Chrome and Edge on a computer:** the install button in the address bar, or "Install as an app…" in Bulletproof's menu. The app shares its outline with the browser that it was installed from.
- **Chrome on Android:** "Install as an app…" in Bulletproof's menu, or "Add to home screen" in Chrome's. It shares its outline with Chrome.
- **Safari on iPhone and iPad:** Share → Add to Home Screen. **Safari on a Mac:** File → Add to Dock. There the app has storage of its own and starts empty. Bring your outline over with Google Drive or a backup.

A service worker keeps the files of the app in the browser, each under the hash of its content. When the app opens, it first asks for the newest version, for up to 3 seconds. All files of a version are fetched and checked before any is used, so versions are never mixed. Requests to Google do not go through it.

## Mirrors

A mirror (◇) is an item that is somewhere else too. A change in one place shows in all of them: the text, the note, whether it is done, and everything nested under it.

To make one, type `((` and the beginning of the item's text, or copy the item with "Copy as mirror" (Alt+Shift+M, ⌘⇧M) and paste it, or drag it with Alt. Clicking the bullet of a mirror opens the original.

- Deleting a mirror leaves the original. Deleting the original turns one of its mirrors into the original, so nothing is lost while a mirror is left.
- Nothing counts twice. In a list of timed tasks a mirror is one task, and its time is kept on the original. The calendar and the reports only look at originals.
- A mirror inside its own original stays folded, and mirrors unfold up to three deep inside each other.
- An item that has mirrors cannot be joined with the one above it with Backspace.
- Other outliners that open a backup show a mirror as an item with the same text, without what is nested under it.

## Calendar

Every item that mentions a date, in its text or its note, is in the calendar on that day: tasks, sessions and time entries alike. Dates are written as `2026-12-15`, `15 Dec 2026` or `December 15, 2026`. The calendar opens beside the outline. A dot marks the days that have something, and choosing a day lists its items.

A day can also have a page of its own to write on. It is an item under "Calendar", made when it is first opened.

An item with a date and a time reminds of itself. The time is written as `14:30`, `9h` or `14h30`, anywhere in its text. The date is in the text too, or the item is on the page of a day. A bell marks the items with a reminder to come. Completed items and what the app writes under "Time tracking" remind of nothing. The app shows the reminder, and also a notification if you allow it. There is no server that could send reminders, so they only come while the app is open somewhere, for the outline that is open. What was missed in the last week is shown when it is opened again. Notifications of an encrypted outline do not show its text.

The items that the app itself adds (Calendar, Time tracking, Sessions, Time entries and Starred searches) have an icon in place of the bullet. They can be renamed and moved like any item. Deleting one deletes what is in it, which undo takes back, and the app adds a new one when it needs it.

## Time tracking

The clock in the bar opens a side pane with three timers, one below the other: time tracking, a session and a task. Each can run without the others, and starting one starts nothing else. Stopping one also stops those below it, and never those above it: stopping time tracking ends the session and stops the task, and ending a session stops the task.

A project is an item at the top level, and time is tracked for the project of the page that is open. Changing to another project leaves the other timers alone.

- **Entries.** Every tracked interval becomes an item under "Time tracking → Time entries", such as `2026-12-15 12:00 – 13:30 Garden`. The text is what counts: correct it, delete it, or type a new line, and the reports follow. Reports show the time for each project today, this week, last month and so on. Weeks start on Monday.
- **When tracking began.** Forgot to start it? Click "Since 12:00" in the pane to move the start of what is being tracked, also to an earlier day. It cannot be in the future. If it overlaps an earlier entry, the pane says so and offers to begin where that one ended. Changing the text of the running entry does the same.
- **Sessions.** A session is a countdown. At zero it beeps, goes on below zero and beeps every 5 minutes until it is ended. Each session is an item under "Time tracking → Sessions". A timed task that is completed while a session is open shows that session, and the session counts it.
- **Timed tasks.** Any item can be used as a list of timed tasks. The innermost items under it are the tasks, unless an item is marked as a single task (◆), which makes the items under it steps. "Start task" times the first open task, and the triangle of a row (▶) times that one. When it is completed, the next one follows, and after the last one the timer stops. A task is meant to take 10 minutes. Click its time, or choose "Edit time…" in its menu, to allot it another time or to correct the time spent on it. These changes are not part of the undo history.
- **Overtime.** When a task has taken half as much time again as it was allotted, 15 minutes for the usual 10, the app beeps and offers 5 or 10 more minutes. It beeps again every 5 minutes. After 10 minutes without an answer, the timer of the task stops, the task gets the label "overrun", and its time is set back to the limit, because nobody seems to be there. The session and time tracking go on. Starting the task again removes the label and gives it 5 more minutes at least.
- **Items without a timer.** An item in a list of timed tasks that only gives information can be left out with "No timer here" in its menu. It and everything under it are then not tasks, and never keep a list from being finished.
- **Share of time on tasks.** Under the reports, the pane says for today, yesterday, this week and this month in how much of the tracked time a task was timed too. Each entry stores this when it ends (`own-worked`), so entries from before version 0.8.0, and those typed by hand, are left out.

Tracking goes on when the page is closed. A session and the time on a task go on if the page is back within a minute, and otherwise end when the page was last open. The same happens when the computer sleeps for more than 5 minutes.

The timer has no state of its own. What is being timed is in the items themselves: the running entry, the open session and the list whose task is timed store when they began, and the time that is shown follows from the clock. So an item changes when timing starts, stops or moves to another task, and not every second. The one exception is a note of when the page was last open (`own-seen`, and `own-timing-seen` on a list), which is written once a minute.

Counting time is not part of the undo history, and undoing an edit never changes counted time. Copies of an item start without time. Times are those of the clock on the wall, so an interval across a change to or from summer time is off by an hour.

These data are metadata of the items: pairs of a key and a value, saved in backups as `_meta-` attributes. Keys that start with `own-` belong to one item and are not copied.

## How the outline is stored

The outline is a log of changes in the browser's database (IndexedDB). Every item has a permanent name. A change holds a new version of each item that it touched, and versions are never edited. The outline is the newest version of every item.

- Saving after typing stores one item and not the whole outline.
- Tabs share one numbered log. The database lets one tab at a time add the next change. A tab that did not know the latest one takes it over first, so changes in several tabs are put together. If two change the same item, the later save wins for that item.
- Now and then the log is put together in a checkpoint. The checkpoint before is kept, with the changes after it, and older ones are removed.
- The log is also the undo history. Taking a step back writes new versions, in which only what the step changed goes back. What another tab or device changed since then stays.
- What was typed just before closing is noted in `localStorage`, in case the database gets it too late.
- An outline from an older version, which was one text in `localStorage`, is taken over the first time, and that text is left as it was.

## Outlines and Google Drive

There can be any number of outlines. The name next to the version opens the list, to switch, and to make, rename and delete outlines. Each has a folder of its own in Google Drive, in the Google account that was chosen for it, and its own calendar, time tracking, settings for backups and undo history.

Google Drive has to be connected before anything can be written. An outline that is only in the browser, from an older version, can be read and downloaded before. Once an outline has a folder, the browser's copy is enough to go on without a connection.

- **Folders.** The first outline is in "Bulletproof", the others are in "Bulletproof – " and their name. Renaming a folder in Drive renames the outline. The app finds the folders by a property (`bulletproof`), which is `outline` for the first one, the only one that versions before 0.2.0 know, and `more` for the others.
- **Accounts.** An outline is only written with an approval for its own account. If another account is picked in Google's window, nothing is sent.
- **Another device.** Connecting an account there adds all of its outlines. If something was written on that device before, it stays an outline of its own.
- **The cloud** in the bar compares the open outline with Google Drive. A check mark: everything written here is there. Three dots: changes wait. An exclamation mark or a crossed-out cloud: a problem or no connection, with nothing waiting. A dot before the outline's name: changes wait in another outline.
- **Deleting.** The folder goes to Drive's trash, and the browser's copy is deleted. Other devices keep their copy and ask what to do with it. Nothing brings a deleted folder back by itself.
- **Clearing all data.** "Clear all data…" in the menu empties this browser and, if chosen, moves the folders of all outlines in the connected accounts to Drive's trash. It shows them first, and offers to download everything, as one backup or a zip file with a backup of each outline.
- **Moving from an older version.** Nothing is copied: the outline in the browser and its folder stay where they are and become the first in the list. So devices can move at the same time, and pages of the older version keep working beside them.

In a folder, each file is a change, or a checkpoint with everything so far.

- Files are never edited. Each names the id of the next one. Google accepts an id only once, so one device can write the next change, and the others read it first. If two devices change the same item, the one that saves later wins for that item.
- A few seconds after a change it is sent, and every half minute the page looks for changes of other devices. Changes in outlines that are not open, which had to wait for a connection, are sent too.
- If the folder has less than this browser has already seen there, because files were deleted or an old state was put back, the app says so and offers to save everything again. Changes wait in the browser until then. A browser that never saw the newer state cannot tell.
- Files that a checkpoint has made unnecessary go to Drive's trash after 30 days.
- The app asks for the `drive.file` permission, which only covers files that it made. Nothing is loaded from Google before you connect.
- Without a server, Google gives access for an hour at a time. After that a banner reminds you to reconnect, and changes stay in the browser until then. "Later" hides it for an hour.
- When the page is opened again, it tries to reconnect by itself. Google does this in a window that opens and closes again, so it only works if the browser allows pop-ups for the site.

To run your own copy, make an OAuth client ID for a web application in the Google Cloud console and put it in `web/google.js`. It is not a secret.

## Encryption

This is not offered in the app yet. To try it with an outline that you can lose, open the app once with `?try=encryption` at the end of its address, and "Encrypt this outline…" is in the menu of that browser. An outline that is encrypted opens without that.

Each outline can be encrypted with a password of its own, in the browser and on Google Drive.

- **The key.** A random key encrypts the outline, with XChaCha20-Poly1305. Only locked copies of it are stored. One opens with the password, which goes through Argon2id with 64 MB of memory, one with a recovery code, and any number with passkeys. Without the password, the code and a passkey, the outline is lost for good. A new password makes a new locked copy, and the outline is not written again.
- **Passkeys.** A fingerprint, a face or the PIN of the device opens the outline. A passkey gives the app a secret that is always the same (the PRF extension of WebAuthn), and a key made from that with HKDF opens a locked copy. One passkey can be added to several outlines, and one touch then opens them all. The locked copy is in the browser, so this works without a connection, and on Google Drive, so a passkey that a password manager syncs opens the outline on a new device too.
- **What a passkey does not do.** It never replaces the password and the recovery code, so a passkey that is lost loses nothing. Not every device, browser and password manager can give the secret, and some say so wrongly. Google Password Manager, Apple Passwords and 1Password are known to work, Bitwarden often does not ([a test of December 2026](https://www.corbado.com/blog/passkeys-prf-webauthn)). So the app tries a new passkey once before it relies on it. Passkeys belong to the address of the site, and have to be added again if that changes.
- **Removing a passkey** deletes its locked copy. Someone who has the passkey and an old copy of the files could still open those, so the app offers to encrypt the outline again with a new key.
- **What is encrypted.** On Google Drive, what is in every file. In the browser, the log, the checkpoints, the undo history and the note of what was typed last. Each piece is tied to its place, so that they cannot be swapped unnoticed.
- **What is not.** The name of the outline, unless you choose "Hide the name on Google Drive" in the menu, the account, the number, size and time of changes, and when and on what kind of device a passkey was added. A backup is encrypted only if you choose so.
- **Hiding the name.** The folder gets a neutral name, such as "Bulletproof – Encrypted k3Qz", and the real name is encrypted next to the locked copies of the key. A new device shows the neutral one until the outline is unlocked there. In the browser the name is readable. Google may keep the old name in the history of the folder.
- **Encrypted backups.** For an encrypted outline, "Download backup" and "Download all outlines" offer an encrypted file. It opens with the password or the recovery code of the day when it was made, in any outline, with "Restore from backup". A new password does not change old files, and passkeys do not open them. The file is JSON: `id` and `locks` are the locked copies of the key, as on Google Drive, and `box` is the OPML backup as a JSON text, in UTF-8, encrypted with XChaCha20-Poly1305. The first 24 bytes of `box` are the nonce, and the additional data are the words `bulletproof backup`. The names of the outlines are readable in a zip file. An outline that is locked is left out, and the app says so.
- **When the app asks.** Once each time it is opened. Other tabs get the key from a tab that has it. While a page is loaded again, the key is in `sessionStorage` for a moment, which a browser can write to the disk. "Lock" in the menu closes the outline in all tabs. "Lock by itself…" does that after some time without use, and also when you go to another app or tab, if you choose so. At first it is off. A session or a task that runs keeps the outline open, because locking would stop its time. Time that is tracked on a project goes on while it is locked. It asks again before a file with the readable outline is downloaded, before a passkey is added or removed, before the password is changed or encryption is turned off, and before "Lock by itself" is made less strict. This does not stop someone at an open outline from reading or copying what is on the screen.
- **Turning it on or off** moves the outline to a new folder, in which all files are encrypted, or none. The copy there is read back and compared. Then the last file of the old folder says where the outline is now. It takes the number of the next change, so no other device can add one after it. The old files are deleted for good, and the old folder goes to the trash. If this stops halfway before that last file, the outline stays as it was, and after it, any device can finish.
- **Other devices** follow to the new folder and ask for the password. What they had not sent yet is kept and sent encrypted. If the new folder is readable, they ask before they go on, because someone else could have put it there.

## What is proved

| File | Contents | Main results |
| --- | --- | --- |
| `Outline.dfy` | Items and how they nest | Inserting and removing never changes how other items are nested |
| `Edits.dfy` | Every change to an outline | The result is always a valid outline. Moving, indenting and outdenting keep every item and its content |
| `Search.dfy` | What a search asks for, and which items it finds | `a > b` finds exactly the items that match b and are nested under one that matches a |
| `Kinds.dfy` | What an item is: a heading, a to-do and so on | Changing it changes nothing else of the item. What a newer version stored is kept |
| `View.dfy` | What is on screen | A row is listed exactly when no folded or hidden item contains it, or, in a search, when it matches or leads to a match |
| `Markup.dfy`, `Opml.dfy` | Backup format | Reading a written outline gives back every item, with its text, note, state, metadata and place |
| `Paste.dfy` | Clipboard | Pasted lines are nested exactly as their indentation shows |
| `Format.dfy` | Styles of parts of a text | Styling a part changes that style there and nothing else. Typing keeps the styles of the text around it. The pieces that are shown add up to the text |
| `App.dfy` | State, commands and undo | No command can make the outline invalid. Undo gives back the outline from before the last command. The cursor is always at a visible row |
| `Board.dfy` | Boards | Making an item a board changes nothing else about it. Every row is in one column, and moving to the next column and back ends in the column where one started |
| `Mirror.dfy` | Mirrors | After every change, each mirror has an original that exists and the same text, note and state. Making them agree never changes an original. A mirror that takes the place of a deleted original gets everything that was nested under it. No item counts twice in a timed list |
| `Dates.dfy` | Dates and times | A date or number that is written can be read back |
| `Tasks.dfy` | Timed tasks | Time goes to an open task that is not a step or left out, and to the first one in order. A total is the item's own time plus the totals of its children, and becomes what it is set to by hand |
| `Entries.dfy` | Time entries and reports | A finished entry is read back as the same interval. The shares of a report add up to the time tracked in its period, and the reports of two periods in a row add up to the report of both. The time on tasks is never more than the time tracked |
| `Timer.dfy` | Tracking, sessions, the time on a task, and what the pane shows | No command can make the outline invalid. Undo keeps the counted time. Starting a timer starts and stops no other. Stopping one stops those below it and none above it. After the last task of a list, the time on tasks stops. A task without an answer stops at most 10 minutes after its limit, and asking for more minutes never changes the time that was counted |
| `Links.dfy` | Links between items | "Linked from" has all items that link to one, and no others. The address of an item gives back its reference |
| `Names.dfy` | A table to find originals in | What was put under a name is found, and nothing else changes |
| `Size.dfy` | How large the text is | Larger and smaller always end at one of the sizes, and the way back leads to the same one |
| `Highlight.dfy` | Colours of code | The coloured parts together are exactly the code |
| `Markdown.dfy` | Markdown | Every text can be read. Links only go to web and mail addresses. A text that is written so that nothing in it means anything is read back as it was, without styles |
| `Document.dfy` | Markdown documents to items and back | Every document gives a valid outline. Everything up to the next heading of the same or a higher level is nested under a heading |
| `Reminders.dfy` | Items with a date and a time | There is a reminder for exactly the items that are not completed and have a time and a day. Looking at one stretch of time after the other shows each one once |
| `Calendar.dfy` | Dates in items | An item is listed on a day exactly when its text or note has that date. Mirrors are left out, because their originals are listed. Every session and entry is, as long as its text starts with its date |
| `Versions.dfy` | Versions of items | The order in which changes arrive does not matter, and getting one twice does no harm. Removing what a checkpoint covers never changes the outline |
| `Outlines.dfy` | Which folder and account an outline belongs to | No two outlines share a folder. Connecting an account never drops or changes an outline that is in the list, and never puts two outlines together |
| `Place.dfy`, `Sort.dfy` | The order of items as numbers | The numbers put the items in the order of the outline |
| `Rows.dfy` | From versions to an outline | Any set of versions gives a valid outline with every item once, even if devices moved items into each other |
| `History.dfy` | Saving and reading the log | Reading gives back the outline that was saved. A change has only versions that are new, and nothing of other tabs is lost when changes are put together |
| `Undo.dfy` | Undo on the log | Taking a step back gives what was there before it. A part of an item that someone else changed since then stays as it is. Redo gives back what undo took away |
| `Sync.dfy` | Files on Google Drive | A device that reads the chosen files has every change. Removing old files never removes one that is needed |
| `Vault.dfy` | Turning encryption on and off, and the ways to open an outline | The old folder is only removed when a copy of everything that was ever written to it was read back, and nobody can add to it any more. A folder that is encrypted never gets a readable file. Adding and removing passkeys and changing the password never takes away the password or the recovery code. A longer password never counts as weaker |
| `Promises.dfy` | Not part of the app | The main results of the other files in one place. Weakening one needs the approval of a person: see [`CONTRIBUTING.md`](CONTRIBUTING.md) |
| `Cost.dfy` | Not part of the app | How many rows are looked at, at worst. See below |
| `Tree.dfy` | Not part of the app | Rows with depths are the same thing as trees |

Nothing is assumed: there are no `assume` statements, axioms or external functions, and CI fails if one appears. There are a few run-time checks (`expect`), which stop the program instead of computing a wrong answer if a sequence has billions of elements.

What the proofs do not cover:

- Dafny itself: the verifier, the translation to JavaScript, its runtime library and bignumber.js.
- The diagrams, which are drawn by Mermaid. It runs in a frame with a sandbox, which cannot reach the app or what is stored, and cannot send anything, and the app shows the result as an image.
- The ciphers, which are from the noble libraries, and that the files on Google Drive and in the browser are what the app wrote there.
- `web/`, the handwritten JavaScript for drawing, keys, the clipboard, storage and files. That only one tab can add the next change relies on the browser's database, and that only one device can, on Google Drive refusing an id that is taken. `web/core.js` replaces one function of Dafny's runtime (joining sequences), because the original fails on long texts.
- Whether the specifications say the right thing. For example, which part of a split item keeps the note is a choice, not a theorem.

The tests in `test/` run the generated code on examples from other applications, and the whole app in a browser.

## How long things take

The outline is one list of items, so most commands look at every item once: n steps for n items. An outline of 4,000 items takes about 20 milliseconds for a command, and one of 16,000 about 100.

`Cost.dfy` counts the rows that the basic functions look at, and proves bounds for the worst case. Dafny has no notion of time, so each count is a second function that makes the same choices as the first.

| What | At worst |
| --- | --- |
| Whether a lock, a backup or a checkpoint is due | Constant |
| The name of an item in the log | log n, by halving |
| What is nested under an item | The number of items under it |
| The path to an item | 2n, however deep it is |
| Nesting of pasted lines | Two for each line |
| Finding an item by its number | n, and it is proved that no smaller bound holds |

So nearly every command is an exception to a bound of log n, because it begins with finding an item and ends with a new list. Changing that needs another way to hold the outline, such as a balanced tree. `test/cost.test.mjs` counts the steps of all commands in the generated code at two sizes, and fails if one grows faster than the outline. One does: deleting many items at once that have mirrors elsewhere. For each of them a mirror takes its place, so it takes that number times n. With 400 of them among 2,000 items, that is about three seconds.

Mirrors find their originals in a table by name (`Names.dfy`), which is made once for a command. The specification still says it in the simple way, by going through all of them, and it is proved that the table gives the same.

## Security

[`SECURITY.md`](SECURITY.md) says what the app protects and what it does not, how to report a problem in private, and how to check that the site is what this code gives.

`trial.html` is a trial, and no page links to it: the whole app in a sandbox that has no storage and no network. It starts with an empty outline and keeps nothing. It shows if the app could work like this everywhere, and how fast typing is there.

## Working on it

You need [Dafny 4.11](https://github.com/dafny-lang/dafny/releases/tag/v4.11.0) and Node 22.

```sh
npm ci
npm run verify        # check the proofs, one to three minutes
npm run build         # generate the JavaScript and put the site in dist/
npm run serve         # http://localhost:8123
npm test              # test the generated code
npx playwright install chromium && npm run test:browser
```

Every pull request is a release with a version and release notes, and they are merged one at a time. [`CONTRIBUTING.md`](CONTRIBUTING.md) has the rules, and [`CHANGELOG.md`](CHANGELOG.md) the notes, which the app shows when you click the version next to its logo.

The generated JavaScript is not committed. `.github/workflows/site.yml` checks the proofs, generates it, runs the tests, deploys `main` to GitHub Pages, and adds a GitHub release. For that, set the source to "GitHub Actions" under Settings → Pages.

## No warranty

Bulletproof is provided as it is, without any warranty or guarantee. It can have errors, and you can lose data. It can also change, stop working or be discontinued at any time, without notice. The proofs do not change this: they cover only what is described above.

You use it at your own risk. As far as the law allows, its developer is not responsible for any loss or damage that comes from using the app or from not being able to use it, including lost data. Sections 15 to 17 of the [license](LICENSE) have the details. Download a backup regularly, and keep it somewhere else.

## License

[GNU Affero General Public License, version 3](LICENSE). The licenses of the libraries that the site includes are in [`web/notices.txt`](web/notices.txt).
