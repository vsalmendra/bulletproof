include "Markdown.dfy"
include "Document.dfy"
include "Timer.dfy"
include "History.dfy"
include "Undo.dfy"
include "Sync.dfy"
include "Outlines.dfy"
include "Vault.dfy"
include "Links.dfy"
include "Reminders.dfy"
include "Highlight.dfy"

// What the app promises. Not part of the app.
//
// Each lemma and method here states one promise in full, and is proved with
// what the other files prove. So the code can be written in another way, and
// its own lemmas can change, as long as these still hold. Weakening a promise,
// or changing what the words in it mean, needs the approval of a person: see
// "Changing a promise" in CONTRIBUTING.md.
//
// The names after "Code:" are what the promises are about. Everything else that
// a promise uses gives it its meaning, and is protected with it.
//
// Code: App.Command Timer.Command App.LockDue App.Looser App.Step App.Load App.Save App.Undo App.FromItems Opml.Read Timer.Step Timer.Record App.UndoLast
// Code: Edits.Move Mirror.TakePlace Mirror.Stand Format.Apply Format.Pieces Kinds.WithKind Board.Beside Calendar.Find
// Code: Links.Backlinks Links.RefIn Reminders.All Reminders.Due Entries.Report Highlight.Tokens Markdown.Inline Markdown.Plain Markdown.Read
// Code: Undo.Back Versions.Merge Versions.Replay View.OnScreenRows Paste.Level Vault.Next Vault.After Vault.Meet
// Code: Document.TextOf Vault.AddPasskey Vault.RemovePasskey Vault.SetPassword Search.Parse Timer.Overtime Text.Segments Links.Sign
module Promises {
  import opened Base
  import opened Text
  import opened Outline
  import App
  import Timer
  import Edits
  import Opml
  import Mirror
  import Format
  import Kinds
  import Board
  import Calendar
  import Links
  import Reminders
  import Entries
  import Highlight
  import Markdown
  import Document
  import Versions
  import History
  import Rows
  import Undo
  import Sync
  import Outlines
  import Vault
  import View
  import Search
  import Paste
  import Tasks

  // ----- The outline -----

  // No command makes the outline invalid, and mirrors agree after it.
  lemma StaysValid(t: Timer.State, c: Timer.Command, now: nat)
    requires Timer.Good(t)
    ensures Timer.Good(Timer.Step(t, c, now))
    ensures c.Tock? || Timer.Looks(c) || Mirror.Synced(Timer.Step(t, c, now).doc.items)
  {}

  lemma UndoGivesBack(a: App.State, c: App.Command)
    requires App.Good(a) && !c.Undo? && !c.Redo?
    requires (c.SetText? || c.SetNote?) ==> !c.join
    requires App.Step(a, c).doc != a.doc
    ensures App.Step(App.Step(a, c), App.Command.Undo).doc == a.doc
  { App.UndoStep(a, c); }

  lemma MovingKeepsContents(a: App.State, c: App.Command)
    requires App.Good(a)
    requires c.Indent? || c.Outdent? || c.MoveUp? || c.MoveDown? || c.MoveTo? || c.SetCollapsed? || c.ZoomTo?
             || c.ZoomOut? || c.Search? || c.ToggleHideDone? || c.SetCursor? || c.Extend?
    ensures Contents(App.Step(a, c).doc.items) == Contents(a.doc.items)
  { App.StepKeepsContents(a, c); }

  lemma MovingKeepsNesting(d: Edits.Doc, b: nat, e: nat, q: nat, dep: nat, i: nat, j: nat)
    requires Edits.Valid(d) && Block(d.items, b, e) && Fits(Remove(d.items, b, e), q, dep)
    ensures i < e - b && j < e - b ==> (Within(Edits.Move(d, b, e, q, dep).items, q + i, q + j) <==> Within(d.items, b + i, b + j))
    ensures i < |d.items| - (e - b) && j < |d.items| - (e - b) ==>
      (Within(Edits.Move(d, b, e, q, dep).items, After(q, e - b, i), After(q, e - b, j))
       <==> Within(d.items, After(b, e - b, i), After(b, e - b, j)))
  {
    if i < e - b && j < e - b { Edits.MoveKeepsInside(d, b, e, q, dep, i, j); }
    if i < |d.items| - (e - b) && j < |d.items| - (e - b) { Edits.MoveKeepsOthers(d, b, e, q, dep, i, j); }
  }

  lemma ShowsWhatItShould(s: seq<Item>, lo: nat, hi: nat, hideDone: bool, q: Search.Query, j: nat)
    requires lo <= hi <= |s|
    ensures j in View.OnScreenRows(s, lo, hi, hideDone, q) <==> lo <= j < hi && View.OnScreen(s, lo, hi, hideDone, q, j)
  { View.OnScreenRowsSpec(s, lo, hi, hideDone, q); }

  lemma PastesAsIndented(raw: seq<Item>, i: nat, j: nat)
    requires i < |raw| && j < |raw|
    ensures |Paste.Level(raw)| == |raw| && (Within(Paste.Level(raw), i, j) <==> Within(raw, i, j))
  { Paste.LevelNesting(raw, i, j); }

  // ----- Saving -----

  lemma BackupsLoseNothing(a: App.State)
    requires App.Good(a)
    ensures App.Load(App.Save(a)).Some?
    ensures App.Load(App.Save(a)).value.doc.items == Edits.Renumber(a.doc.items, 0)
  { App.LoadSave(a); }

  method SavingLosesNothing(l: History.Log, s: seq<Item>) returns (items: seq<Item>)
    requires History.Good(l) && WF(s) && Clean(s) && Distinct(s)
    ensures |items| == |s| && forall k :: 0 <= k < |s| ==> items[k] == s[k].(id := k)
  { items := History.SaveOpen(l, s); }

  // What others wrote is still there, unless the same item was written later.
  method SavingKeepsOthers(l: History.Log, s: seq<Item>) returns (r: History.Log, change: seq<Versions.Ver>)
    requires History.Good(l) && WF(s) && Clean(s) && Distinct(s)
    ensures History.Good(r) && r.table == Versions.Merge(l.table, change)
    ensures forall x, y :: x in l.table && y in change && x.id == y.id ==> Versions.Newer(y, x)
  { ghost var u, pos; r, change, u, pos := History.Save(l, s); }

  lemma OrderDoesNotMatter(a: seq<Versions.Ver>, b: seq<Versions.Ver>, c: seq<Versions.Ver>)
    requires Versions.Table(a) && Versions.Table(b) && Versions.Table(c)
    requires Versions.Immutable(a, b) && Versions.Immutable(b, c) && Versions.Immutable(a, c)
    ensures Versions.Merge(a, b) == Versions.Merge(b, a)
    ensures Versions.Merge(Versions.Merge(a, b), c) == Versions.Merge(a, Versions.Merge(b, c))
  { Versions.Commutes(a, b); Versions.Associates(a, b, c); }

  lemma CheckpointsAreEnough(s: seq<Versions.Ver>, a: seq<seq<Versions.Ver>>, b: seq<seq<Versions.Ver>>)
    ensures Versions.Replay(s, a + b) == Versions.Replay(Versions.Replay(s, a), b)
  { Versions.Checkpoint(s, a, b); }

  lemma UndoKeepsOthers(e: Undo.Edit, cur: Versions.Ver)
    requires Undo.GoodEdit(e) && Rows.GoodVer(cur) && cur.id == e.now.id
    ensures var r := Undo.Back(e, cur);
      && (cur.live && Undo.Styled(cur.item) != Undo.Styled(e.now.item) ==> r.live && Undo.Styled(r.item) == Undo.Styled(cur.item))
      && (cur.live && cur.item.note != e.now.item.note ==> r.live && r.item.note == cur.item.note)
      && (cur.live && r.live && (cur.parent, cur.pos) != (e.now.parent, e.now.pos) ==> r.parent == cur.parent && r.pos == cur.pos)
      && (!cur.live && e.now.live ==> !r.live)
  { Undo.OthersStay(e, cur); }

  // ----- Google Drive -----

  method ReadsEnough(s: seq<Sync.File>, have: nat) returns (r: seq<Sync.File>, top: nat, enough: bool)
    ensures forall f :: f in s ==> f.n <= top
    ensures enough ==> Sync.Enough(r, have, top)
    ensures Sync.Complete(s, top) ==> enough
  { r, top, enough := Sync.ToRead(s, have); }

  // The app says so if Google Drive has less than this device has seen there.
  method NoticesOldFiles(s: seq<Sync.File>, have: nat) returns (less: bool)
    ensures less <==> forall top: nat :: top >= have ==> !Sync.Complete(s, top)
  { less := Sync.Older(s, have); }

  method RemovesNothingNeeded(s: seq<Sync.File>, minAge: nat, max: nat) returns (r: seq<Sync.File>)
    ensures forall f :: f in r ==> f in s
    ensures forall t: seq<Sync.File>, top ::
      Sync.Complete(s, top) && (forall f :: f in s ==> f.n <= top) && (forall f :: f in s && f !in r ==> f in t) ==> Sync.Complete(t, top)
  { r := Sync.ToRemove(s, minAge, max); }

  method ConnectingKeepsOutlines(es: seq<Outlines.Entry>, account: string, fs: seq<Outlines.Folder>) returns (r: seq<Outlines.Entry>)
    requires Outlines.Apart(es)
    ensures Outlines.Apart(r) && es <= r
    ensures forall f :: Outlines.Counts(fs, f) && f.id != "" ==> Outlines.Held(r, account, f.id)
  { r := Outlines.Adopt(es, account, fs); }

  method OutlinesAreNotMixed(es: seq<Outlines.Entry>, account: string, fs: seq<Outlines.Folder>, was: string, blank: bool) returns (c: Outlines.Choice)
    ensures c.Existing? ==> (blank || c.folder.id == was) && !Outlines.Held(es, account, c.folder.id)
  { c := Outlines.Choose(es, account, fs, was, blank); }

  lemma WritesOnlyToItsAccount(e: Outlines.Entry, token: string, there: bool)
    requires Outlines.MayWrite(e, token, there)
    ensures e.folder != "" && e.account == token && there
  {}

  // ----- Encryption -----

  // From the beginning of a move on, whatever this device and others do, the
  // old folder only goes when a copy of everything in it was checked.
  lemma MovingFoldersLosesNothing(o: Vault.Old, d: Vault.Done, o': Vault.Old, d': Vault.Done, read: nat)
    ensures !o.closed && !o.removed && read <= o.written ==> Vault.Fine(o, Vault.Done(read, None, None, false, false))
    ensures Vault.Fine(o, d) && Vault.Step(o, d, o', d') ==> Vault.Fine(o', d')
    ensures Vault.Fine(o, d) && o.removed ==> o.closed && d.checked == Some(o.written)
  {}

  lemma EncryptedStaysEncrypted(mine: string, theirs: string)
    ensures Vault.Meet(mine, theirs) == Vault.Go && theirs != "" ==> Vault.Sealed(mine)
    ensures mine != "" && theirs == "" ==> Vault.Meet(mine, theirs) == Vault.AskReadable
  {}

  lemma PasswordStays(locks: seq<Vault.Lock>, new_: Vault.Lock, id: string)
    requires Vault.Safe(locks)
    ensures new_.kind == "passkey" ==> Vault.Safe(Vault.AddPasskey(locks, new_))
    ensures Vault.Safe(Vault.RemovePasskey(locks, id))
    ensures new_.kind == "password" ==> Vault.Safe(Vault.SetPassword(locks, new_))
  {}

  lemma LocksOnlyWhenAsked(now: int, used: int, left: Option<int>, after: int, leaving: bool, timing: bool)
    requires App.LockDue(now, used, left, after, leaving, timing)
    ensures (after > 0 && now - used >= after) || (leaving && left.Some?)
  {}

  // The app asks who it is before a setting that is looser.
  lemma StricterLocks(now: int, used: int, left: Option<int>, after: int, leaving: bool, after': int, leaving': bool, timing: bool)
    requires !App.Looser(after, leaving, after', leaving')
    requires App.LockDue(now, used, left, after, leaving, timing)
    ensures App.LockDue(now, used, left, after', leaving', timing)
  {}

  // ----- Time -----

  lemma StoppingGoesDown(t: Timer.State, c: Timer.Command, now: nat)
    requires Timer.Good(t)
    ensures Timer.Lower(t.doc.items, Timer.Step(t, c, now).doc.items, c)
  { Timer.StopsDownwards(t, c, now); }

  lemma UndoKeepsTime(t: Timer.State, c: seq<Timer.Change>)
    requires Timer.Good(t) && |t.past| > 0
    ensures App.UndoLast(Timer.Record(t, c)).doc == Timer.ChangeAll(App.UndoLast(t).doc, c)
  { Timer.UndoKeepsTime(t, c); }

  lemma ReportsAddUp(x: seq<Entries.Span>, a: nat, m: nat, b: nat)
    requires a <= m <= b
    ensures Entries.Seconds(Entries.Report(x, a, b)) == Entries.Tracked(x, a, b) == Entries.Tracked(x, a, m) + Entries.Tracked(x, m, b)
  { Entries.ReportSum(x, a, b); Entries.TrackedSplit(x, a, m, b); }

  // ----- Parts of an item -----

  lemma StyleChangesNothingElse(m: seq<Format.Mark>, a: nat, b: nat, k: string, i: int, j: string)
    requires Format.GoodKind(k)
    ensures a <= i < b && Format.Group(j) == Format.Group(k) ==> (Format.Styled(Format.Apply(m, a, b, k), i, j) <==> j == k)
    ensures !(a <= i < b && Format.Group(j) == Format.Group(k)) ==> (Format.Styled(Format.Apply(m, a, b, k), i, j) <==> Format.Styled(m, i, j))
  { Format.ApplyStyles(m, a, b, k, i, j); }

  lemma DrawingKeepsTheText(x: Item, code: string, lang: string)
    ensures Format.JoinPieces(Format.Pieces(x)) == x.text
    ensures Highlight.Join(Highlight.Tokens(code, lang)) == code
  {}

  lemma KindChangesNothingElse(x: Item, k: string, j: string)
    requires CleanItem(x) && (k == "" || Kinds.IsKind(k))
    ensures var r := Kinds.WithKind(x, k); r == x.(meta := r.meta) && (j != Kinds.KindKey() ==> Get(r.meta, j) == Get(x.meta, j))
  {}

  lemma LinkedFromIsComplete(s: seq<Item>, ref: string, id: nat)
    ensures id in Links.Backlinks(s, ref) <==> exists k :: 0 <= k < |s| && s[k].id == id && !Mirror.IsMirror(s[k]) && Links.Links(s[k], ref)
  {}

  lemma RemindersComeOnce(s: seq<Item>, m: Reminders.Reminder, a: nat, b: nat, c: nat)
    requires a <= b <= c && m in Reminders.All(s)
    ensures m in Reminders.Due(Reminders.All(s), a, c) <==> m in Reminders.Due(Reminders.All(s), a, b) || m in Reminders.Due(Reminders.All(s), b, c)
    ensures !(m in Reminders.Due(Reminders.All(s), a, b) && m in Reminders.Due(Reminders.All(s), b, c))
  { Reminders.Once(m, a, b, c); }

  lemma MirrorTakesOver(before: Edits.Doc, d: Edits.Doc, j: nat, k: nat)
    requires Edits.Valid(before) && Edits.Valid(d) && j < |before.items| && k < |d.items|
    ensures var r := Mirror.TakePlace(before, d, j, k).items; var e := End(before.items, j);
            |r| == |d.items| + (e - j - 1) && Mirror.Plain(r[k..k + (e - j)]) == Mirror.Plain(before.items[j..e])
  { Mirror.TakePlaceKeeps(before, d, j, k); }

  // A text is the same after it was exported and imported, with or without styles.
  lemma ExportKeepsTheText(x: Item)
    ensures Markdown.Inline(Document.TextOf(x), 0, Empty, Markdown.Nothing()).text.Seq() == x.text
  { assert Document.Reading(Document.TextOf(x)) == x.text; }

  lemma PlainTextHasNoMarkdown(t: string)
    ensures var r := Markdown.Inline(Markdown.Plain(t), 0, Empty, Markdown.Nothing()); r.text.Seq() == t && r.marks == []
  { Markdown.PlainIsPlain(Markdown.Plain(t), 0, t, Markdown.Nothing()); }
}
