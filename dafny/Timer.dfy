include "App.dfy"
include "Entries.dfy"
include "Calendar.dfy"

// Time tracking and timed sessions on top of the outliner.
//
// Everything lasting is kept in the outline: the project's time in entries, a
// session in one item, and the time of a task in the task's metadata. Only the
// time since the last write is kept apart.
module Timer {
  import opened Base
  import opened Text
  import opened Outline
  import opened Edits
  import opened Dates
  import opened Tasks
  import opened Entries
  import App
  import Calendar
  import Mirror

  // ----- More metadata keys -----

  function OpenKey(): string { "own-open" }        // "yes" on the session that is going on
  function ListKey(): string { "own-list" }        // a session's timed list, by reference
  function PlannedKey(): string { "own-planned" }  // a session's planned length in milliseconds
  function SpentKey(): string { "own-spent" }      // a session's length so far in milliseconds
  function TasksKey(): string { "own-tasks" }      // how many tasks were completed in a finished session
  function LogKey(): string { "own-log" }          // the references of the interrupted tasks, one after the other
  function LengthKey(): string { "length" }    // the length for new sessions of a list, in minutes
  function PinKey(): string { "own-pin" }          // "yes" on the task that was chosen by hand

  // ----- State -----

  // `last` is when time was last counted, and `pending` is the time counted
  // since it was last written to the outline, both in milliseconds.
  datatype State = State(app: App.State, last: nat, pending: nat)

  ghost predicate Good(t: State) { App.Good(t.app) }

  function Items(t: State): seq<Item> { t.app.doc.items }

  function EntryRow(s: seq<Item>): Option<nat> { RowWith(s, RunningKey(), "yes", 0) }
  function SessionRow(s: seq<Item>): Option<nat> { RowWith(s, OpenKey(), "yes", 0) }

  // The timed list of the session that is going on.
  function SessionList(s: seq<Item>): (r: Option<nat>)
    ensures r.Some? ==> r.value < |s|
  {
    match SessionRow(s)
    case None => None
    case Some(i) => var ref := Value(s[i], ListKey()); if ref == "" then None else RowWith(s, RefKey(), ref, 0)
  }

  function PinnedIn(s: seq<Item>, i: nat, hi: nat): (r: Option<nat>)
    requires i <= |s| && hi <= |s|
    ensures r.Some? ==> i <= r.value < hi && Open(s[r.value])
    decreases |s| - i
  {
    if i >= hi then None else if Flag(s[i], PinKey()) && Open(s[i]) then Some(i) else PinnedIn(s, i + 1, hi)
  }

  // The task of a list that receives time: the one chosen by hand while it is
  // open, or else the next one.
  function ActiveIn(s: seq<Item>, list: nat): (r: Option<nat>)
    requires list < |s|
    ensures r.Some? ==> r.value < |s|
  {
    var p := PinnedIn(s, list + 1, End(s, list));
    if p.Some? then p else ActiveTask(s, list)
  }

  // The row of the task that receives time now, which can be a mirror, and the
  // identifier of the item that the time is stored on. It is stored once, on
  // the original.
  function ReceivingAt(s: seq<Item>): (r: Option<(nat, nat)>)
    ensures r.Some? ==> r.value.0 < |s|
  {
    match SessionList(s)
    case None => None
    case Some(l) =>
      var v := Mirror.Stand(s, l);
      match ActiveIn(v, l) case None => None case Some(i) => Some((i, v[i].id))
  }

  function Receiving(s: seq<Item>): Option<nat>
  {
    match ReceivingAt(s) case None => None case Some((_, id)) => Some(id)
  }

  // ----- Changes that are not part of the undo history -----

  // Counting time must not be undone by undoing an edit. So these changes are
  // made to the current outline and to every outline that undo and redo can
  // return to.
  datatype Change =
    | PutKey(id: nat, key: string, value: string)
    | DropKey(id: nat, key: string)
    | AddTo(id: nat, key: string, n: nat)
    | PutText(id: nat, text: string)
    | PutNote(id: nat, note: string)
    | MakeHome(id: nat)                        // uses the identifiers id, id + 1 and id + 2
    | Append(mark: string, x: Item)            // as the last item of a special bullet
    | Adopt(list: nat, session: string)
    | ResetList(list: nat)

  function Change1(d: Doc, c: Change): (r: Doc)
    requires Valid(d)
    ensures Valid(r) && r.next >= d.next
  {
    match c
    case MakeHome(id) =>
      var d1 := Ensure(d, id, 0, Titled(id, 0, "Time tracking", HomeMark()), None);
      var d2 := Ensure(d1, id + 1, 1, Titled(id + 1, 1, "Sessions", SessionsMark()), Some(HomeMark()));
      Ensure(d2, id + 2, 1, Titled(id + 2, 1, "Time entries", EntriesMark()), Some(HomeMark()))
    case Append(mark, x) =>
      (match RowWith(d.items, MarkKey(), mark, 0)
       case None => d
       case Some(i) => if CleanCheck(x) then InsertAs(d, End(d.items, i), x.(depth := d.items[i].depth + 1)) else d)
    case Adopt(list, session) =>
      var i := IndexOf(d.items, list);
      if i == |d.items| then d else MapRows(d, i + 1, End(d.items, i), c)
    case ResetList(list) =>
      var i := IndexOf(d.items, list);
      if i == |d.items| then d else MapRows(d, i, End(d.items, i), c)
    case _ =>
      var i := IndexOf(d.items, c.id);
      if i == |d.items| then d else MapRows(d, i, i + 1, c)
  }

  // What a change does to one item. It never touches the place of an item.
  function Item1(x: Item, c: Change): (r: Item)
    requires CleanItem(x)
    ensures CleanItem(r) && r.id == x.id && r.depth == x.depth
  {
    match c
    case PutKey(_, k, v) => if Key(k) then x.(meta := Put(x.meta, k, ToNote(v))) else x
    case DropKey(_, k) => x.(meta := Drop(x.meta, k))
    case AddTo(_, k, n) => if Key(k) then x.(meta := Put(x.meta, k, ToNote(NatText(Amount(x, k) + n)))) else x
    case PutText(_, text) => x.(text := ToText(text))
    case PutNote(_, note) => x.(note := ToNote(note))
    case Adopt(_, session) =>
      if x.done && Named(x) && Value(x, SessionKey()) == "" then x.(meta := Put(x.meta, SessionKey(), ToNote(session))) else x
    case ResetList(_) => x.(meta := Drop(Drop(x.meta, MsKey()), BreaksKey()))
    case _ => x
  }

  function MapRows(d: Doc, b: nat, e: nat, c: Change): (r: Doc)
    requires Valid(d) && b <= e <= |d.items|
    ensures Valid(r) && r.next == d.next && |r.items| == |d.items|
    ensures forall k :: 0 <= k < |d.items| ==> r.items[k] == (if b <= k < e then Item1(d.items[k], c) else d.items[k])
  {
    if e == b + 1 then d.(items := d.items[b := Item1(d.items[b], c)])
    else d.(items := seq(|d.items|, k requires 0 <= k < |d.items| => if b <= k < e then Item1(d.items[k], c) else d.items[k]))
  }

  function Titled(id: nat, depth: nat, text: string, mark: string): Item
  {
    Item(id, depth, text, "", false, true, [Pair(MarkKey(), mark)])
  }

  predicate CleanCheck(x: Item)
    ensures CleanCheck(x) ==> CleanItem(x)
  {
    var one := [x.(depth := 0)];
    assert one[0] == x.(depth := 0);
    App.IsValidRestore(one)
  }

  // Inserts an item with the identifier it has. If that one is not new, this
  // outline already has the item, and nothing changes.
  function InsertAs(d: Doc, q: nat, x: Item): (r: Doc)
    requires Valid(d) && CleanItem(x) && Fits(d.items, q, x.depth)
    ensures Valid(r) && r.next >= d.next
  {
    if x.id < d.next then d else AddRows(d.(next := x.id), q, [x])
  }

  // Adds a special bullet, at the end of the outline or of another one, unless
  // the outline has it.
  function Ensure(d: Doc, id: nat, depth: nat, x: Item, parent: Option<string>): (r: Doc)
    requires Valid(d) && x.id == id
    ensures Valid(r) && r.next >= d.next
  {
    if !CleanCheck(x) || RowWith(d.items, MarkKey(), Value(x, MarkKey()), 0).Some? then d
    else match parent
      case None => InsertAs(d, |d.items|, x.(depth := 0))
      case Some(mark) =>
        match RowWith(d.items, MarkKey(), mark, 0)
        case None => d
        case Some(i) => InsertAs(d, End(d.items, i), x.(depth := d.items[i].depth + 1))
  }

  function ChangeAll(d: Doc, c: seq<Change>): (r: Doc)
    requires Valid(d)
    ensures Valid(r)
    decreases |c|
  {
    if |c| == 0 then d else ChangeAll(Change1(d, c[0]), c[1..])
  }

  function Record(t: State, c: seq<Change>): (r: State)
    requires Good(t)
    ensures Good(r)
    ensures r.app.doc == ChangeAll(t.app.doc, c)
    ensures |r.app.past| == |t.app.past|
    ensures forall k :: 0 <= k < |t.app.past| ==> r.app.past[k].doc == ChangeAll(t.app.past[k].doc, c)
  {
    if |c| == 0 then t
    else
      var a := t.app;
      assert forall k :: 0 <= k < |a.past| ==> Valid(a.past[k].doc);
      assert forall k :: 0 <= k < |a.future| ==> Valid(a.future[k].doc);
      t.(app := a.(
        doc := ChangeAll(a.doc, c),
        past := seq(|a.past|, k requires 0 <= k < |a.past| => a.past[k].(doc := ChangeAll(a.past[k].doc, c))),
        future := seq(|a.future|, k requires 0 <= k < |a.future| => a.future[k].(doc := ChangeAll(a.future[k].doc, c)))))
  }

  // Undoing an edit after time was counted gives the outline from before the
  // edit, with the counted time in it.
  lemma UndoKeepsTime(t: State, c: seq<Change>)
    requires Good(t) && |t.app.past| > 0
    ensures App.UndoLast(Record(t, c).app).doc == ChangeAll(App.UndoLast(t.app).doc, c)
  {}

  // An identifier that no outline in the history has used.
  function NewId(t: State): (r: nat)
    ensures r >= t.app.doc.next
  {
    HighestNext(t.app.future, 0, HighestNext(t.app.past, 0, t.app.doc.next))
  }

  function HighestNext(h: seq<App.Snapshot>, i: nat, n: nat): (r: nat)
    requires i <= |h|
    ensures r >= n
    ensures forall k :: i <= k < |h| ==> r >= h[k].doc.next
    decreases |h| - i
  {
    if i == |h| then n else HighestNext(h, i + 1, if h[i].doc.next > n then h[i].doc.next else n)
  }

  // ----- Counting time -----

  // A longer gap than this means that the computer was asleep.
  function MaxGap(): nat { 90000 }

  // Counts the time since the last call for the session that is going on.
  function Count(t: State, now: nat): State
  {
    var gap := if now > t.last then now - t.last else 0;
    if SessionRow(Items(t)).None? then t.(last := now, pending := 0)
    else t.(last := now, pending := t.pending + if gap > MaxGap() then MaxGap() else gap)
  }

  // The counted time goes to the session and to the task that receives it.
  function Pending(t: State): seq<Change>
  {
    if t.pending == 0 then []
    else match SessionRow(Items(t))
      case None => []
      case Some(i) =>
        [AddTo(Items(t)[i].id, SpentKey(), t.pending)]
        + (match Receiving(Items(t)) case None => [] case Some(id) => [AddTo(id, MsKey(), t.pending)])
  }

  function Flush(t: State): (r: State)
    requires Good(t)
    ensures Good(r) && r.pending == 0
  {
    Record(t, Pending(t)).(pending := 0)
  }

  // Adding an amount to an item raises what is stored on it by that amount.
  lemma AddToAdds(x: Item, k: string, n: nat, id: nat)
    requires CleanItem(x) && Key(k)
    ensures Amount(Item1(x, AddTo(id, k, n)), k) == Amount(x, k) + n
    ensures forall j :: j != k ==> Value(Item1(x, AddTo(id, k, n)), j) == Value(x, j)
  {
    var v := NatText(Amount(x, k) + n);
    NatRoundTrip(Amount(x, k) + n);
    assert CleanNote(v);
  }

  // ----- Tracking a project -----

  // The reference of an item, and the change that gives it one if it has none.
  // References are made from the time, so that they differ between outlines.
  function RefOf(s: seq<Item>, i: nat, seed: nat): (string, seq<Change>)
    requires i < |s|
  {
    var ref := Value(s[i], RefKey());
    if ref != "" then (ref, []) else
      var new_ := FreshRef(s, seed, |s|);
      (new_, [PutKey(s[i].id, RefKey(), new_)])
  }

  function FreshRef(s: seq<Item>, seed: nat, tries: nat): string
    decreases tries
  {
    if tries == 0 || RowWith(s, RefKey(), NatText(seed), 0).None? then NatText(seed) else FreshRef(s, seed + 1, tries - 1)
  }

  predicate Special(s: seq<Item>, i: nat)
    requires i < |s|
  {
    Value(s[i], MarkKey()) != ""
  }

  // Starts tracking the project that contains an item. If another project is
  // being tracked, that entry ends first. `wall` is the time in seconds.
  function StartTracking(t: State, id: nat, wall: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    var i := IndexOf(s, id);
    if i == |s| then t
    else
      var p := ProjectOf(s, i);
      var ref := Value(s[p], RefKey());
      if Special(s, p) then t
      else if EntryRow(s).Some? && ref != "" && Value(s[EntryRow(s).value], ProjectKey()) == ref then t
      else
        var t1 := StopTracking(t, wall, now);
        var s1 := Items(t1);
        var q := IndexOf(s1, s[p].id);
        if q == |s1| then t1
        else
          var (r, give) := RefOf(s1, q, now);
          var name := LineName(s1[q].text);
          var fresh_ := NewId(t1);
          Record(t1, give + [MakeHome(fresh_), Append(EntriesMark(),
            Item(fresh_ + 3, 0, EntryText(wall, None, name), "", false, false,
                 [Pair(RunningKey(), "yes"), Pair(StartKey(), NatText(wall)), Pair(ProjectKey(), r), Pair(NameKey(), name)]))])
  }

  // Ends the entry that is running. That also ends the session, if there is
  // one.
  function StopTracking(t: State, wall: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var t := EndSession(t, wall, now);
    var s := Items(t);
    match EntryRow(s)
    case None => t
    case Some(i) =>
      var x := s[i];
      match SpanOf(s, x, wall)
      case None => Record(t, [DropKey(x.id, RunningKey())])
      case Some(span) =>
        // The name as it was written, so that a later change by hand is noticed.
        var name := match ReadLine(x.text) case Some(l) => l.name case None => span.name;
        Record(t, [PutText(x.id, EntryText(span.start, Some(span.end), name)),
                   PutKey(x.id, StartKey(), NatText(span.start)), PutKey(x.id, EndKey(), NatText(span.end)),
                   DropKey(x.id, RunningKey())])
  }

  // ----- Sessions -----

  function DefaultLength(): nat { 60 }

  function LengthOf(x: Item): (r: nat)
    ensures 1 <= r <= 600
  {
    var n := Amount(x, LengthKey()); if 1 <= n <= 600 then n else DefaultLength()
  }

  // A session starts for a timed list, and only while its project is tracked.
  predicate CanStart(s: seq<Item>, i: nat)
    requires WF(s) && i < |s|
  {
    Flag(s[i], TimedKey()) && SessionRow(s).None? &&
    match EntryRow(s)
    case None => false
    case Some(e) => var ref := Value(s[ProjectOf(s, i)], RefKey()); ref != "" && Value(s[e], ProjectKey()) == ref
  }

  function StartSession(t: State, id: nat, wall: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    var i := IndexOf(s, id);
    if i == |s| || !CanStart(s, i) then t
    else
      var (list, give) := RefOf(s, i, now);
      var session := FreshRef(s, now + 1, |s|);
      var fresh_ := NewId(t);
      Record(t, give + [MakeHome(fresh_), Append(SessionsMark(),
        Item(fresh_ + 3, 0, DayText(wall) + "T" + ClockText(wall), "", false, false,
             [Pair(OpenKey(), "yes"), Pair(RefKey(), session), Pair(ListKey(), list),
              Pair(StartKey(), NatText(wall)), Pair(PlannedKey(), NatText(LengthOf(s[i]) * 60000))])),
        Adopt(id, session)]).(last := now, pending := 0)
  }

  function EndSession(t: State, wall: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var t := Flush(Count(t, now));
    var s := Items(t);
    match SessionRow(s)
    case None => t
    case Some(i) =>
      var x := s[i];
      var start := Amount(x, StartKey());
      var end := if wall < start then start else wall;
      var tasks := TasksOf(s, x);
      Record(t, [PutKey(x.id, EndKey(), NatText(end)), PutKey(x.id, TasksKey(), NatText(tasks)), DropKey(x.id, OpenKey()),
                 PutNote(x.id, SessionNote(x, start, end, tasks))])
  }

  // How many tasks of its list were completed in a session.
  function TasksOf(s: seq<Item>, x: Item): nat
  {
    var ref := Value(x, RefKey());
    var list := Value(x, ListKey());
    if ref == "" || list == "" then Amount(x, TasksKey())
    else if !Flag(x, OpenKey()) then Amount(x, TasksKey())
    else match RowWith(s, RefKey(), list, 0)
      case None => 0
      case Some(l) => DoneLeaves(Mirror.Stand(s, l), l + 1, End(s, l), ref)
  }

  function SessionNote(x: Item, start: nat, end: nat, tasks: nat): string
  {
    var breaks := |Words(Value(x, LogKey()))|;
    DayText(start) + " " + ClockText(start) + Dash() + EndText(start, end)
    + ", " + Units(Amount(x, SpentKey())) + " of " + Units(Amount(x, PlannedKey()))
    + ", " + NatText(tasks) + (if tasks == 1 then " task" else " tasks")
    + (if breaks == 0 then "" else ", " + NatText(breaks) + (if breaks == 1 then " interruption" else " interruptions"))
  }

  // ----- Interruptions -----

  function Interrupt(t: State, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    match SessionRow(s)
    case None => t
    case Some(i) =>
      match Receiving(s)
      case None => Record(t, [PutKey(s[i].id, LogKey(), Value(s[i], LogKey()) + " -")])
      case Some(id) =>
        var k := IndexOf(s, id);
        if k == |s| then t
        else
          var (ref, give) := RefOf(s, k, now);
          Record(t, give + [AddTo(id, BreaksKey(), 1), PutKey(s[i].id, LogKey(), Value(s[i], LogKey()) + " " + ref)])
  }

  // Takes back the last interruption, on the task that it was counted for.
  function Uninterrupt(t: State): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    match SessionRow(s)
    case None => t
    case Some(i) =>
      var log := Words(Value(s[i], LogKey()));
      if |log| == 0 then t
      else
        var last := log[|log| - 1];
        var rest := Concat(seq(|log| - 1, k requires 0 <= k < |log| - 1 => " " + log[k]));
        var back := match RowWith(s, RefKey(), last, 0)
          case None => []
          case Some(k) =>
            var n := Amount(s[k], BreaksKey());
            [if n <= 1 then DropKey(s[k].id, BreaksKey()) else PutKey(s[k].id, BreaksKey(), NatText(n - 1))];
        Record(t, back + [PutKey(s[i].id, LogKey(), rest)])
  }

  // ----- Completing tasks -----

  // An item that is completed remembers the session. It folds when nothing
  // under it is left to do.
  function Tick(s: seq<Item>, k: nat, done: bool, session: string): (r: Item)
    requires k < |s| && CleanItem(s[k])
    ensures CleanItem(r) && r.id == s[k].id && r.depth == s[k].depth
  {
    var x := s[k];
    var meta := Drop(Drop(x.meta, SessionKey()), PinKey());
    if !done then x.(done := false, meta := meta, collapsed := false)
    else
      var fold := k + 1 < End(s, k) && (Flag(x, SingleKey()) || AllTicked(s, k + 1, End(s, k)));
      x.(done := true, collapsed := x.collapsed || fold,
         meta := if session == "" then meta else Put(meta, SessionKey(), ToNote(session)))
  }

  predicate AllTicked(s: seq<Item>, i: nat, e: nat)
    requires e <= |s|
  {
    forall k :: i <= k < e ==> s[k].done || !Named(s[k])
  }

  function TickRun(d: Doc, b: nat, e: nat, done: bool, session: string): (r: Doc)
    requires Valid(d) && b < e <= |d.items|
    ensures Valid(r) && |r.items| == |d.items|
  {
    d.(items := seq(|d.items|, k requires 0 <= k < |d.items| =>
      if b <= k < e && d.items[k].depth == d.items[b].depth && d.items[k].done != done
      then Tick(d.items, k, done, session) else d.items[k]))
  }

  // Completes items or the reverse. Outside timed lists this is the plain
  // command of the outliner.
  function Toggle(t: State, x: nat, y: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var a := t.app;
    var plain := t.(app := App.Step(a, App.ToggleDone(x, y)));
    match App.RunOf(a, x, y)
    case None => plain
    case Some((b, e)) =>
      var s := a.doc.items;
      if ListOf(s, b).None? || Flag(s[b], TimedKey()) then plain
      else
        var session := match SessionRow(s)
          case Some(i) => if SessionList(s) == ListOf(s, b) then Value(s[i], RefKey()) else ""
          case None => "";
        t.(app := App.Settle(App.Commit(a, TickRun(a.doc, b, e, !AllDone(s, b, e), session), a.cursor, App.NoGroup)))
  }

  // ----- Commands -----

  datatype Command =
    | Edit(c: App.Command)
    | ToggleTimed(id: nat)
    | ToggleSingle(id: nat)
    | TogglePin(id: nat)
    | SetLength(id: nat, minutes: nat)
    | ResetTimes(id: nat)
    | SetTime(id: nat, ms: nat)                // the time of an item, with what is nested under it
    | SetAllotted(id: nat, minutes: nat)       // 0 for the usual time
    | DropItem(id: nat)                        // an item that need not be on the page
    | OpenDay(day: nat)
    | GiveRefs(x: nat, y: nat, now: nat)       // so that mirrors can refer to the items
    | Track(id: nat, wall: nat, now: nat)
    | Pause(wall: nat, now: nat)
    | Begin(id: nat, wall: nat, now: nat)
    | Finish(wall: nat, now: nat)
    | Break(now: nat)
    | Unbreak
    | Tock(now: nat)
    | Write

  // The time to store on row i itself so that its total becomes ms. The time of
  // the items under it is theirs, so the total cannot be less than that.
  function OwnTime(s: seq<Item>, i: nat, ms: nat): nat
    requires i < |s|
  {
    var rest := Sum(s, MsKey(), i + 1, End(s, i));
    if ms > rest then ms - rest else 0
  }

  // Setting the time of an item makes its total what was asked for.
  lemma SetTimeSets(d: Doc, i: nat, ms: nat)
    requires Valid(d) && i < |d.items| && ms >= Sum(d.items, MsKey(), i + 1, End(d.items, i))
    ensures Total(Change1(d, PutKey(d.items[i].id, MsKey(), NatText(OwnTime(d.items, i, ms)))).items, MsKey(), i) == ms
  {
    var s := d.items;
    var n := OwnTime(s, i, ms);
    var c := PutKey(s[i].id, MsKey(), NatText(n));
    var q := Change1(d, c).items;
    assert IndexOf(s, s[i].id) == i;
    assert Amount(Item1(s[i], c), MsKey()) == n by { PutAmount(s[i], MsKey(), n); }
    TotalOf(s, q, i, n);
  }

  lemma PutAmount(x: Item, k: string, n: nat)
    requires CleanItem(x) && Key(k)
    ensures Amount(Item1(x, PutKey(x.id, k, NatText(n))), k) == n
  {
    NatRoundTrip(n);
    assert CleanNote(NatText(n));
  }

  lemma TotalOf(s: seq<Item>, q: seq<Item>, i: nat, n: nat)
    requires |s| == |q| && i < |s| && Amount(q[i], MsKey()) == n
    requires forall k :: 0 <= k < |s| ==> q[k].depth == s[k].depth && (k != i ==> q[k] == s[k])
    ensures Total(q, MsKey(), i) == n + Sum(s, MsKey(), i + 1, End(s, i))
  {
    SameEnd(s, q, i + 1, s[i].depth);
    SameSum(s, q, MsKey(), i + 1, End(s, i));
  }

  lemma SameEnd(s: seq<Item>, q: seq<Item>, i: nat, d: nat)
    requires |s| == |q| && i <= |s| && forall k :: 0 <= k < |s| ==> s[k].depth == q[k].depth
    ensures NextAt(s, i, d) == NextAt(q, i, d)
    decreases |s| - i
  {
    if i < |s| { SameEnd(s, q, i + 1, d); }
  }

  lemma SameSum(s: seq<Item>, q: seq<Item>, k: string, i: nat, j: nat)
    requires |s| == |q| && i <= j <= |s| && forall n :: i <= n < j ==> s[n] == q[n]
    ensures Sum(s, k, i, j) == Sum(q, k, i, j)
    decreases j - i
  {
    if i < j { SameSum(s, q, k, i + 1, j); }
  }

  function SetFlag(t: State, id: nat, key: string): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var i := IndexOf(Items(t), id);
    if i == |Items(t)| || !Key(key) then t
    else
      var x := Items(t)[i];
      var meta := if Flag(x, key) then Drop(x.meta, key) else Put(x.meta, key, "yes");
      t.(app := App.Commit(t.app, SetItem(t.app.doc, i, x.(meta := meta)), t.app.cursor, App.NoGroup))
  }

  function Unpin(s: seq<Item>, i: nat): seq<Change>
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then [] else (if Flag(s[i], PinKey()) then [DropKey(s[i].id, PinKey())] else []) + Unpin(s, i + 1)
  }

  // Gives references to the items of a run that have none.
  function Refs(s: seq<Item>, top: nat, i: nat, e: nat, seed: nat): seq<Change>
    requires i <= e <= |s|
    decreases e - i
  {
    if i == e then []
    else if s[i].depth != top || Mirror.IsMirror(s[i]) || Value(s[i], RefKey()) != "" then Refs(s, top, i + 1, e, seed)
    else
      var ref := FreshRef(s, seed, |s|);
      [PutKey(s[i].id, RefKey(), ref)]
      + Refs(s, top, i + 1, e, (match Digits(ref) case Some(n) => n case None => seed) + 1)
  }

  // Commands about an item apply to the original in case of a mirror.
  function Resolved(s: seq<Item>, c: Command): Command
  {
    match c
    case ToggleTimed(id) => ToggleTimed(Mirror.OwnId(s, id))
    case ToggleSingle(id) => ToggleSingle(Mirror.OwnId(s, id))
    case TogglePin(id) => TogglePin(Mirror.OwnId(s, id))
    case SetLength(id, n) => SetLength(Mirror.OwnId(s, id), n)
    case ResetTimes(id) => ResetTimes(Mirror.OwnId(s, id))
    case SetTime(id, ms) => SetTime(Mirror.OwnId(s, id), ms)
    case SetAllotted(id, n) => SetAllotted(Mirror.OwnId(s, id), n)
    case Begin(id, wall, now) => Begin(Mirror.OwnId(s, id), wall, now)
    case _ => c
  }

  // Makes mirrors agree with their originals after a command. After an edit,
  // what was changed last wins. Undo and time tracking change originals only.
  function Tidy(t: State, c: Command, r: State): (q: State)
    requires Good(t) && Good(r)
    ensures Good(q)
    ensures c.Tock? || Looks(c) || Mirror.Synced(Items(q))
  {
    if c.Tock? || Looks(c) then r
    else if (c.Edit? && !c.c.Undo? && !c.c.Redo? && !c.c.Replace?) || c.DropItem? then
      var d := r.app.doc;
      var a := r.app.(doc := Mirror.Mend(t.app.doc, d));
      if c.Edit? && (c.c.SetText? || c.c.SetNote?) then r.(app := a)
      else
        // Items that were put under a mirror are under its original now.
        var over := match a.cursor
          case Caret(id, _, _) => Mirror.MirrorOver(d.items, id)
          case Range(_, id) => Mirror.MirrorOver(d.items, id)
          case Nowhere => None;
        r.(app := App.Settle(if over.Some? then a.(at := a.at + [over.value]) else a))
    else r.(app := App.Settle(r.app.(doc := Mirror.Sync(r.app.doc))))
  }

  // Commands that only look around.
  predicate Looks(c: Command)
  {
    c.Edit? && (c.c.SetCursor? || c.c.Extend? || c.c.Search? || c.c.ZoomTo? || c.c.ZoomOut? || c.c.ToggleHideDone?)
  }

  function Apply(t: State, c: Command): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    match c
    case Edit(ToggleDone(x, y)) => Toggle(t, x, y)
    case Edit(k) => t.(app := App.Step(t.app, k))
    case ToggleTimed(id) => SetFlag(t, id, TimedKey())
    case ToggleSingle(id) => SetFlag(t, id, SingleKey())
    case TogglePin(id) =>
      var i := IndexOf(s, id);
      if i == |s| then t
      else Record(t, Unpin(s, 0) + if Flag(s[i], PinKey()) then [] else [PutKey(id, PinKey(), "yes")])
    case SetLength(id, n) =>
      var m := if n < 1 then 1 else if n > 600 then 600 else n;
      // The length of a session that is going on changes with it.
      var i := IndexOf(s, id);
      Record(t, [PutKey(id, LengthKey(), NatText(m))]
        + if i < |s| && SessionList(s) == Some(i) && SessionRow(s).Some?
          then [PutKey(s[SessionRow(s).value].id, PlannedKey(), NatText(m * 60000))] else [])
    case ResetTimes(id) =>
      var i := IndexOf(s, id);
      Record(t, [ResetList(id)]
        + if i < |s| && SessionList(s) == Some(i) && SessionRow(s).Some?
          then [PutKey(s[SessionRow(s).value].id, SpentKey(), "0"), DropKey(s[SessionRow(s).value].id, LogKey())] else [])
        .(pending := 0)
    case SetTime(id, ms) =>
      // What was counted until now is replaced too.
      var t := Flush(t);
      var i := IndexOf(Items(t), id);
      if i == |Items(t)| then t else Record(t, [PutKey(id, MsKey(), NatText(OwnTime(Items(t), i, ms)))])
    case SetAllotted(id, n) =>
      Record(t, [if n == 0 then DropKey(id, AllottedKey()) else PutKey(id, AllottedKey(), NatText(if n > 6000 then 6000 else n))])
    case DropItem(id) =>
      var i := IndexOf(s, id);
      if i == |s| || End(s, i) - i == |s| then t
      else t.(app := App.Settle(App.Commit(t.app, Edits.Delete(t.app.doc, i, End(s, i)), t.app.cursor, App.NoGroup)))
    case GiveRefs(x, y, now) =>
      (match App.RunOf(t.app, x, y)
       case None =>
         // The item need not be on the page.
         var i := IndexOf(s, x);
         if i == |s| then t else Record(t, Refs(s, s[i].depth, i, i + 1, now))
       case Some((b, e)) => Record(t, Refs(s, s[b].depth, b, e, now)))
    case OpenDay(day) => t.(app := Calendar.OpenDay(t.app, day))
    case Track(id, wall, now) => StartTracking(t, id, wall, now)
    case Pause(wall, now) => StopTracking(t, wall, now)
    case Begin(id, wall, now) => StartSession(t, id, wall, now)
    case Finish(wall, now) => EndSession(t, wall, now)
    case Break(now) => Interrupt(t, now)
    case Unbreak => Uninterrupt(t)
    case Tock(now) => Count(t, now)
    case Write => Flush(t)
  }

  // Runs one command. The outline stays valid, and time that was counted
  // before the command goes to the task that was receiving it then.
  function Step(t: State, c: Command): (r: State)
    requires Good(t)
    ensures Good(r)
    ensures c.Tock? || Looks(c) || Mirror.Synced(Items(r))
  {
    var c := Resolved(Items(t), c);
    Tidy(t, c, Run(t, c))
  }

  function Run(t: State, c: Command): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    if t.pending == 0 || c.Tock? || c.ResetTimes? then Apply(t, c)
    else
      var r := Apply(t, c);
      // Writing goes through the whole undo history, so it is only done when
      // the time that comes next belongs elsewhere.
      if r.pending == t.pending && (Receiving(Items(r)) != Receiving(Items(t)) || SessionRow(Items(r)).None?)
      then Apply(Flush(t), c) else r
  }

  // ----- Colours, beeps and texts -----

  // Follows straight lines between points (x, y).
  function Between(p: seq<(int, int)>, x: int): int
    requires |p| > 0
    requires forall i :: 0 < i < |p| ==> p[i - 1].0 < p[i].0
  {
    if x <= p[0].0 || |p| == 1 then p[0].1
    else if x <= p[1].0 then p[0].1 + (p[1].1 - p[0].1) * (x - p[0].0) / (p[1].0 - p[0].0)
    else assert forall i :: 0 < i < |p[1..]| ==> p[1..][i - 1] == p[i] && p[1..][i] == p[i + 1]; Between(p[1..], x)
  }

  // The hue for a time on a task: green, yellow when its minutes are used, and
  // red from half as many more.
  function TaskHue(ms: nat, minutes: nat): int
    requires minutes > 0
  {
    Between([(0, 135), (360000, 125), (480000, 100), (600000, 58), (750000, 25), (900000, 0)], ms * MinutesPerTask() / minutes)
  }

  // The hue for a countdown: blue, green, yellow, and red at zero.
  function SessionHue(left: int, planned: nat): int
  {
    if planned == 0 then 0
    else Between([(0, 0), (1000, 55), (2500, 125), (6000, 140), (10000, 215)], left * 10000 / planned)
  }

  // How many times a session has beeped: at zero, and every 5 minutes after.
  function Beeps(planned: nat, spent: nat): nat
  {
    if spent < planned then 0 else 1 + (spent - planned) / 300000
  }

  // 5:07 or 1:05:07.
  function ClockFace(ms: nat): string
  {
    var n := ms / 1000;
    if n < 3600 then NatText(n / 60) + ":" + TwoText(n % 60)
    else NatText(n / 3600) + ":" + TwoText(n / 60 % 60) + ":" + TwoText(n % 60)
  }

  // 42 min or 1h 05min.
  function MinuteFace(ms: nat): string
  {
    var n := ms / 60000;
    if n < 60 then NatText(n) + " min" else NatText(n / 60) + "h " + TwoText(n % 60) + "min"
  }

  function Face(ms: int, whole: bool): string
  {
    // A countdown shows 1:00 until a full second has passed.
    var n := if ms >= 0 then ms else -ms;
    (if ms <= -1000 then "-" else "") + if whole then MinuteFace(n) else ClockFace(n)
  }

  // 1h25min, 35min, 2min30s, 15s or 0s.
  function Units(ms: nat): string
  {
    var n := ms / 1000;
    var h, m, s := n / 3600, n / 60 % 60, n % 60;
    if n == 0 then "0s"
    else (if h == 0 then "" else NatText(h) + "h") + (if m == 0 then "" else NatText(m) + "min")
         + (if s == 0 || h > 0 then "" else NatText(s) + "s")
  }

  // ----- What to draw -----

  // The timed list that is on the page: the zoomed item or one around it.
  function PageList(t: State): (r: Option<nat>)
    requires Good(t)
    ensures r.Some? ==> r.value < |Items(t)|
  {
    match App.PageRoot(t.app) case None => None case Some(i) => ListOf(Items(t), i)
  }

  datatype TaskRow = TaskRow(
    id: nat, active: bool, pinned: bool, step: bool, single: bool, open: bool,
    ms: nat, breaks: nat, estimate: nat, session: string,
    leaf: bool, allotted: nat, under: nat)     // `under` is the time of the items under it

  // References and current names of all sessions.
  function SessionNames(s: seq<Item>, i: nat): seq<(string, string)>
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then []
    else (if Value(s[i], PlannedKey()) != "" then [(Value(s[i], RefKey()), LineName(s[i].text))] else []) + SessionNames(s, i + 1)
  }

  // The current name of a session, or "" if it is gone.
  function NameIn(names: seq<(string, string)>, ref: string): string
  {
    if ref == "" || |names| == 0 then "" else if names[0].0 == ref then names[0].1 else NameIn(names[1..], ref)
  }

  // `s` is the outline as the list sees it. `gets` is the row that receives
  // time. What was counted since the last write is part of its total, and of
  // the items it is nested under.
  function TaskRowAt(t: State, s: seq<Item>, list: nat, active: Option<nat>, gets: Option<nat>, names: seq<(string, string)>, i: nat): TaskRow
    requires Good(t) && i < |Items(t)| == |s| && WF(s)
  {
    var step := IsStep(s, list + 1, i);
    var extra := match gets case None => 0 case Some(k) => if i <= k < End(s, i) then t.pending else 0;
    TaskRow(Items(t)[i].id, active == Some(i), Flag(s[i], PinKey()), step, Flag(s[i], SingleKey()), Open(s[i]),
            Total(s, MsKey(), i) + extra, Total(s, BreaksKey(), i),
            if step then 0 else Estimate(s, i),
            if step then "" else NameIn(names, Mention(s, list + 1, i)),
            !step && Leaf(s, i), Allotted(s[i]), Sum(s, MsKey(), i + 1, End(s, i)))
  }

  function ReceivingRow(s: seq<Item>): (r: Option<nat>)
    ensures r.Some? ==> r.value < |s|
  {
    match ReceivingAt(s) case None => None case Some((i, _)) => Some(i)
  }

  // The rows of the timed list on the page.
  function TaskRows(t: State): seq<TaskRow>
    requires Good(t)
  {
    match PageList(t)
    case None => []
    case Some(l) =>
      var on := App.OnScreenAt(t.app, []);
      var s := Mirror.Stand(Items(t), l);
      var active := ActiveIn(s, l);
      var gets := ReceivingRow(Items(t));
      var names := SessionNames(Items(t), 0);
      seq(|on|, k requires 0 <= k < |on| => TaskRowAt(t, s, l, active, gets, names, on[k]))
  }

  // The active row and those it is nested under, which change every second.
  function LiveRows(t: State): seq<TaskRow>
    requires Good(t)
  {
    var s := Items(t);
    match (PageList(t), ReceivingRow(s))
    case (Some(l), Some(k)) =>
      var v := Mirror.Stand(s, l);
      var up := Ancestors(s, k) + [k];
      seq(|up|, i requires 0 <= i < |up| => TaskRowAt(t, v, l, Some(k), Some(k), [], up[i]))
    case _ => []
  }

  datatype Panel = Panel(
    project: Option<Item>,       // the project of the page
    list: Option<Item>,          // the timed list of the page
    tracking: Option<Span>,      // the running entry
    here: bool,                  // whether it is for the project of the page
    session: Option<SessionInfo>,
    sessionList: Option<Item>,
    task: Option<Item>,          // the task that receives time, or would
    taskMs: nat,
    canStart: bool,
    length: nat,
    allotted: nat,               // the minutes for that task
    leaves: nat,                 // open leaf tasks on the page's list
    minutes: nat,                // and the time for them
    allDone: bool)

  datatype SessionInfo = SessionInfo(
    id: nat, name: string, start: nat, end: Option<nat>, spent: nat, planned: nat, breaks: nat, tasks: nat)

  function InfoOf(t: State, i: nat): SessionInfo
    requires i < |Items(t)|
  {
    var s := Items(t);
    var x := s[i];
    SessionInfo(x.id, x.text, Amount(x, StartKey()), if Flag(x, OpenKey()) then None else Some(Amount(x, EndKey())),
                Amount(x, SpentKey()) + (if Flag(x, OpenKey()) then t.pending else 0),
                Amount(x, PlannedKey()), |Words(Value(x, LogKey()))|, TasksOf(s, x))
  }

  function PanelOf(t: State, wall: nat): Panel
    requires Good(t)
  {
    var s := Items(t);
    var page := App.PageRoot(t.app);
    var project := match page
      case None => None
      case Some(i) => var p := ProjectOf(s, i); if Special(s, p) then None else Some(p);
    var list := PageList(t);
    var entry := EntryRow(s);
    var session := SessionRow(s);
    var from := if session.Some? then SessionList(s) else list;
    var v := match list case None => s case Some(l) => Mirror.Stand(s, l);
    var task := match from
      case None => None
      case Some(l) => var w := Mirror.Stand(s, l); match ActiveIn(w, l) case None => None case Some(k) => Some(w[k]);
    Panel(
      match project case None => None case Some(p) => Some(s[p]),
      match list case None => None case Some(l) => Some(s[l]),
      match entry case None => None case Some(e) => SpanOf(s, s[e], wall),
      match (entry, project)
        case (Some(e), Some(p)) => Value(s[p], RefKey()) != "" && Value(s[e], ProjectKey()) == Value(s[p], RefKey())
        case _ => false,
      match session case None => None case Some(i) => Some(InfoOf(t, i)),
      match SessionList(s) case None => None case Some(l) => Some(s[l]),
      task,
      match task case None => 0 case Some(x) => Amount(x, MsKey()) + (if Receiving(s) == Some(x.id) then t.pending else 0),
      match list case None => false case Some(l) => CanStart(s, l),
      match list case None => DefaultLength() case Some(l) => LengthOf(s[l]),
      match task case None => MinutesPerTask() case Some(x) => Allotted(x),
      match list case None => 0 case Some(l) => OpenLeaves(v, l + 1, End(s, l)),
      match list case None => 0 case Some(l) => OpenMinutes(v, l + 1, End(s, l)),
      match list case None => false case Some(l) => ActiveIn(v, l).None? && AnyNamed(v, l + 1, End(s, l)))
  }

  function InfosFrom(t: State, i: nat, e: nat): seq<SessionInfo>
    requires i <= e <= |Items(t)|
    decreases e - i
  {
    if i == e then []
    else (if Value(Items(t)[i], PlannedKey()) != "" then [InfoOf(t, i)] else []) + InfosFrom(t, i + 1, e)
  }

  // All sessions, oldest first.
  function Sessions(t: State): seq<SessionInfo>
  {
    match RowWith(Items(t), MarkKey(), SessionsMark(), 0)
    case None => []
    case Some(i) => InfosFrom(t, i + 1, End(Items(t), i))
  }

  function ReportFor(t: State, p: Period, wall: nat): seq<Share>
  {
    var (a, b) := Bounds(p, wall);
    Report(Spans(Items(t), wall), a, b)
  }

  // The item of a special bullet, to go to.
  function MarkedItem(t: State, mark: string): Option<nat>
  {
    match RowWith(Items(t), MarkKey(), mark, 0) case None => None case Some(i) => Some(Items(t)[i].id)
  }

  // ----- Starting -----

  function Start(a: App.State, now: nat): (r: State)
    requires App.Good(a)
    ensures Good(r)
  {
    State(a.(doc := Mirror.Sync(a.doc)), now, 0)
  }

  // Goes on with a version of the outline that was changed elsewhere. Time that
  // was counted here and not written yet is kept.
  function Carry(t: State, a: App.State, now: nat): (r: State)
    requires App.Good(a)
    ensures Good(r)
  {
    State(a, if SessionRow(a.doc.items).Some? then t.last else now, if SessionRow(a.doc.items).Some? then t.pending else 0)
  }

  // Continues after the page was closed. `last` is when it was last open, and
  // `pending` is the time that was counted but not written. After a short gap
  // the session goes on and the gap counts. Otherwise the session ends as of
  // the time the page was last open. Tracking the project goes on either way.
  function Resume(a: App.State, last: nat, pending: nat, now: nat, wall: nat): (r: State)
    requires App.Good(a)
    ensures Good(r)
  {
    var t := State(a, last, pending);
    if SessionRow(Items(t)).None? then State(a, now, 0)
    else if last <= now < last + 60000 then Count(t, now)
    else
      var ago := if now > last then (now - last) / 1000 else 0;
      EndSession(t, if wall > ago then wall - ago else 0, last).(last := now)
  }
}
