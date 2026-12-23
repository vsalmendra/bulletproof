include "App.dfy"
include "Entries.dfy"
include "Calendar.dfy"

// Time tracking and timed sessions on top of the outliner.
//
// Everything is kept in the outline: the project's time in entries, a session
// in one item, and the time of a task in the task's metadata. There is no
// other state. What is going on is stored as the moment when it began, and the
// time since then follows from the clock, so nothing is written while time
// just passes.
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

  function SinceKey(): string { "own-since" }      // on the open session: from when on time is not in the totals yet
  function SeenKey(): string { "own-seen" }        // on the running entry: when the page was last open

  // ----- State -----

  // Moments are in milliseconds, and `wall` times in seconds.
  type State = App.State

  ghost predicate Good(t: State) { App.Good(t) }

  function Items(t: State): seq<Item> { t.doc.items }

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
    ensures r.doc == ChangeAll(t.doc, c)
    ensures |r.past| == |t.past|
    ensures forall k :: 0 <= k < |t.past| ==> r.past[k].doc == ChangeAll(t.past[k].doc, c)
  {
    if |c| == 0 then t
    else
      var a := t;
      assert forall k :: 0 <= k < |a.past| ==> Valid(a.past[k].doc);
      assert forall k :: 0 <= k < |a.future| ==> Valid(a.future[k].doc);
      a.(
        doc := ChangeAll(a.doc, c),
        past := seq(|a.past|, k requires 0 <= k < |a.past| => a.past[k].(doc := ChangeAll(a.past[k].doc, c))),
        future := seq(|a.future|, k requires 0 <= k < |a.future| => a.future[k].(doc := ChangeAll(a.future[k].doc, c))))
  }

  // Undoing an edit after time was counted gives the outline from before the
  // edit, with the counted time in it.
  lemma UndoKeepsTime(t: State, c: seq<Change>)
    requires Good(t) && |t.past| > 0
    ensures App.UndoLast(Record(t, c)).doc == ChangeAll(App.UndoLast(t).doc, c)
  {}

  // An identifier that no outline in the history has used.
  function NewId(t: State): (r: nat)
    ensures r >= t.doc.next
  {
    HighestNext(t.future, 0, HighestNext(t.past, 0, t.doc.next))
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

  // While the page is open, the outline says so once in a while. If it did not
  // for longer than this, the page was closed or the computer was asleep.
  function MaxGap(): nat { 300000 }

  // How often the outline says that the page is open.
  function SeenEvery(): nat { 60000 }

  // When the page was last open while time was tracked.
  function LastSeen(s: seq<Item>): Option<nat>
  {
    match EntryRow(s)
    case None => None
    case Some(i) => SeenOn(s[i])
  }

  function SeenOn(x: Item): Option<nat>
  {
    if Value(x, SeenKey()) == "" then None else Some(Amount(x, SeenKey()))
  }

  // The time of an open session that is not in the totals yet. It is the time
  // up to now, or up to when the page was last open if that is long ago (or if
  // the clock was set back).
  function Elapsed1(x: Item, seen: Option<nat>, now: nat): nat
  {
    if Value(x, SinceKey()) == "" then 0
    else
      var since := Amount(x, SinceKey());
      var until := match seen case None => now case Some(m) => if m <= now <= m + MaxGap() then now else m;
      if until > since then until - since else 0
  }

  function Elapsed(s: seq<Item>, now: nat): nat
  {
    match SessionRow(s) case None => 0 case Some(i) => Elapsed1(s[i], LastSeen(s), now)
  }

  // Puts the time until now in the totals of the session, and starts a new
  // stretch.
  function FlushItem(x: Item, seen: Option<nat>, now: nat): seq<Change>
  {
    [AddTo(x.id, SpentKey(), Elapsed1(x, seen, now)), PutKey(x.id, SinceKey(), NatText(now))]
  }

  // When the page was last open, after writing. It is never later than now.
  function SeenThen(seen: Option<nat>, now: nat): Option<nat>
  {
    match seen case Some(m) => if now < m then Some(now) else seen case None => None
  }

  // The time goes to the session and to the task that receives it.
  function Unwritten(s: seq<Item>, now: nat): seq<Change>
  {
    match SessionRow(s)
    case None => []
    case Some(i) =>
      var seen := LastSeen(s);
      var task := match Receiving(s) case None => [] case Some(id) => [AddTo(id, MsKey(), Elapsed1(s[i], seen, now))];
      var back := match EntryRow(s)
        case Some(e) => if SeenThen(seen, now) != seen then [PutKey(s[e].id, SeenKey(), NatText(now))] else []
        case None => [];
      if Value(s[i], SinceKey()) == "" then [] else FlushItem(s[i], seen, now) + task + back
  }

  function Flush(t: State, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    Record(t, Unwritten(Items(t), now))
  }

  function ItemAll(x: Item, c: seq<Change>): (r: Item)
    requires CleanItem(x)
    ensures CleanItem(r) && r.id == x.id && r.depth == x.depth
    decreases |c|
  {
    if |c| == 0 then x else ItemAll(Item1(x, c[0]), c[1..])
  }

  // Writing the time neither loses any nor counts any twice: the total that is
  // shown stays the same, and nothing is left to be written.
  lemma FlushKeepsTotal(x: Item, seen: Option<nat>, now: nat)
    requires CleanItem(x) && Value(x, SinceKey()) != ""
    ensures var y := ItemAll(x, FlushItem(x, seen, now));
            Elapsed1(y, SeenThen(seen, now), now) == 0
            && Amount(y, SpentKey()) == Amount(x, SpentKey()) + Elapsed1(x, seen, now)
  {
    var c := FlushItem(x, seen, now);
    var x1 := Item1(x, c[0]);
    AddToAdds(x, SpentKey(), Elapsed1(x, seen, now), x.id);
    AmountPut(x1, SinceKey(), now);
    ItemTwo(x, c[0], c[1]);
  }

  lemma ItemTwo(x: Item, a: Change, b: Change)
    requires CleanItem(x)
    ensures ItemAll(x, [a, b]) == Item1(Item1(x, a), b)
  {
    assert [a, b][1..] == [b];
    assert [b][1..] == [];
    var y := Item1(x, a);
    assert ItemAll(y, [b]) == ItemAll(Item1(y, b), []);
  }

  lemma AmountPut(x: Item, k: string, n: nat)
    requires CleanItem(x) && Key(k)
    ensures Amount(Item1(x, PutKey(x.id, k, NatText(n))), k) == n
    ensures forall j :: j != k ==> Value(Item1(x, PutKey(x.id, k, NatText(n))), j) == Value(x, j)
  {
    NatRoundTrip(n);
    assert CleanNote(NatText(n));
  }

  // ----- Being there -----

  // Notes on the running entry that the page is open now.
  function See(t: State, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    // After the clock was set back, a new stretch starts.
    var t := match LastSeen(s)
      case Some(seen) => if now < seen then Flush(t, now) else t
      case None => t;
    Record(t, (match EntryRow(s) case None => [] case Some(i) => [PutKey(s[i].id, SeenKey(), NatText(now))])
      + (match SessionRow(s) case None => [] case Some(i) =>
           (if Value(s[i], SinceKey()) == "" then [PutKey(s[i].id, SinceKey(), NatText(now))] else [])))
  }

  // Whether there is something to write as time passes.
  predicate Due(s: seq<Item>, now: nat)
  {
    (match EntryRow(s)
     case None => false
     case Some(i) => match SeenOn(s[i]) case None => true case Some(seen) => now < seen || now >= seen + SeenEvery())
    || (match SessionRow(s) case None => false case Some(i) => Value(s[i], SinceKey()) == "")
  }

  // Runs every second. A session ends as of the time when the page was last
  // open if that is longer ago than `gap`: the page was closed, or the computer
  // was asleep. Tracking the project goes on either way.
  function Beat(t: State, gap: nat, wall: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    if !Due(s, now) then t
    else
      var t := match LastSeen(s)
        case None => t
        case Some(seen) =>
          if now <= seen + gap then t
          else
            var ago := (now - seen) / 1000;
            EndSession(t, if wall > ago then wall - ago else 0, seen);
      See(t, now)
  }

  // Takes over what older versions of the page kept apart: `last` is when time
  // was last counted, and `pending` is the time that was not in the totals.
  function TakeOver(t: State, last: nat, pending: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    Record(t, (match EntryRow(s) case None => [] case Some(i) =>
                 if SeenOn(s[i]).Some? then [] else [PutKey(s[i].id, SeenKey(), NatText(last))])
      + (match SessionRow(s) case None => [] case Some(i) =>
           if Value(s[i], SinceKey()) != "" then []
           else [PutKey(s[i].id, SinceKey(), NatText(if pending < last then last - pending else 0))]))
  }

  // The time that was not in the totals is counted, all of it and only once.
  lemma TakeOverKeeps(x: Item, last: nat, pending: nat)
    requires CleanItem(x) && pending <= last
    ensures Elapsed1(Item1(x, PutKey(x.id, SinceKey(), NatText(last - pending))), Some(last), last) == pending
  {
    AmountPut(x, SinceKey(), last - pending);
    NatTextSome(last - pending);
  }

  lemma NatTextSome(n: nat)
    ensures NatText(n) != ""
  { NatRoundTrip(n); }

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
                 [Pair(RunningKey(), "yes"), Pair(StartKey(), NatText(wall)), Pair(ProjectKey(), r), Pair(NameKey(), name),
                  Pair(SeenKey(), NatText(now))]))])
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
      case None => Record(t, [DropKey(x.id, RunningKey()), DropKey(x.id, SeenKey())])
      case Some(span) =>
        // The name as it was written, so that a later change by hand is noticed.
        var name := match ReadLine(x.text) case Some(l) => l.name case None => span.name;
        Record(t, [PutText(x.id, EntryText(span.start, Some(span.end), name)),
                   PutKey(x.id, StartKey(), NatText(span.start)), PutKey(x.id, EndKey(), NatText(span.end)),
                   DropKey(x.id, RunningKey()), DropKey(x.id, SeenKey())])
  }

  // ----- Changing when tracking began -----

  // What it means to let the running entry begin at another time.
  datatype StartPlan = StartPlan(
    start: nat,              // when it would begin
    future: bool,            // that is later than now, and not possible
    session: Option<nat>,    // that is later than when the open session began, which is not possible either
    clash: Option<Span>)     // the entry that ends last, if it ends after that: the time in both would count twice

  // The entry that ends last among those that began before now, without the
  // one that is running.
  function LatestFrom(s: seq<Item>, i: nat, e: nat, skip: nat, wall: nat): (r: Option<Span>)
    requires i <= e <= |s|
    ensures r.Some? ==> r.value.start < wall
    ensures forall k :: i <= k < e && k != skip && Value(s[k], MirrorKey()) == "" && SpanOf(s, s[k], wall).Some? && SpanOf(s, s[k], wall).value.start < wall
              ==> r.Some? && SpanOf(s, s[k], wall).value.end <= r.value.end
    decreases e - i
  {
    if i == e then None
    else
      var rest := LatestFrom(s, i + 1, e, skip, wall);
      if i == skip || Value(s[i], MirrorKey()) != "" then rest
      else match SpanOf(s, s[i], wall)
        case None => rest
        case Some(x) => if x.start < wall && (rest.None? || rest.value.end < x.end) then Some(x) else rest
  }

  // `from` is a whole minute. If another entry ends in that minute, this one
  // begins when that one ends.
  function PlanStart(s: seq<Item>, from: nat, wall: nat): StartPlan
  {
    var latest := match (EntryRow(s), RowWith(s, MarkKey(), EntriesMark(), 0))
      case (Some(e), Some(i)) => LatestFrom(s, i + 1, End(s, i), e, wall)
      case _ => None;
    var start := if latest.Some? && latest.value.end / 60 == from / 60 then latest.value.end else from;
    var session := match SessionRow(s) case None => None case Some(i) => Some(Amount(s[i], StartKey()));
    StartPlan(start, start > wall, if session.Some? && start / 60 > session.value / 60 then session else None,
              if latest.Some? && latest.value.end > start then latest else None)
  }

  // The time that is possible: not after now, and not after the session began.
  function StartIn(s: seq<Item>, from: nat, wall: nat): (r: nat)
    ensures r <= wall
    ensures SessionRow(s).Some? ==> r <= Amount(s[SessionRow(s).value], StartKey())
  {
    var start := PlanStart(s, from, wall).start;
    var a := if start > wall then wall else start;
    match SessionRow(s)
    case None => a
    case Some(i) => if a > Amount(s[i], StartKey()) then Amount(s[i], StartKey()) else a
  }

  function StartChanges(x: Item, start: nat, name: string): seq<Change>
  {
    [PutText(x.id, EntryText(start, None, name)), PutKey(x.id, StartKey(), NatText(start))]
  }

  function SetStart(t: State, from: nat, wall: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    match EntryRow(s)
    case None => t
    case Some(i) =>
      match ReadLine(s[i].text)
      case None => t
      case Some(l) => if l.end.Some? then t else Record(t, StartChanges(s[i], StartIn(s, from, wall), l.name))
  }

  // The entry then lasts from the new start until now.
  lemma SetStartSets(s: seq<Item>, x: Item, start: nat, name: string, wall: nat)
    requires CleanItem(x) && Flag(x, RunningKey()) && start <= wall && start < EndOfTime()
    requires CleanText(EntryText(start, None, name))
    ensures var y := ItemAll(x, StartChanges(x, start, name));
            SpanOf(s, y, wall).Some? && SpanOf(s, y, wall).value.start == start && SpanOf(s, y, wall).value.end == wall
  {
    var c := StartChanges(x, start, name);
    var x1 := Item1(x, c[0]);
    assert x1.meta == x.meta;
    AmountPut(x1, StartKey(), start);
    ItemTwo(x, c[0], c[1]);
    var y := Item1(x1, c[1]);
    assert CleanNote(NatText(start)) by { NatRoundTrip(start); }
    assert Value(y, StartKey()) == NatText(start);
    assert Value(y, RunningKey()) == Value(x, RunningKey());
    RunningRoundTrip(s, y, start, name, wall);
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
              Pair(StartKey(), NatText(wall)), Pair(PlannedKey(), NatText(LengthOf(s[i]) * 60000)),
              Pair(SinceKey(), NatText(now))])),
        Adopt(id, session)]
        + if EntryRow(s).Some? then [PutKey(s[EntryRow(s).value].id, SeenKey(), NatText(now))] else [])
  }

  function EndSession(t: State, wall: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var t := Flush(t, now);
    var s := Items(t);
    match SessionRow(s)
    case None => t
    case Some(i) =>
      var x := s[i];
      var start := Amount(x, StartKey());
      var end := if wall < start then start else wall;
      var tasks := TasksOf(s, x);
      Record(t, [PutKey(x.id, EndKey(), NatText(end)), PutKey(x.id, TasksKey(), NatText(tasks)), DropKey(x.id, OpenKey()),
                 DropKey(x.id, SinceKey()),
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
    var a := t;
    var plain := App.Step(a, App.ToggleDone(x, y));
    match App.RunOf(a, x, y)
    case None => plain
    case Some((b, e)) =>
      var s := a.doc.items;
      if ListOf(s, b).None? || Flag(s[b], TimedKey()) then plain
      else
        var session := match SessionRow(s)
          case Some(i) => if SessionList(s) == ListOf(s, b) then Value(s[i], RefKey()) else ""
          case None => "";
        App.Settle(App.Commit(a, TickRun(a.doc, b, e, !AllDone(s, b, e), session), a.cursor, App.NoGroup))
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
    | GiveRefs(x: nat, y: nat)                 // so that mirrors can refer to the items
    | Track(id: nat, wall: nat)
    | Pause(wall: nat)
    | StartAt(from: nat, wall: nat)            // when the running entry began, in whole minutes
    | Begin(id: nat, wall: nat)
    | Finish(wall: nat)
    | Break
    | Unbreak
    | Tock(gap: nat, wall: nat)                // time passes
    | Here                                     // the page is open now, and may be closed next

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
  { AmountPut(x, k, n); }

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
      App.Commit(t, SetItem(t.doc, i, x.(meta := meta)), t.cursor, App.NoGroup)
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
    case Begin(id, wall) => Begin(Mirror.OwnId(s, id), wall)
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
      var d := r.doc;
      var a := r.(doc := Mirror.Mend(t.doc, d));
      if c.Edit? && (c.c.SetText? || c.c.SetNote?) then a
      else
        // Items that were put under a mirror are under its original now.
        var over := match a.cursor
          case Caret(id, _, _) => Mirror.MirrorOver(d.items, id)
          case Range(_, id) => Mirror.MirrorOver(d.items, id)
          case Nowhere => None;
        App.Settle(if over.Some? then a.(at := a.at + [over.value]) else a)
    else App.Settle(r.(doc := Mirror.Sync(r.doc)))
  }

  // Commands that only look around.
  predicate Looks(c: Command)
  {
    c.Edit? && (c.c.SetCursor? || c.c.Extend? || c.c.Search? || c.c.ZoomTo? || c.c.ZoomOut? || c.c.ToggleHideDone?)
  }

  function Apply(t: State, c: Command, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    match c
    case Edit(ToggleDone(x, y)) => Toggle(t, x, y)
    case Edit(k) => App.Step(t, k)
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
      var t := Flush(t, now);
      var i := IndexOf(s, id);
      Record(t, [ResetList(id)]
        + if i < |s| && SessionList(s) == Some(i) && SessionRow(s).Some?
          then [PutKey(s[SessionRow(s).value].id, SpentKey(), "0"), DropKey(s[SessionRow(s).value].id, LogKey())] else [])
    case SetTime(id, ms) =>
      // What was counted until now is replaced too.
      var t := Flush(t, now);
      var i := IndexOf(Items(t), id);
      if i == |Items(t)| then t else Record(t, [PutKey(id, MsKey(), NatText(OwnTime(Items(t), i, ms)))])
    case SetAllotted(id, n) =>
      Record(t, [if n == 0 then DropKey(id, AllottedKey()) else PutKey(id, AllottedKey(), NatText(if n > 6000 then 6000 else n))])
    case DropItem(id) =>
      var i := IndexOf(s, id);
      if i == |s| || End(s, i) - i == |s| then t
      else App.Settle(App.Commit(t, Edits.Delete(t.doc, i, End(s, i)), t.cursor, App.NoGroup))
    case GiveRefs(x, y) =>
      (match App.RunOf(t, x, y)
       case None =>
         // The item need not be on the page.
         var i := IndexOf(s, x);
         if i == |s| then t else Record(t, Refs(s, s[i].depth, i, i + 1, now))
       case Some((b, e)) => Record(t, Refs(s, s[b].depth, b, e, now)))
    case OpenDay(day) => Calendar.OpenDay(t, day)
    case Track(id, wall) => StartTracking(t, id, wall, now)
    case Pause(wall) => StopTracking(t, wall, now)
    case StartAt(from, wall) => SetStart(t, from, wall)
    case Begin(id, wall) => StartSession(t, id, wall, now)
    case Finish(wall) => EndSession(t, wall, now)
    case Break => Interrupt(t, now)
    case Unbreak => Uninterrupt(t)
    case Tock(gap, wall) => Beat(t, gap, wall, now)
    case Here => See(t, now)
  }

  // Runs one command. The outline stays valid, and the time before the command
  // goes to the task that was receiving it then.
  function Step(t: State, c: Command, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
    ensures c.Tock? || Looks(c) || Mirror.Synced(Items(r))
  {
    var c := Resolved(Items(t), c);
    var r := Tidy(t, c, Apply(t, c, now));
    // Writing goes through the whole undo history, so it is only done when the
    // time that comes next belongs elsewhere. That is known once mirrors agree.
    if !c.Tock? && !c.Here? && !Looks(c) && MovesOn(Items(t), Items(r), now)
    then var t := Flush(t, now); Tidy(t, c, Apply(t, c, now))
    else r
  }

  // Whether there is time to write before the outline becomes `q`.
  predicate MovesOn(s: seq<Item>, q: seq<Item>, now: nat)
  {
    Elapsed(s, now) > 0 && (Receiving(q) != Receiving(s) || SessionRow(q).None?)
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
    match App.PageRoot(t) case None => None case Some(i) => ListOf(Items(t), i)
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
  // time. The time that is not in the totals yet, `elapsed`, is part of what is
  // shown for it, and for the items it is nested under.
  function TaskRowAt(t: State, s: seq<Item>, list: nat, active: Option<nat>, gets: Option<nat>, names: seq<(string, string)>, elapsed: nat, i: nat): TaskRow
    requires Good(t) && i < |Items(t)| == |s| && WF(s)
  {
    var step := IsStep(s, list + 1, i);
    var extra := match gets case None => 0 case Some(k) => if i <= k < End(s, i) then elapsed else 0;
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
  function TaskRows(t: State, now: nat): seq<TaskRow>
    requires Good(t)
  {
    match PageList(t)
    case None => []
    case Some(l) =>
      var on := App.OnScreenAt(t, []);
      var s := Mirror.Stand(Items(t), l);
      var active := ActiveIn(s, l);
      var gets := ReceivingRow(Items(t));
      var names := SessionNames(Items(t), 0);
      var elapsed := Elapsed(Items(t), now);
      seq(|on|, k requires 0 <= k < |on| => TaskRowAt(t, s, l, active, gets, names, elapsed, on[k]))
  }

  // The active row and those it is nested under, which change every second.
  function LiveRows(t: State, now: nat): seq<TaskRow>
    requires Good(t)
  {
    var s := Items(t);
    match (PageList(t), ReceivingRow(s))
    case (Some(l), Some(k)) =>
      var v := Mirror.Stand(s, l);
      var up := Ancestors(s, k) + [k];
      var elapsed := Elapsed(s, now);
      seq(|up|, i requires 0 <= i < |up| => TaskRowAt(t, v, l, Some(k), Some(k), [], elapsed, up[i]))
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

  function InfoOf(t: State, now: nat, i: nat): SessionInfo
    requires i < |Items(t)|
  {
    var s := Items(t);
    var x := s[i];
    SessionInfo(x.id, x.text, Amount(x, StartKey()), if Flag(x, OpenKey()) then None else Some(Amount(x, EndKey())),
                Amount(x, SpentKey()) + (if Flag(x, OpenKey()) then Elapsed1(x, LastSeen(s), now) else 0),
                Amount(x, PlannedKey()), |Words(Value(x, LogKey()))|, TasksOf(s, x))
  }

  function PanelOf(t: State, wall: nat, now: nat): Panel
    requires Good(t)
  {
    var s := Items(t);
    var page := App.PageRoot(t);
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
      match session case None => None case Some(i) => Some(InfoOf(t, now, i)),
      match SessionList(s) case None => None case Some(l) => Some(s[l]),
      task,
      match task case None => 0 case Some(x) => Amount(x, MsKey()) + (if Receiving(s) == Some(x.id) then Elapsed(s, now) else 0),
      match list case None => false case Some(l) => CanStart(s, l),
      match list case None => DefaultLength() case Some(l) => LengthOf(s[l]),
      match task case None => MinutesPerTask() case Some(x) => Allotted(x),
      match list case None => 0 case Some(l) => OpenLeaves(v, l + 1, End(s, l)),
      match list case None => 0 case Some(l) => OpenMinutes(v, l + 1, End(s, l)),
      match list case None => false case Some(l) => ActiveIn(v, l).None? && AnyNamed(v, l + 1, End(s, l)))
  }

  function InfosFrom(t: State, now: nat, i: nat, e: nat): seq<SessionInfo>
    requires i <= e <= |Items(t)|
    decreases e - i
  {
    if i == e then []
    else (if Value(Items(t)[i], PlannedKey()) != "" then [InfoOf(t, now, i)] else []) + InfosFrom(t, now, i + 1, e)
  }

  // All sessions, oldest first.
  function Sessions(t: State, now: nat): seq<SessionInfo>
  {
    match RowWith(Items(t), MarkKey(), SessionsMark(), 0)
    case None => []
    case Some(i) => InfosFrom(t, now, i + 1, End(Items(t), i))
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

  function Start(a: App.State): (r: State)
    requires App.Good(a)
    ensures Good(r)
  {
    a.(doc := Mirror.Sync(a.doc))
  }
}
