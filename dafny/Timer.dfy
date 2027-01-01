include "App.dfy"
include "Entries.dfy"
include "Calendar.dfy"

// Three timers on top of the outliner: time tracking on a project, a session,
// which is a countdown, and the time on one task. Each runs without the others.
// Stopping one also stops those below it, in this order.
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
  import Find = Search

  // ----- More metadata keys -----

  function OpenKey(): string { "own-open" }        // "yes" on the session that is going on
  function PlannedKey(): string { "own-planned" }  // a session's planned length in milliseconds
  function SpentKey(): string { "own-spent" }      // a session's length so far in milliseconds
  function TasksKey(): string { "own-tasks" }      // how many tasks were completed in a finished session
  function LogKey(): string { "own-log" }          // the references of the interrupted tasks, one after the other
  function LengthKey(): string { "length" }        // on the item of all sessions: the length for new ones, in minutes
  function PinKey(): string { "own-pin" }          // "yes" on the task that was chosen by hand
  function TimingKey(): string { "own-timing" }    // "yes" on the timed list whose tasks receive time

  // From when on time is not in the totals yet: on the open session, and on the
  // list that is being timed.
  function SinceKey(): string { "own-since" }
  function TimingSinceKey(): string { "own-timing-since" }

  // When the page was last open: on the running entry and the open session, and
  // on the list that is being timed.
  function SeenKey(): string { "own-seen" }
  function TimingSeenKey(): string { "own-timing-seen" }

  function LimitKey(): string { "own-limit" }      // when a task goes overtime, in milliseconds, if it is later than usual
  function OverrunKey(): string { "own-overrun" }  // "yes" on a task whose time was stopped because nobody answered

  // Before version 0.5.0, a session belonged to a timed list, and its time went
  // to the tasks. This key had the list's reference.
  function ListKey(): string { "own-list" }

  // ----- State -----

  // Moments are in milliseconds, and `wall` times in seconds.
  type State = App.State

  ghost predicate Good(t: State) { App.Good(t) }

  function Items(t: State): seq<Item> { t.doc.items }

  function EntryRow(s: seq<Item>): Option<nat> { RowWith(s, RunningKey(), "yes", 0) }
  function SessionRow(s: seq<Item>): Option<nat> { RowWith(s, OpenKey(), "yes", 0) }

  // The timed list whose tasks receive time.
  function TimingRow(s: seq<Item>): Option<nat> { RowWith(s, TimingKey(), "yes", 0) }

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
    match TimingRow(s)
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
    | PutOn(mark: string, key: string, value: string)   // on a special bullet
    | Halt(key: string)                        // no item has "yes" for this key any more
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
    case PutOn(mark, _, _) =>
      (match RowWith(d.items, MarkKey(), mark, 0)
       case None => d
       case Some(i) => MapRows(d, i, i + 1, c))
    case Halt(k) => HaltFrom(d, k, 0)
    case ResetList(list) =>
      var i := IndexOf(d.items, list);
      if i == |d.items| then d else MapRows(d, i, End(d.items, i), c)
    case _ =>
      var i := IndexOf(d.items, c.id);
      if i == |d.items| then d else MapRows(d, i, i + 1, c)
  }

  function HaltFrom(d: Doc, k: string, from: nat): (r: Doc)
    requires Valid(d) && from <= |d.items|
    ensures Valid(r) && r.next == d.next && |r.items| == |d.items|
    ensures forall i :: 0 <= i < from ==> r.items[i] == d.items[i]
    ensures forall i :: from <= i < |d.items| ==> Value(r.items[i], k) != "yes"
    ensures forall i, j :: 0 <= i < |d.items| && j != k ==> Value(r.items[i], j) == Value(d.items[i], j)
    decreases |d.items| - from
  {
    match RowWith(d.items, k, "yes", from)
    case None => d
    case Some(i) =>
      var d1 := MapRows(d, i, i + 1, DropKey(d.items[i].id, k));
      assert d1.items[i] == Item1(d.items[i], DropKey(d.items[i].id, k));
      RowWithFirst(d.items, k, "yes", from);
      HaltFrom(d1, k, i + 1)
  }

  lemma RowWithFirst(s: seq<Item>, k: string, v: string, from: nat)
    requires from <= |s| && RowWith(s, k, v, from).Some?
    ensures forall i :: from <= i < RowWith(s, k, v, from).value ==> Value(s[i], k) != v
    decreases |s| - from
  {
    if Value(s[from], k) != v { RowWithFirst(s, k, v, from + 1); }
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
    case PutOn(_, k, v) => if Key(k) then x.(meta := Put(x.meta, k, ToNote(v))) else x
    case ResetList(_) => x.(meta := Drop(Drop(Drop(Drop(x.meta, MsKey()), BreaksKey()), LimitKey()), OverrunKey()))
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
  } by method {
    var k: nat := 0;
    r := d;
    while k < |c|
      invariant Valid(r) && k <= |c| && ChangeAll(r, c[k..]) == ChangeAll(d, c)
    {
      if k + 1 < |c| && OnItem(c[k]) && OnItem(c[k + 1]) { r, k := Several(r, c, k); }
      else {
        assert c[k..][1..] == c[k + 1..];
        r := Change1(r, c[k]);
        k := k + 1;
      }
    }
  }

  // Changes of one item each.
  predicate OnItem(c: Change) { c.PutKey? || c.DropKey? || c.AddTo? || c.PutText? || c.PutNote? }

  // Makes the changes from k on, up to the first one of another kind, without a
  // new outline for each. Most often they are in the order of the items, so the
  // next item is looked for where the last one was.
  method Several(d: Doc, c: seq<Change>, k: nat) returns (r: Doc, m: nat)
    requires Valid(d) && k < |c| && OnItem(c[k])
    ensures Valid(r) && k < m <= |c| && ChangeAll(r, c[m..]) == ChangeAll(d, c[k..])
  {
    ghost var now := d;
    var a := new Item[|d.items|](i requires 0 <= i < |d.items| => d.items[i]);
    assert a[..] == d.items;
    var at: nat := 0;
    m := k;
    while m < |c| && OnItem(c[m])
      invariant k <= m <= |c| && (m == k ==> OnItem(c[k])) && at <= a.Length
      invariant Valid(now) && a[..] == now.items && now.next == d.next && |now.items| == |d.items|
      invariant forall i :: 0 <= i < |d.items| ==> now.items[i].id == d.items[i].id
      invariant ChangeAll(now, c[m..]) == ChangeAll(d, c[k..])
      decreases |c| - m
    {
      assert c[m..][1..] == c[m + 1..];
      var i := IndexFrom(d.items, c[m].id, at);
      if i == |d.items| { i := IndexOf(d.items, c[m].id); }
      assert i == IndexOf(now.items, c[m].id);
      ghost var next := Change1(now, c[m]);
      if i < |d.items| {
        a[i] := Item1(a[i], c[m]);
        at := i + 1;
      }
      assert a[..] == next.items;
      now := next;
      m := m + 1;
    }
    r := d.(items := seq(|d.items|, i requires 0 <= i < |d.items| && a.Length == |d.items| reads a => a[i]));
    assert r == now;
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

  function SeenAt(x: Item, k: string): Option<nat>
  {
    if Value(x, k) == "" then None else Some(Amount(x, k))
  }

  function SeenIn(s: seq<Item>, row: Option<nat>, k: string): Option<nat>
    requires row.Some? ==> row.value < |s|
  {
    match row case None => None case Some(i) => SeenAt(s[i], k)
  }

  function Later(a: Option<nat>, b: Option<nat>): Option<nat>
  {
    if a.None? || (b.Some? && a.value < b.value) then b else a
  }

  // When the page was last open while any of the timers was running.
  function LastSeen(s: seq<Item>): Option<nat>
  {
    Later(Later(SeenIn(s, EntryRow(s), SeenKey()), SeenIn(s, SessionRow(s), SeenKey())), SeenIn(s, TimingRow(s), TimingSeenKey()))
  }

  // The time since a moment that is stored under `key`, which is not in the
  // totals yet. It is the time up to now, or up to when the page was last open
  // if that is long ago (or if the clock was set back).
  function Elapsed1(x: Item, key: string, seen: Option<nat>, now: nat): nat
  {
    if Value(x, key) == "" then 0
    else
      var since := Amount(x, key);
      var until := match seen case None => now case Some(m) => if m <= now <= m + MaxGap() then now else m;
      if until > since then until - since else 0
  }

  function SessionElapsed(x: Item, now: nat): nat { Elapsed1(x, SinceKey(), SeenAt(x, SeenKey()), now) }

  // The time that the current task has besides its total.
  function TaskElapsed(s: seq<Item>, now: nat): nat
  {
    match TimingRow(s)
    case None => 0
    case Some(l) => Elapsed1(s[l], TimingSinceKey(), SeenAt(s[l], TimingSeenKey()), now)
  }

  // Puts the time until now in the totals of the session, and starts a new
  // stretch.
  function FlushItem(x: Item, seen: Option<nat>, now: nat): seq<Change>
  {
    [AddTo(x.id, SpentKey(), Elapsed1(x, SinceKey(), seen, now)), PutKey(x.id, SinceKey(), NatText(now))]
  }

  // When the page was last open, after writing. It is never later than now.
  function SeenThen(seen: Option<nat>, now: nat): Option<nat>
  {
    match seen case Some(m) => if now < m then Some(now) else seen case None => None
  }

  function SeenBack(x: Item, key: string, now: nat): seq<Change>
  {
    var seen := SeenAt(x, key);
    if SeenThen(seen, now) != seen then [PutKey(x.id, key, NatText(now))] else []
  }

  function SessionTime(s: seq<Item>, now: nat): seq<Change>
  {
    match SessionRow(s)
    case None => []
    case Some(i) =>
      if Value(s[i], SinceKey()) == "" then []
      else FlushItem(s[i], SeenAt(s[i], SeenKey()), now) + SeenBack(s[i], SeenKey(), now)
  }

  // Puts the time until now in the total of the task that receives it.
  function TaskTime(s: seq<Item>, now: nat): seq<Change>
  {
    match TimingRow(s)
    case None => []
    case Some(l) =>
      if Value(s[l], TimingSinceKey()) == "" then []
      else (match Receiving(s) case None => [] case Some(id) => [AddTo(id, MsKey(), TaskElapsed(s, now))] + WorkedTime(s, now))
           + [PutKey(s[l].id, TimingSinceKey(), NatText(now))] + SeenBack(s[l], TimingSeenKey(), now)
  }

  // The running entry notes how much of it a task had. If that is not noted, it
  // is from an older version.
  function WorkedTime(s: seq<Item>, now: nat): seq<Change>
  {
    match EntryRow(s)
    case None => []
    case Some(e) => if Value(s[e], WorkedKey()) == "" then [] else [AddTo(s[e].id, WorkedKey(), TaskElapsed(s, now))]
  }

  function Flush(t: State, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    Record(t, SessionTime(Items(t), now) + TaskTime(Items(t), now))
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
            Elapsed1(y, SinceKey(), SeenThen(seen, now), now) == 0
            && Amount(y, SpentKey()) == Amount(x, SpentKey()) + Elapsed1(x, SinceKey(), seen, now)
  {
    var c := FlushItem(x, seen, now);
    var x1 := Item1(x, c[0]);
    AddToAdds(x, SpentKey(), Elapsed1(x, SinceKey(), seen, now), x.id);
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

  // Notes on the timers that are running that the page is open now.
  function See(t: State, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    // After the clock was set back, a new stretch starts.
    var t := match LastSeen(Items(t))
      case Some(seen) => if now < seen then Flush(t, now) else t
      case None => t;
    var s := Items(t);
    Record(t, SeeOn(s, EntryRow(s), SeenKey(), None, now) + SeeOn(s, SessionRow(s), SeenKey(), Some(SinceKey()), now)
              + SeeOn(s, TimingRow(s), TimingSeenKey(), Some(TimingSinceKey()), now))
  }

  function SeeOn(s: seq<Item>, row: Option<nat>, seen: string, since: Option<string>, now: nat): seq<Change>
    requires row.Some? ==> row.value < |s|
  {
    match row
    case None => []
    case Some(i) =>
      [PutKey(s[i].id, seen, NatText(now))]
      + if since.Some? && Value(s[i], since.value) == "" then [PutKey(s[i].id, since.value, NatText(now))] else []
  }

  predicate DueOn(s: seq<Item>, row: Option<nat>, key: string, now: nat)
    requires row.Some? ==> row.value < |s|
  {
    row.Some? && match SeenAt(s[row.value], key) case None => true case Some(seen) => now < seen || now >= seen + SeenEvery()
  }

  // Whether there is something to write as time passes.
  predicate Due(s: seq<Item>, now: nat)
  {
    DueOn(s, EntryRow(s), SeenKey(), now) || DueOn(s, SessionRow(s), SeenKey(), now) || DueOn(s, TimingRow(s), TimingSeenKey(), now)
    || (SessionRow(s).Some? && (Value(s[SessionRow(s).value], SinceKey()) == "" || Value(s[SessionRow(s).value], ListKey()) != ""))
  }

  // Runs every second. A session and the time on a task end as of the time when
  // the page was last open if that is longer ago than `gap`: the page was
  // closed, or the computer was asleep. Tracking the project goes on either way.
  function Beat(t: State, gap: nat, wall: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    if !Due(Items(t), now) then Overtime(t, now)
    else
      var t := Separate(t);
      var s := Items(t);
      var t := match SeenIn(s, SessionRow(s), SeenKey())
        case None => t
        case Some(seen) =>
          if now <= seen + gap then t
          else
            var ago := (now - seen) / 1000;
            EndSession(t, if wall > ago then wall - ago else 0, seen);
      var s := Items(t);
      var t := match SeenIn(s, TimingRow(s), TimingSeenKey())
        case None => t
        case Some(seen) => if now <= seen + gap then t else StopTask(t, seen);
      See(t, now)
  }

  // Makes two timers of a session that was started before version 0.5.0: the
  // session, and the time on the tasks of its list. Both go on from the same
  // moment, which was noted on the running entry.
  function Separate(t: State): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    match SessionRow(s)
    case None => t
    case Some(i) =>
      var x := s[i];
      var ref := Value(x, ListKey());
      if ref == "" then t
      else
        var seen := SeenIn(s, EntryRow(s), SeenKey());
        var list := RowWith(s, RefKey(), ref, 0);
        var tasks := if list.None? || TimingRow(s).Some? || ActiveIn(Mirror.Stand(s, list.value), list.value).None? then []
          else CopyMoment(x, s[list.value].id, seen);
        Record(t, [DropKey(x.id, ListKey())]
          + (match seen case None => [] case Some(n) => [PutKey(x.id, SeenKey(), NatText(n))]) + tasks)
  }

  function CopyMoment(x: Item, list: nat, seen: Option<nat>): seq<Change>
  {
    [PutKey(list, TimingKey(), "yes")]
    + (if Value(x, SinceKey()) == "" then [] else [PutKey(list, TimingSinceKey(), NatText(Amount(x, SinceKey())))])
    + (match seen case None => [] case Some(n) => [PutKey(list, TimingSeenKey(), NatText(n))])
  }

  // The task then has the same time as in the session.
  lemma CopyKeeps(x: Item, list: Item, seen: nat, now: nat)
    requires CleanItem(x) && CleanItem(list) && Value(x, SinceKey()) != ""
    ensures var y := ItemAll(list, CopyMoment(x, list.id, Some(seen)));
            Flag(y, TimingKey())
            && Elapsed1(y, TimingSinceKey(), SeenAt(y, TimingSeenKey()), now) == Elapsed1(x, SinceKey(), Some(seen), now)
  {
    var since := Amount(x, SinceKey());
    var c := CopyMoment(x, list.id, Some(seen));
    assert c == [PutKey(list.id, TimingKey(), "yes"), PutKey(list.id, TimingSinceKey(), NatText(since)), PutKey(list.id, TimingSeenKey(), NatText(seen))];
    var y1 := Item1(list, c[0]);
    var y2 := Item1(y1, c[1]);
    var y := Item1(y2, c[2]);
    assert c[1..] == [c[1], c[2]];
    ItemTwo(y1, c[1], c[2]);
    assert ItemAll(list, c) == y;
    assert |TimingKey()| == 10 && |TimingSinceKey()| == 16 && |TimingSeenKey()| == 15;
    assert ToNote("yes") == "yes";
    AmountPut(y1, TimingSinceKey(), since);
    AmountPut(y2, TimingSeenKey(), seen);
    NatTextSome(since);
    NatTextSome(seen);
    assert Value(y, TimingSinceKey()) == Value(y2, TimingSinceKey());
    assert CleanNote(NatText(since)) && CleanNote(NatText(seen)) by { NatRoundTrip(since); NatRoundTrip(seen); }
  }

  // Takes over what older versions of the page kept apart: `last` is when time
  // was last counted, and `pending` is the time that was not in the totals.
  function TakeOver(t: State, last: nat, pending: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    Record(t, (match EntryRow(s) case None => [] case Some(i) =>
                 if SeenAt(s[i], SeenKey()).Some? then [] else [PutKey(s[i].id, SeenKey(), NatText(last))])
      + (match SessionRow(s) case None => [] case Some(i) =>
           if Value(s[i], SinceKey()) != "" then []
           else [PutKey(s[i].id, SinceKey(), NatText(if pending < last then last - pending else 0))]))
  }

  // The time that was not in the totals is counted, all of it and only once.
  lemma TakeOverKeeps(x: Item, last: nat, pending: nat)
    requires CleanItem(x) && pending <= last
    ensures Elapsed1(Item1(x, PutKey(x.id, SinceKey(), NatText(last - pending))), SinceKey(), Some(last), last) == pending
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
  // being tracked, that entry ends first, and the other timers go on. `wall` is
  // the time in seconds.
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
        // The time until now goes to the entry that ends.
        var t1 := EndEntries(Flush(t, now), wall);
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
                  Pair(SeenKey(), NatText(now)), Pair(WorkedKey(), "0")]))])
  }

  // Stops tracking. That also ends the session and stops the time on the task.
  function StopTracking(t: State, wall: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    if EntryRow(Items(t)).None? then t else EndEntries(EndSession(StopTask(t, now), wall, now), wall)
  }

  // Ends the entry that is running. There are more if several devices started
  // one without a connection.
  function EndEntries(t: State, wall: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    if EntryRow(Items(t)).None? then t else Record(t, EntryEnds(Items(t), 0, wall) + [Halt(RunningKey())])
  }

  function EntryEnds(s: seq<Item>, i: nat, wall: nat): seq<Change>
    requires i <= |s|
    decreases |s| - i
  {
    match RowWith(s, RunningKey(), "yes", i)
    case None => []
    case Some(k) =>
      var x := s[k];
      (match SpanOf(s, x, wall)
       case None => []
       case Some(span) =>
         // The name as it was written, so that a later change by hand is noticed.
         var name := match ReadLine(x.text) case Some(l) => l.name case None => span.name;
         [PutText(x.id, EntryText(span.start, Some(span.end), name)),
          PutKey(x.id, StartKey(), NatText(span.start)), PutKey(x.id, EndKey(), NatText(span.end))])
      + [DropKey(x.id, SeenKey())] + EntryEnds(s, k + 1, wall)
  }

  // ----- Changing when tracking began -----

  // What it means to let the running entry begin at another time.
  datatype StartPlan = StartPlan(
    start: nat,              // when it would begin
    future: bool,            // that is later than now, and not possible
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
    StartPlan(start, start > wall, if latest.Some? && latest.value.end > start then latest else None)
  }

  // The time that is possible: not after now.
  function StartIn(s: seq<Item>, from: nat, wall: nat): (r: nat)
    ensures r <= wall
  {
    var start := PlanStart(s, from, wall).start;
    if start > wall then wall else start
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

  predicate IsLength(n: nat) { 1 <= n <= 600 }

  // The length for new sessions, in minutes. Before version 0.5.0 each timed
  // list had one, and the first of these counts until another is chosen.
  function SessionLength(s: seq<Item>): (r: nat)
    ensures IsLength(r)
  {
    match RowWith(s, MarkKey(), SessionsMark(), 0)
    case Some(i) => if IsLength(Amount(s[i], LengthKey())) then Amount(s[i], LengthKey()) else FirstLength(s, 0)
    case None => FirstLength(s, 0)
  }

  function FirstLength(s: seq<Item>, i: nat): (r: nat)
    requires i <= |s|
    ensures IsLength(r)
    decreases |s| - i
  {
    if i == |s| then DefaultLength()
    else if Flag(s[i], TimedKey()) && IsLength(Amount(s[i], LengthKey())) then Amount(s[i], LengthKey())
    else FirstLength(s, i + 1)
  }

  function StartSession(t: State, wall: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    if SessionRow(s).Some? then t
    else
      var fresh_ := NewId(t);
      Record(t, [MakeHome(fresh_), Append(SessionsMark(), NewSession(s, fresh_ + 3, wall, now))])
  }

  function NewSession(s: seq<Item>, id: nat, wall: nat, now: nat): Item
  {
    Item(id, 0, DayText(wall) + "T" + ClockText(wall), "", false, false,
         [Pair(OpenKey(), "yes"), Pair(RefKey(), FreshRef(s, now + 1, |s|)),
          Pair(StartKey(), NatText(wall)), Pair(PlannedKey(), NatText(SessionLength(s) * 60000)),
          Pair(SinceKey(), NatText(now)), Pair(SeenKey(), NatText(now))])
  }

  // Ends the session. That also stops the time on the task.
  function EndSession(t: State, wall: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    if SessionRow(Items(t)).None? then t
    else
      var t := StopTask(t, now);
      var s := Items(t);
      Record(t, SessionEnds(s, 0, wall, now) + [Halt(OpenKey())])
  }

  // As with entries, there can be more than one.
  function SessionEnds(s: seq<Item>, i: nat, wall: nat, now: nat): seq<Change>
    requires i <= |s|
    decreases |s| - i
  {
    match RowWith(s, OpenKey(), "yes", i)
    case None => []
    case Some(k) =>
      var x := s[k];
      var start := Amount(x, StartKey());
      var end := if wall < start then start else wall;
      var spent := Amount(x, SpentKey()) + SessionElapsed(x, now);
      var tasks := TasksOf(s, x);
      [PutKey(x.id, SpentKey(), NatText(spent)), PutKey(x.id, EndKey(), NatText(end)), PutKey(x.id, TasksKey(), NatText(tasks)),
       DropKey(x.id, SinceKey()), DropKey(x.id, SeenKey()), DropKey(x.id, ListKey()),
       PutNote(x.id, SessionNote(x, start, end, spent, tasks))]
      + SessionEnds(s, k + 1, wall, now)
  }

  // How many tasks were completed in a session, in all timed lists.
  function TasksOf(s: seq<Item>, x: Item): nat
  {
    var ref := Value(x, RefKey());
    if ref == "" || !Flag(x, OpenKey()) then Amount(x, TasksKey()) else |DoneIn(s, 0, ref, [])|
  }

  function DoneIn(s: seq<Item>, i: nat, ref: string, acc: seq<nat>): seq<nat>
    requires i <= |s|
    decreases |s| - i
  {
    match RowWith(s, TimedKey(), "yes", i)
    case None => acc
    case Some(l) => DoneIn(s, End(s, l), ref, DoneTasks(Mirror.Stand(s, l), l + 1, End(s, l), ref, acc))
  }

  // Adds the tasks from i up to j that were completed in a session. A task that
  // is in several lists, by mirrors, is added once.
  function DoneTasks(s: seq<Item>, i: nat, j: nat, ref: string, acc: seq<nat>): seq<nat>
    requires i <= |s| && j <= |s|
    decreases |s| - i
  {
    if i >= j then acc
    else DoneTasks(s, AfterSteps(s, i), j, ref,
                   if s[i].done && Value(s[i], SessionKey()) == ref && Leaf(s, i) && s[i].id !in acc then acc + [s[i].id] else acc)
  }

  function SessionNote(x: Item, start: nat, end: nat, spent: nat, tasks: nat): string
  {
    var breaks := |Words(Value(x, LogKey()))|;
    DayText(start) + " " + ClockText(start) + Dash() + EndText(start, end)
    + ", " + Units(spent) + " of " + Units(Amount(x, PlannedKey()))
    + ", " + NatText(tasks) + (if tasks == 1 then " task" else " tasks")
    + (if breaks == 0 then "" else ", " + NatText(breaks) + (if breaks == 1 then " interruption" else " interruptions"))
  }

  // ----- The time on a task -----

  // The task of a list that has time next, if there is any left to do.
  function NextIn(s: seq<Item>, list: nat): Option<nat>
  {
    var l := IndexOf(s, list);
    if l == |s| then None else ActiveIn(Mirror.Stand(s, l), l)
  }

  // Starts the time on a task of a timed list: the one that is given, or else
  // the next one. If another task has time now, that one stops.
  function StartTask(t: State, list: nat, task: Option<nat>, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    var l := IndexOf(s, list);
    if l == |s| || !Flag(s[l], TimedKey()) then t
    else
      var k := match task case Some(id) => IndexOf(s, id) case None => |s|;
      if task.Some? && (k == |s| || !Open(s[k])) then t
      else
        var t1 := Record(t, TaskTime(s, now) + if k == |s| then [] else Unpin(s, 0) + [PutKey(s[k].id, PinKey(), "yes")]);
        if NextIn(Items(t1), list).None? then t
        else if TimingRow(s) == Some(l) then t1
        else Record(t1, [Halt(TimingKey()), PutKey(list, TimingKey(), "yes"), PutKey(list, TimingSinceKey(), NatText(now)),
                         PutKey(list, TimingSeenKey(), NatText(now))])
  }

  // Stops the time on the task, and nothing else.
  function StopTask(t: State, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    match TimingRow(s)
    case None => t
    case Some(l) => Record(t, TaskTime(s, now) + [DropKey(s[l].id, TimingSinceKey()), DropKey(s[l].id, TimingSeenKey()), Halt(TimingKey())])
  }

  // ----- Overtime -----

  // A task goes overtime when it has had half as much time again as it was
  // allotted, or later if more was asked for.
  function LimitOf(x: Item): (r: nat)
  {
    var usual := Allotted(x) * 90000;
    if Amount(x, LimitKey()) > usual then Amount(x, LimitKey()) else usual
  }

  // How long the time goes on after that when nobody answers.
  function WaitTime(): nat { 600000 }

  // The task that receives time, and how much it has had.
  function WorkingOn(s: seq<Item>, now: nat): (r: Option<(nat, nat)>)
    ensures r.Some? ==> r.value.0 < |s|
  {
    match Receiving(s)
    case None => None
    case Some(id) => var k := IndexOf(s, id); if k == |s| then None else Some((k, Amount(s[k], MsKey()) + TaskElapsed(s, now)))
  }

  // For how long the task has been overtime.
  function Over(s: seq<Item>, now: nat): Option<nat>
  {
    match WorkingOn(s, now)
    case None => None
    case Some((k, ms)) => if ms >= LimitOf(s[k]) then Some(ms - LimitOf(s[k])) else None
  }

  // Runs every second. A task that was stopped before gets a few more minutes
  // when it is started again.
  function Overtime(t: State, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var s := Items(t);
    match WorkingOn(s, now)
    case None => t
    case Some((k, ms)) =>
      var x := s[k];
      if Flag(x, OverrunKey()) then Record(t, [DropKey(x.id, OverrunKey()), PutKey(x.id, LimitKey(), NatText(ms + 300000))])
      else if ms < LimitOf(x) + WaitTime() then t
      // This much is not from waiting: the task had it before it was started,
      // or in a version without a limit. So it stays, and the question comes.
      else if ms >= LimitOf(x) + WaitTime() + 60000 then Record(t, [PutKey(x.id, LimitKey(), NatText(ms))])
      else StopOverrun(t, x, ms - LimitOf(x), now)
  }

  // Stops the time on the task, and takes back what it had since the limit.
  function StopOverrun(t: State, x: Item, over: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var t1 := StopTask(t, now);
    Record(t1, [PutKey(x.id, MsKey(), NatText(LimitOf(x))), PutKey(x.id, OverrunKey(), "yes")] + LessWorked(Items(t1), over))
  }

  function LessWorked(s: seq<Item>, over: nat): seq<Change>
  {
    match EntryRow(s)
    case None => []
    case Some(e) =>
      var had := Amount(s[e], WorkedKey());
      if Value(s[e], WorkedKey()) == "" then [] else [PutKey(s[e].id, WorkedKey(), NatText(if had > over then had - over else 0))]
  }

  // Without an answer, the time on a task ends when the waiting time is over,
  // and no other timer does.
  lemma OvertimeEnds(t: State, now: nat)
    requires Good(t) && WorkingOn(Items(t), now).Some?
    requires var (k, ms) := WorkingOn(Items(t), now).value; var x := Items(t)[k];
             !Flag(x, OverrunKey()) && LimitOf(x) + WaitTime() <= ms < LimitOf(x) + WaitTime() + 60000
    ensures !Runs(Items(Overtime(t, now)), TimingKey())
    ensures forall k :: TimerKey(k) && k != TimingKey() ==> Same(Items(t), Items(Overtime(t, now)), k)
  {
    TimerKeys();
    var (k, ms) := WorkingOn(Items(t), now).value;
    var x := Items(t)[k];
    StopTaskStops(t, now);
    var t1 := StopTask(t, now);
    var c := [PutKey(x.id, MsKey(), NatText(LimitOf(x))), PutKey(x.id, OverrunKey(), "yes")] + LessWorked(Items(t1), ms - LimitOf(x));
    var q := Overtime(t, now);
    assert q == Record(t1, c);
    assert AllQuiet(c, TimingKey());
    AllSame(t1.doc, c, TimingKey());
    assert Same(Items(t1), Items(q), TimingKey());
    forall j | TimerKey(j) && j != TimingKey() ensures Same(Items(t), Items(q), j) {
      assert AllQuiet(c, j);
      AllSame(t1.doc, c, j);
      assert Same(Items(t), Items(t1), j);
    }
  }

  function MoreTime(t: State, minutes: nat, now: nat): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    match WorkingOn(Items(t), now)
    case None => t
    case Some((k, ms)) => Record(t, [PutKey(Items(t)[k].id, LimitKey(), NatText(ms + minutes * 60000))])
  }

  // More time changes when a task goes overtime, and not the time it has had.
  lemma MoreTimeKeeps(x: Item, ms: nat, minutes: nat)
    requires CleanItem(x) && minutes > 0
    ensures var y := Item1(x, PutKey(x.id, LimitKey(), NatText(ms + minutes * 60000)));
            Amount(y, MsKey()) == Amount(x, MsKey()) && LimitOf(y) > ms
  {
    AmountPut(x, LimitKey(), ms + minutes * 60000);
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
    forall k :: i <= k < e ==> s[k].done || !Named(s[k]) || Flag(s[k], UntimedKey())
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
          case Some(i) => Value(s[i], RefKey())
          case None => "";
        App.Settle(App.Commit(a, TickRun(a.doc, b, e, !AllDone(s, b, e), session), a.cursor, App.NoGroup))
  }

  // ----- Commands -----

  datatype Command =
    | Edit(c: App.Command)
    | ToggleTimed(id: nat)
    | ToggleSingle(id: nat)
    | ToggleUntimed(id: nat)                   // whether an item in a timed list has no time
    | ToggleStar(id: nat)
    | ToggleSearch(query: string)              // whether a search is in the list of starred ones
    | SetLength(minutes: nat)                  // of sessions
    | ResetTimes(id: nat)
    | SetTime(id: nat, ms: nat)                // the time of an item, with what is nested under it
    | SetAllotted(id: nat, minutes: nat)       // 0 for the usual time
    | DropItem(id: nat)                        // an item that need not be on the page
    | OpenDay(day: nat)
    | GiveRefs(x: nat, y: nat)                 // so that mirrors can refer to the items
    | Track(id: nat, wall: nat)
    | Pause(wall: nat)
    | StartAt(from: nat, wall: nat)            // when the running entry began, in whole minutes
    | Begin(wall: nat)                         // a session
    | Finish(wall: nat)
    | Work(list: nat, task: Option<nat>)       // on a task, or on the next one of the list
    | Rest
    | More(minutes: nat)                       // for a task that is overtime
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

  // ----- Stars -----

  function StarKey(): string { "own-star" }
  function SearchesMark(): string { "searches" }

  function Starred(s: seq<Item>, i: nat): seq<Item>
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then [] else (if Flag(s[i], StarKey()) then [s[i]] else []) + Starred(s, i + 1)
  }

  // The starred searches are the texts of the items under one of the app's own.
  function SearchesIn(s: seq<Item>, i: nat, e: nat): seq<Item>
    requires i <= e <= |s|
    decreases e - i
  {
    if i == e then [] else (if |Find.Parse(s[i].text)| > 0 then [s[i]] else []) + SearchesIn(s, i + 1, e)
  }

  function Searches(s: seq<Item>): seq<Item>
  {
    match RowWith(s, MarkKey(), SearchesMark(), 0) case None => [] case Some(c) => SearchesIn(s, c + 1, End(s, c))
  }

  function SearchRow(s: seq<Item>, i: nat, e: nat, q: string): (r: Option<nat>)
    requires i <= e <= |s|
    ensures r.Some? ==> i <= r.value < e && s[r.value].text == q
    decreases e - i
  {
    if i == e then None else if s[i].text == q then Some(i) else SearchRow(s, i + 1, e, q)
  }

  // Adds a search to the list, or takes it away.
  function StarSearch(t: State, q: string): (r: State)
    requires Good(t)
    ensures Good(r)
  {
    var fresh_ := NewId(t);
    var x := Item(fresh_ + 1, 0, q, "", false, false, []);
    if q == "" || !CleanCheck(x) then t
    else
      var d := Ensure(t.doc, fresh_, 0, Titled(fresh_, 0, "Starred searches", SearchesMark()), None);
      match RowWith(d.items, MarkKey(), SearchesMark(), 0)
      case None => t
      case Some(c) =>
        match SearchRow(d.items, c + 1, End(d.items, c), q)
        case Some(i) => App.Settle(App.Commit(t, Edits.Delete(d, i, End(d.items, i)), t.cursor, App.NoGroup))
        case None => App.Settle(App.Commit(t, InsertAs(d, End(d.items, c), x.(depth := d.items[c].depth + 1)), t.cursor, App.NoGroup))
  }

  function Unpin(s: seq<Item>, i: nat): seq<Change>
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then [] else (if Flag(s[i], PinKey()) then [DropKey(s[i].id, PinKey())] else []) + Unpin(s, i + 1)
  }

  // A number above `seed` and all references, so that it and those after it
  // are new. Looking once is enough for any number of items.
  function AboveRefs(s: seq<Item>, i: nat, seed: nat): (r: nat)
    requires i <= |s|
    ensures r >= seed
    ensures forall k :: i <= k < |s| && Digits(Value(s[k], RefKey())).Some? ==> Digits(Value(s[k], RefKey())).value < r
    decreases |s| - i
  {
    if i == |s| then seed
    else AboveRefs(s, i + 1, match Digits(Value(s[i], RefKey())) case Some(n) => (if n >= seed then n + 1 else seed) case None => seed)
  }

  lemma NewRef(s: seq<Item>, seed: nat, n: nat, k: nat)
    requires n >= AboveRefs(s, 0, seed) && k < |s|
    ensures Value(s[k], RefKey()) != NatText(n)
  { NatRoundTrip(n); }

  // Gives references to the items of a run that have none.
  function Refs(s: seq<Item>, top: nat, i: nat, e: nat, seed: nat): seq<Change>
    requires i <= e <= |s|
    decreases e - i
  {
    if i == e then []
    else if s[i].depth != top || Mirror.IsMirror(s[i]) || Value(s[i], RefKey()) != "" then Refs(s, top, i + 1, e, seed)
    else
      [PutKey(s[i].id, RefKey(), NatText(seed))] + Refs(s, top, i + 1, e, seed + 1)
  }

  // Commands about an item apply to the original in case of a mirror.
  function Resolved(s: seq<Item>, c: Command): Command
  {
    match c
    case ToggleTimed(id) => ToggleTimed(Mirror.OwnId(s, id))
    case ToggleSingle(id) => ToggleSingle(Mirror.OwnId(s, id))
    case ToggleUntimed(id) => ToggleUntimed(Mirror.OwnId(s, id))
    case ToggleStar(id) => ToggleStar(Mirror.OwnId(s, id))
    case ResetTimes(id) => ResetTimes(Mirror.OwnId(s, id))
    case SetTime(id, ms) => SetTime(Mirror.OwnId(s, id), ms)
    case SetAllotted(id, n) => SetAllotted(Mirror.OwnId(s, id), n)
    case Work(list, task) => Work(Mirror.OwnId(s, list), match task case None => None case Some(id) => Some(Mirror.OwnId(s, id)))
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
    case ToggleTimed(id) =>
      var on := TimingRow(s);
      SetFlag(if on.Some? && s[on.value].id == id then StopTask(t, now) else t, id, TimedKey())
    case ToggleSingle(id) => SetFlag(t, id, SingleKey())
    case ToggleUntimed(id) => SetFlag(t, id, UntimedKey())
    case ToggleStar(id) => SetFlag(t, id, StarKey())
    case ToggleSearch(q) => StarSearch(t, ToText(Trim(q)))
    case SetLength(n) =>
      var m := if n < 1 then 1 else if n > 600 then 600 else n;
      // The length of a session that is going on changes with it.
      Record(t, [MakeHome(NewId(t)), PutOn(SessionsMark(), LengthKey(), NatText(m))]
        + if SessionRow(s).Some? then [PutKey(s[SessionRow(s).value].id, PlannedKey(), NatText(m * 60000))] else [])
    case ResetTimes(id) => Record(Flush(t, now), [ResetList(id)])
    case SetTime(id, ms) =>
      // What was counted until now is replaced too.
      var t := Flush(t, now);
      var i := IndexOf(Items(t), id);
      if i == |Items(t)| then t
      else Record(t, [PutKey(id, MsKey(), NatText(OwnTime(Items(t), i, ms))), DropKey(id, LimitKey()), DropKey(id, OverrunKey())])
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
         if i == |s| then t else Record(t, Refs(s, s[i].depth, i, i + 1, AboveRefs(s, 0, now)))
       case Some((b, e)) => Record(t, Refs(s, s[b].depth, b, e, AboveRefs(s, 0, now))))
    case OpenDay(day) => Calendar.OpenDay(t, day)
    case Track(id, wall) => StartTracking(t, id, wall, now)
    case Pause(wall) => StopTracking(t, wall, now)
    case StartAt(from, wall) => SetStart(t, from, wall)
    case Begin(wall) => StartSession(t, wall, now)
    case Finish(wall) => EndSession(t, wall, now)
    case Work(list, task) => StartTask(t, list, task, now)
    case Rest => StopTask(t, now)
    case More(minutes) => MoreTime(t, minutes, now)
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
    var r := if !c.Tock? && !c.Here? && !Looks(c) && MovesOn(Items(t), Items(r), now)
      then var t := Flush(t, now); Tidy(t, c, Apply(t, c, now))
      else r;
    // After the last task of the list, the time on tasks stops.
    if c.Edit? && c.c.ToggleDone? && TimingRow(Items(r)).Some? && Receiving(Items(r)).None?
    then Tidy(r, Rest, StopTask(r, now))
    else r
  }

  // Whether there is time to write before the outline becomes `q`.
  predicate MovesOn(s: seq<Item>, q: seq<Item>, now: nat)
  {
    (TaskElapsed(s, now) > 0 && Receiving(q) != Receiving(s))
    || (SessionRow(s).Some? && SessionElapsed(s[SessionRow(s).value], now) > 0 && SessionRow(q).None?)
  }

  // ----- What stops and what does not -----

  // Whether a timer is running: tracking, a session or the time on a task, by
  // the key that it has.
  ghost predicate Runs(s: seq<Item>, k: string) { exists i :: 0 <= i < |s| && Value(s[i], k) == "yes" }
  ghost predicate Same(s: seq<Item>, q: seq<Item>, k: string) { Runs(s, k) <==> Runs(q, k) }

  ghost predicate TimerKey(k: string) { k == RunningKey() || k == OpenKey() || k == TimingKey() }

  // A change that neither starts nor stops the timer with this key.
  ghost predicate Quiet(c: Change, k: string)
  {
    match c
    case PutKey(_, j, _) => j != k
    case DropKey(_, j) => j != k
    case AddTo(_, j, _) => j != k
    case PutOn(_, j, _) => j != k
    case Halt(j) => j != k
    case Append(_, x) => Value(x, k) != "yes"
    case _ => true
  }

  ghost predicate AllQuiet(c: seq<Change>, k: string) { forall i :: 0 <= i < |c| ==> Quiet(c[i], k) }

  lemma TimerKeys()
    ensures RunningKey() != OpenKey() && RunningKey() != TimingKey() && OpenKey() != TimingKey()
    ensures forall k :: TimerKey(k) ==> k !in [ListKey(), PlannedKey(), SpentKey(), TasksKey(), LogKey(), LengthKey(), PinKey(),
              SinceKey(), TimingSinceKey(), SeenKey(), TimingSeenKey(), StartKey(), EndKey(), ProjectKey(), NameKey(), RefKey(),
              MsKey(), BreaksKey(), SessionKey(), MarkKey(), MirrorKey(), Mirror.Format.FormatKey(), TimedKey(), WorkedKey(),
              LimitKey(), OverrunKey()]
  {
    assert RunningKey()[4] == 'r' && RunningKey()[5] == 'u' && OpenKey()[4] == 'o' && TimingKey()[4] == 't' && TimingKey()[5] == 'i';
    assert ListKey()[4] == 'l' && PlannedKey()[4] == 'p' && SpentKey()[4] == 's' && TasksKey()[5] == 'a' && LogKey()[4] == 'l';
    assert LengthKey()[0] == 'l' && PinKey()[4] == 'p' && SinceKey()[4] == 's' && |TimingSinceKey()| == 16 && SeenKey()[4] == 's';
    assert |TimingSeenKey()| == 15 && StartKey()[4] == 's' && EndKey()[4] == 'e' && ProjectKey()[4] == 'p' && NameKey()[4] == 'n';
    assert RefKey()[4] == 'r' && RefKey()[5] == 'e' && MsKey()[4] == 'm' && BreaksKey()[4] == 'b' && SessionKey()[4] == 's';
    assert |MarkKey()| == 8 && MirrorKey()[0] == 'm' && Mirror.Format.FormatKey()[0] == 'f' && TimedKey()[0] == 't';
    assert WorkedKey()[4] == 'w' && LimitKey()[4] == 'l' && OverrunKey()[4] == 'o' && OverrunKey()[5] == 'v' && OpenKey()[5] == 'p';
  }

  lemma NoKey(x: Item, k: string)
    requires forall i :: 0 <= i < |x.meta| ==> x.meta[i].key != k
    ensures Value(x, k) == ""
  { NoPair(x.meta, k); }

  lemma NoPair(m: Meta, k: string)
    requires forall i :: 0 <= i < |m| ==> m[i].key != k
    ensures Get(m, k) == None
  {
    if |m| > 0 { NoPair(m[1..], k); }
  }

  lemma InsertSame(d: Doc, q: nat, x: Item, k: string)
    requires Valid(d) && CleanItem(x) && Fits(d.items, q, x.depth) && Value(x, k) != "yes"
    ensures Same(d.items, InsertAs(d, q, x).items, k)
  {
    if x.id >= d.next {
      var s, r := d.items, InsertAs(d, q, x).items;
      var added := Renumber([x], x.id);
      assert r == s[..q] + added + s[q..];
      assert |added| == 1 && added[0].meta == x.meta;
      assert r[q] == added[0];
      forall i | 0 <= i < |s| && Value(s[i], k) == "yes" ensures Runs(r, k) {
        assert r[if i < q then i else i + 1] == s[i];
      }
      forall i | 0 <= i < |r| && Value(r[i], k) == "yes" ensures Runs(s, k) {
        assert i != q;
        assert r[i] == s[if i < q then i else i - 1];
      }
    }
  }

  lemma EnsureSame(d: Doc, id: nat, depth: nat, x: Item, parent: Option<string>, k: string)
    requires Valid(d) && x.id == id && Value(x, k) != "yes"
    ensures Same(d.items, Ensure(d, id, depth, x, parent).items, k)
  {
    if CleanCheck(x) && RowWith(d.items, MarkKey(), Value(x, MarkKey()), 0).None? {
      match parent
      case None => InsertSame(d, |d.items|, x.(depth := 0), k);
      case Some(mark) =>
        match RowWith(d.items, MarkKey(), mark, 0)
        case None =>
        case Some(i) => InsertSame(d, End(d.items, i), x.(depth := d.items[i].depth + 1), k);
    }
  }

  lemma ItemSame(x: Item, c: Change, k: string)
    requires CleanItem(x) && TimerKey(k) && Quiet(c, k)
    ensures Value(Item1(x, c), k) == Value(x, k)
  { TimerKeys(); }

  lemma TitledPlain(id: nat, depth: nat, text: string, mark: string, k: string)
    requires k != MarkKey()
    ensures Value(Titled(id, depth, text, mark), k) != "yes"
  { NoKey(Titled(id, depth, text, mark), k); }

  lemma HomeSame(d: Doc, id: nat, k: string)
    requires Valid(d) && TimerKey(k)
    ensures Same(d.items, Change1(d, MakeHome(id)).items, k)
  {
    assert k != MarkKey() by { TimerKeys(); }
    hide Ensure, Titled, Runs, Value, TimerKey;
    var a, b, c := "Time tracking", "Sessions", "Time entries";
    var d1 := Ensure(d, id, 0, Titled(id, 0, a, HomeMark()), None);
    var d2 := Ensure(d1, id + 1, 1, Titled(id + 1, 1, b, SessionsMark()), Some(HomeMark()));
    var d3 := Ensure(d2, id + 2, 1, Titled(id + 2, 1, c, EntriesMark()), Some(HomeMark()));
    assert Same(d.items, d1.items, k) by { TitledPlain(id, 0, a, HomeMark(), k); EnsureSame(d, id, 0, Titled(id, 0, a, HomeMark()), None, k); }
    assert Same(d1.items, d2.items, k) by { TitledPlain(id + 1, 1, b, SessionsMark(), k); EnsureSame(d1, id + 1, 1, Titled(id + 1, 1, b, SessionsMark()), Some(HomeMark()), k); }
    assert Same(d2.items, d3.items, k) by { TitledPlain(id + 2, 1, c, EntriesMark(), k); EnsureSame(d2, id + 2, 1, Titled(id + 2, 1, c, EntriesMark()), Some(HomeMark()), k); }
    assert Change1(d, MakeHome(id)) == d3;
  }

  lemma AppendSame(d: Doc, mark: string, x: Item, k: string)
    requires Valid(d) && Value(x, k) != "yes"
    ensures Same(d.items, Change1(d, Append(mark, x)).items, k)
  {
    match RowWith(d.items, MarkKey(), mark, 0) {
      case None =>
      case Some(i) => if CleanCheck(x) { InsertSame(d, End(d.items, i), x.(depth := d.items[i].depth + 1), k); }
    }
  }

  lemma ChangeSame(d: Doc, c: Change, k: string)
    requires Valid(d) && TimerKey(k) && Quiet(c, k)
    ensures Same(d.items, Change1(d, c).items, k)
  {
    match c
    case MakeHome(id) => HomeSame(d, id, k);
    case Append(mark, x) => AppendSame(d, mark, x, k);
    case Halt(j) =>
      var s, r := d.items, Change1(d, c).items;
      assert forall i :: 0 <= i < |s| ==> Value(r[i], k) == Value(s[i], k);
    case _ =>
      hide Item1, Quiet, TimerKey;
      var s, r := d.items, Change1(d, c).items;
      forall i | 0 <= i < |s| ensures Value(r[i], k) == Value(s[i], k) { ItemSame(s[i], c, k); }
  }

  lemma AllSame(d: Doc, c: seq<Change>, k: string)
    requires Valid(d) && TimerKey(k) && AllQuiet(c, k)
    ensures Same(d.items, ChangeAll(d, c).items, k)
    decreases |c|
  {
    if |c| > 0 {
      ChangeSame(d, c[0], k);
      AllSame(Change1(d, c[0]), c[1..], k);
    }
  }

  lemma AllThen(d: Doc, a: seq<Change>, b: seq<Change>)
    requires Valid(d)
    ensures ChangeAll(d, a + b) == ChangeAll(ChangeAll(d, a), b)
    decreases |a|
  {
    if |a| == 0 { assert a + b == b; }
    else {
      assert (a + b)[1..] == a[1..] + b;
      AllThen(Change1(d, a[0]), a[1..], b);
    }
  }

  // When `Halt` is the last change, the timer is off.
  lemma HaltStops(d: Doc, a: seq<Change>, k: string)
    requires Valid(d)
    ensures !Runs(ChangeAll(d, a + [Halt(k)]).items, k)
  {
    AllThen(d, a, [Halt(k)]);
    var d1 := ChangeAll(d, a);
    assert [Halt(k)][1..] == [];
    assert ChangeAll(d1, [Halt(k)]) == Change1(d1, Halt(k));
  }

  lemma FlushSame(t: State, now: nat, k: string)
    requires Good(t) && TimerKey(k)
    ensures AllQuiet(SessionTime(Items(t), now), k) && AllQuiet(TaskTime(Items(t), now), k)
    ensures Same(Items(t), Items(Flush(t, now)), k)
  {
    TimerKeys();
    var c := SessionTime(Items(t), now) + TaskTime(Items(t), now);
    assert AllQuiet(c, k);
    if |c| > 0 { AllSame(t.doc, c, k); }
  }

  lemma StopTaskStops(t: State, now: nat)
    requires Good(t)
    ensures !Runs(Items(StopTask(t, now)), TimingKey())
    ensures forall k :: TimerKey(k) && k != TimingKey() ==> Same(Items(t), Items(StopTask(t, now)), k)
  {
    TimerKeys();
    var s := Items(t);
    match TimingRow(s)
    case None =>
    case Some(l) =>
      var a := TaskTime(s, now) + [DropKey(s[l].id, TimingSinceKey()), DropKey(s[l].id, TimingSeenKey())];
      var c := TaskTime(s, now) + [DropKey(s[l].id, TimingSinceKey()), DropKey(s[l].id, TimingSeenKey()), Halt(TimingKey())];
      assert c == a + [Halt(TimingKey())];
      HaltStops(t.doc, a, TimingKey());
      forall k | TimerKey(k) && k != TimingKey() ensures Same(s, Items(StopTask(t, now)), k) {
        FlushSame(t, now, k);
        AllSame(t.doc, c, k);
      }
  }

  lemma SessionEndsQuiet(s: seq<Item>, i: nat, wall: nat, now: nat, k: string)
    requires i <= |s| && TimerKey(k)
    ensures AllQuiet(SessionEnds(s, i, wall, now), k)
    decreases |s| - i
  {
    TimerKeys();
    match RowWith(s, OpenKey(), "yes", i)
    case None =>
    case Some(j) => SessionEndsQuiet(s, j + 1, wall, now, k);
  }

  lemma CloseSessions(t: State, wall: nat, now: nat)
    requires Good(t)
    ensures var r := Record(t, SessionEnds(Items(t), 0, wall, now) + [Halt(OpenKey())]);
            !Runs(Items(r), OpenKey()) && Same(Items(t), Items(r), RunningKey()) && Same(Items(t), Items(r), TimingKey())
  {
    var a := SessionEnds(Items(t), 0, wall, now);
    HaltStops(t.doc, a, OpenKey());
    forall k | k == RunningKey() || k == TimingKey() ensures Same(Items(t), ChangeAll(t.doc, a + [Halt(OpenKey())]).items, k) {
      SessionEndsQuiet(Items(t), 0, wall, now, k);
      TimerKeys();
      AllSame(t.doc, a + [Halt(OpenKey())], k);
    }
  }

  lemma EndSessionStops(t: State, wall: nat, now: nat)
    requires Good(t)
    ensures !Runs(Items(EndSession(t, wall, now)), OpenKey())
    ensures Runs(Items(t), OpenKey()) ==> !Runs(Items(EndSession(t, wall, now)), TimingKey())
    ensures !Runs(Items(t), OpenKey()) ==> EndSession(t, wall, now) == t
    ensures !Runs(Items(t), TimingKey()) ==> !Runs(Items(EndSession(t, wall, now)), TimingKey())
    ensures Same(Items(t), Items(EndSession(t, wall, now)), RunningKey())
  {
    if SessionRow(Items(t)).Some? {
      TimerKeys();
      StopTaskStops(t, now);
      assert Same(Items(t), Items(StopTask(t, now)), RunningKey());
      CloseSessions(StopTask(t, now), wall, now);
    }
  }

  lemma EntryEndsQuiet(s: seq<Item>, i: nat, wall: nat, k: string)
    requires i <= |s| && TimerKey(k)
    ensures AllQuiet(EntryEnds(s, i, wall), k)
    decreases |s| - i
  {
    TimerKeys();
    match RowWith(s, RunningKey(), "yes", i)
    case None =>
    case Some(j) => EntryEndsQuiet(s, j + 1, wall, k);
  }

  lemma EndEntriesStops(t: State, wall: nat)
    requires Good(t)
    ensures !Runs(Items(EndEntries(t, wall)), RunningKey())
    ensures forall k :: TimerKey(k) && k != RunningKey() ==> Same(Items(t), Items(EndEntries(t, wall)), k)
  {
    if EntryRow(Items(t)).Some? {
      var a := EntryEnds(Items(t), 0, wall);
      HaltStops(t.doc, a, RunningKey());
      forall k | TimerKey(k) && k != RunningKey() ensures Same(Items(t), Items(EndEntries(t, wall)), k) {
        EntryEndsQuiet(Items(t), 0, wall, k);
        AllSame(t.doc, a + [Halt(RunningKey())], k);
      }
    }
  }

  lemma TrackSame(t: State, id: nat, wall: nat, now: nat, k: string)
    requires Good(t) && TimerKey(k) && k != RunningKey()
    ensures Same(Items(t), Items(StartTracking(t, id, wall, now)), k)
  {
    TimerKeys();
    var s := Items(t);
    var i := IndexOf(s, id);
    if i < |s| {
      var p := ProjectOf(s, i);
      var t0 := Flush(t, now);
      FlushSame(t, now, k);
      EndEntriesStops(t0, wall);
      var t1 := EndEntries(t0, wall);
      var s1 := Items(t1);
      var q := IndexOf(s1, s[p].id);
      if q < |s1| {
        var (r, give) := RefOf(s1, q, now);
        var name := LineName(s1[q].text);
        var fresh_ := NewId(t1);
        var x := Item(fresh_ + 3, 0, EntryText(wall, None, name), "", false, false,
                 [Pair(RunningKey(), "yes"), Pair(StartKey(), NatText(wall)), Pair(ProjectKey(), r), Pair(NameKey(), name),
                  Pair(SeenKey(), NatText(now)), Pair(WorkedKey(), "0")]);
        NoKey(x, k);
        AllSame(t1.doc, give + [MakeHome(fresh_), Append(EntriesMark(), x)], k);
      }
    }
  }

  lemma BeginSame(t: State, wall: nat, now: nat, k: string)
    requires Good(t) && TimerKey(k) && k != OpenKey()
    ensures Same(Items(t), Items(StartSession(t, wall, now)), k)
  {
    TimerKeys();
    var s := Items(t);
    if SessionRow(s).None? {
      var fresh_ := NewId(t);
      var x := NewSession(s, fresh_ + 3, wall, now);
      NoKey(x, k);
      AllSame(t.doc, [MakeHome(fresh_), Append(SessionsMark(), x)], k);
    }
  }

  lemma UnpinQuiet(s: seq<Item>, i: nat, k: string)
    requires i <= |s| && TimerKey(k)
    ensures AllQuiet(Unpin(s, i), k)
    decreases |s| - i
  {
    TimerKeys();
    if i < |s| { UnpinQuiet(s, i + 1, k); }
  }

  lemma WorkSame(t: State, list: nat, task: Option<nat>, now: nat, k: string)
    requires Good(t) && TimerKey(k) && k != TimingKey()
    ensures Same(Items(t), Items(StartTask(t, list, task, now)), k)
  {
    TimerKeys();
    var s := Items(t);
    var j := match task case Some(id) => IndexOf(s, id) case None => |s|;
    FlushSame(t, now, k);
    UnpinQuiet(s, 0, k);
    var a := TaskTime(s, now) + if j == |s| then [] else Unpin(s, 0) + [PutKey(s[j].id, PinKey(), "yes")];
    AllSame(t.doc, a, k);
    AllSame(Record(t, a).doc, [Halt(TimingKey()), PutKey(list, TimingKey(), "yes"), PutKey(list, TimingSinceKey(), NatText(now)),
                               PutKey(list, TimingSeenKey(), NatText(now))], k);
  }

  // Making mirrors agree with their originals neither starts nor stops anything.
  lemma SyncSame(d: Doc, k: string)
    requires Valid(d) && TimerKey(k)
    ensures Same(d.items, Mirror.Sync(d).items, k)
  {
    TimerKeys();
    var s, q := d.items, Mirror.Sync(d).items;
    if Mirror.AnyMirror(s, 0, |s|) {
      var os := Mirror.Originals(s, 0, []);
      forall i | 0 <= i < |s| ensures Value(q[i], k) == Value(s[i], k) {
        assert q[i] == Mirror.Synced1(s, os, i);
      }
    }
  }

  // What each command for the timers does to the timers.
  ghost predicate Lower(s: seq<Item>, q: seq<Item>, c: Command)
  {
    var tracking, session, task := RunningKey(), OpenKey(), TimingKey();
    match c
    case Track(_, _) => Same(s, q, session) && Same(s, q, task)
    case Begin(_) => Same(s, q, tracking) && Same(s, q, task)
    case Work(_, _) => Same(s, q, tracking) && Same(s, q, session)
    case Pause(_) => !Runs(q, tracking) && if Runs(s, tracking) then !Runs(q, session) && !Runs(q, task) else Same(s, q, session) && Same(s, q, task)
    case Finish(_) => !Runs(q, session) && Same(s, q, tracking) && if Runs(s, session) then !Runs(q, task) else Same(s, q, task)
    case Rest => !Runs(q, task) && Same(s, q, tracking) && Same(s, q, session)
    case _ => true
  }

  lemma ApplyLower(t: State, c: Command, now: nat)
    requires Good(t)
    ensures Lower(Items(t), Items(Apply(t, c, now)), c)
  {
    TimerKeys();
    match c
    case Track(id, wall) => TrackSame(t, id, wall, now, OpenKey()); TrackSame(t, id, wall, now, TimingKey());
    case Begin(wall) => BeginSame(t, wall, now, RunningKey()); BeginSame(t, wall, now, TimingKey());
    case Work(list, task) => WorkSame(t, list, task, now, RunningKey()); WorkSame(t, list, task, now, OpenKey());
    case Finish(wall) => EndSessionStops(t, wall, now);
    case Rest => StopTaskStops(t, now);
    case Pause(wall) =>
      if EntryRow(Items(t)).Some? {
        StopTaskStops(t, now);
        var t1 := StopTask(t, now);
        EndSessionStops(t1, wall, now);
        var t2 := EndSession(t1, wall, now);
        EndEntriesStops(t2, wall);
        assert Same(Items(t2), Items(EndEntries(t2, wall)), OpenKey());
        assert Same(Items(t2), Items(EndEntries(t2, wall)), TimingKey());
      }
    case _ =>
  }

  // Starting a timer starts and stops no other. Stopping one stops those below
  // it (tracking, session, task) and none above it.
  lemma StopsDownwards(t: State, c: Command, now: nat)
    requires Good(t)
    ensures Lower(Items(t), Items(Step(t, c, now)), c)
  {
    if c.Track? || c.Begin? || c.Work? || c.Pause? || c.Finish? || c.Rest? {
      var c1 := Resolved(Items(t), c);
      OnceLower(t, t, c1, now);
      var f := Flush(t, now);
      forall k | TimerKey(k) ensures Same(Items(t), Items(f), k) { FlushSame(t, now, k); }
      OnceLower(t, f, c1, now);
    }
  }

  lemma OnceLower(t: State, f: State, c: Command, now: nat)
    requires Good(t) && Good(f) && !c.Tock? && !c.Edit? && !c.DropItem?
    requires forall k :: TimerKey(k) ==> Same(Items(t), Items(f), k)
    ensures Lower(Items(t), Items(Tidy(f, c, Apply(f, c, now))), c)
  {
    var r := Apply(f, c, now);
    ApplyLower(f, c, now);
    TidySame(f, c, r);
    var q := Items(Tidy(f, c, r));
    assert Same(Items(t), Items(f), RunningKey()) && Same(Items(t), Items(f), OpenKey()) && Same(Items(t), Items(f), TimingKey());
    assert Same(Items(r), q, RunningKey()) && Same(Items(r), q, OpenKey()) && Same(Items(r), q, TimingKey());
  }

  // The time on tasks stops by itself after the last one is completed.
  lemma StopsWhenDone(t: State, x: nat, y: nat, now: nat)
    requires Good(t)
    ensures var q := Items(Step(t, Edit(App.ToggleDone(x, y)), now)); Runs(q, TimingKey()) ==> Receiving(q).Some?
  {
    var c := Resolved(Items(t), Edit(App.ToggleDone(x, y)));
    var once := Tidy(t, c, Apply(t, c, now));
    var f := Flush(t, now);
    var r := if MovesOn(Items(t), Items(once), now) then Tidy(f, c, Apply(f, c, now)) else once;
    if TimingRow(Items(r)).Some? && Receiving(Items(r)).None? {
      StopTaskStops(r, now);
      TidySame(r, Rest, StopTask(r, now));
      assert Same(Items(StopTask(r, now)), Items(Tidy(r, Rest, StopTask(r, now))), TimingKey());
    }
  }

  lemma TidySame(t: State, c: Command, r: State)
    requires Good(t) && Good(r) && !c.Tock? && !c.Edit? && !c.DropItem?
    ensures forall k :: TimerKey(k) ==> Same(Items(r), Items(Tidy(t, c, r)), k)
  {
    forall k | TimerKey(k) ensures Same(Items(r), Items(Tidy(t, c, r)), k) { SyncSame(r.doc, k); }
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
    leaf: bool, allotted: nat, under: nat,     // `under` is the time of the items under it
    untimed: bool,                             // only there to be read
    overrun: bool)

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
            !step && Leaf(s, i), Allotted(s[i]), Sum(s, MsKey(), i + 1, End(s, i)), IsUntimed(s, list + 1, i), Flag(s[i], OverrunKey()))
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
      var elapsed := TaskElapsed(Items(t), now);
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
      var elapsed := TaskElapsed(s, now);
      seq(|up|, i requires 0 <= i < |up| => TaskRowAt(t, v, l, Some(k), Some(k), [], elapsed, up[i]))
    case _ => []
  }

  datatype Panel = Panel(
    project: Option<Item>,       // the project of the page
    list: Option<Item>,          // the timed list of the page
    tracking: Option<Span>,      // the running entry
    here: bool,                  // whether it is for the project of the page
    session: Option<SessionInfo>,
    timing: Option<Item>,        // the timed list whose tasks receive time
    task: Option<Item>,          // the task that receives time, or would
    taskMs: nat,
    over: Option<nat>,           // for how long the task has been overtime
    canStart: bool,              // whether the page's list has a task to start
    length: nat,                 // the length for new sessions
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
                Amount(x, SpentKey()) + (if Flag(x, OpenKey()) then SessionElapsed(x, now) else 0),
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
    var timing := TimingRow(s);
    var from := if timing.Some? then timing else list;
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
      match timing case None => None case Some(l) => Some(s[l]),
      task,
      match task case None => 0 case Some(x) => Amount(x, MsKey()) + (if Receiving(s) == Some(x.id) then TaskElapsed(s, now) else 0),
      Over(s, now),
      match list case None => false case Some(l) => ActiveIn(v, l).Some?,
      SessionLength(s),
      match task case None => MinutesPerTask() case Some(x) => Allotted(x),
      match list case None => 0 case Some(l) => OpenLeaves(v, l + 1, End(s, l)),
      match list case None => 0 case Some(l) => OpenMinutes(v, l + 1, End(s, l)),
      match list case None => false case Some(l) => ActiveIn(v, l).None? && AnyTask(v, l + 1, End(s, l)))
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

  // How much of the tracked time had a task, for each of the periods.
  function FocusFor(t: State, periods: seq<Period>, wall: nat, now: nat): seq<Focus>
  {
    var s := Items(t);
    var x := match RowWith(s, MarkKey(), EntriesMark(), 0)
      case None => []
      case Some(i) => WorkedFrom(s, i + 1, End(s, i), wall, if Receiving(s).Some? then TaskElapsed(s, now) else 0);
    seq(|periods|, k requires 0 <= k < |periods| => var (a, b) := Bounds(periods[k], wall); FocusOf(x, a, b))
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
