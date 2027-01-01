include "Edits.dfy"
include "View.dfy"
include "Kinds.dfy"
include "Paste.dfy"
include "Document.dfy"
include "Mirror.dfy"
include "Board.dfy"

// The whole application as a state and the commands that change it. The browser
// code sends commands here and draws the state that comes back. It has no
// outline logic of its own.
module App {
  import opened Base
  import opened Text
  import opened Outline
  import opened Edits
  import opened View
  import Find = Search
  import Paste
  import Document
  import Format
  import Opml
  import Mirror
  import opened Kinds
  import Board

  // ----- State -----

  datatype Field = TextField | NoteField

  datatype Cursor =
    | Nowhere
    | Caret(id: nat, field: Field, pos: nat)
    | Range(anchor: nat, head: nat) // whole items, from one to the other

  datatype Snapshot = Snapshot(doc: Doc, cursor: Cursor, zoom: Option<nat>, at: seq<nat>)

  // Which run of typing the last change belongs to, so that undo takes back a
  // run and not a single letter.
  datatype Group = NoGroup | Typing(id: nat, field: Field)

  // The same item can be on the page more than once, because an unfolded mirror
  // has the rows of its original under it. `at` says where the cursor is: the
  // mirrors that it is under, outermost first. `made` counts the changes that
  // can be undone.
  datatype State = State(
    doc: Doc, cursor: Cursor, zoom: Option<nat>, at: seq<nat>, hideDone: bool, query: string,
    past: seq<Snapshot>, future: seq<Snapshot>, group: Group, made: nat)

  ghost predicate Good(a: State)
  {
    Valid(a.doc) &&
    (forall k :: 0 <= k < |a.past| ==> Valid(a.past[k].doc)) &&
    (forall k :: 0 <= k < |a.future| ==> Valid(a.future[k].doc))
  }

  function MaxUndo(): nat { 200 }

  // ----- What is on screen -----

  // The rows of the open item (or of the whole outline): from `lo` up to `hi`,
  // where the outermost ones have depth `floor`.
  datatype Region = Region(lo: nat, hi: nat, floor: nat)

  function PageRoot(a: State): (r: Option<nat>)
    ensures r.Some? ==> r.value < |a.doc.items|
  {
    match a.zoom
    case None => None
    case Some(id) => var i := IndexOf(a.doc.items, id); if i < |a.doc.items| then Some(i) else None
  }

  // The item whose children are the rows at a place: the zoomed one, or the
  // original of the innermost mirror.
  function RootAt(a: State, at: seq<nat>): (r: Option<nat>)
    ensures r.Some? ==> r.value < |a.doc.items|
  {
    if |at| == 0 then PageRoot(a)
    else
      var m := IndexOf(a.doc.items, at[|at| - 1]);
      if m == |a.doc.items| then None else Mirror.TargetOf(a.doc.items, m)
  }

  // The same for the place where the cursor is. Commands apply there.
  function RootRow(a: State): (r: Option<nat>)
    ensures r.Some? ==> r.value < |a.doc.items|
  {
    RootAt(a, a.at)
  }

  function RegionAt(a: State, at: seq<nat>): (r: Region)
    ensures r.lo <= r.hi <= |a.doc.items|
    ensures Valid(a.doc) ==> Fits(a.doc.items, r.hi, r.floor) && Fits(a.doc.items, r.lo, r.floor)
  {
    match RootAt(a, at)
    case None => Region(0, |a.doc.items|, 0)
    case Some(i) => Region(i + 1, End(a.doc.items, i), a.doc.items[i].depth + 1)
  }

  function RegionOf(a: State): (r: Region)
    ensures r.lo <= r.hi <= |a.doc.items|
    ensures Valid(a.doc) ==> Fits(a.doc.items, r.hi, r.floor) && Fits(a.doc.items, r.lo, r.floor)
  {
    RegionAt(a, a.at)
  }

  function OnScreenNow(a: State): (r: seq<nat>)
    ensures forall k :: 0 <= k < |r| ==> r[k] < |a.doc.items|
  {
    OnScreenAt(a, a.at)
  }

  // A search for completed items shows them, also while they are hidden.
  predicate HidesDone(a: State) { a.hideDone && !Find.WantsDone(Find.Parse(a.query)) }

  function OnScreenAt(a: State, at: seq<nat>): (r: seq<nat>)
    ensures forall k :: 0 <= k < |r| ==> r[k] < |a.doc.items|
  {
    var g := RegionAt(a, at);
    var q := Find.Parse(a.query);
    OnScreenRowsSpec(a.doc.items, g.lo, g.hi, HidesDone(a), q);
    var r := OnScreenRows(a.doc.items, g.lo, g.hi, HidesDone(a), q);
    assert forall k :: 0 <= k < |r| ==> r[k] in r;
    // An item that is being edited stays while it does not match a search.
    if |q| == 0 || !a.cursor.Caret? || at != a.at then r
    else
      var i := IndexOf(a.doc.items, a.cursor.id);
      if g.lo <= i < g.hi then WithRow(r, i) else r
  }

  // Adds a row number to an ordered list of row numbers.
  function WithRow(r: seq<nat>, i: nat): (q: seq<nat>)
    ensures i in q
    ensures forall k :: 0 <= k < |q| ==> q[k] in r || q[k] == i
  {
    var p := Place(r, i, 0);
    if p < |r| && r[p] == i then r else r[..p] + [i] + r[p..]
  }

  // The first position at or after p that holds a number that is at least i.
  function Place(r: seq<nat>, i: nat, p: nat): (q: nat)
    requires p <= |r|
    ensures p <= q <= |r|
    ensures forall k :: p <= k < q ==> r[k] < i
    ensures q < |r| ==> r[q] >= i
    decreases |r| - p
  {
    if p == |r| || r[p] >= i then p else Place(r, i, p + 1)
  }

  // How many mirrors can be unfolded inside each other.
  function MaxInside(): nat { 3 }

  // Whether a place is under a mirror of row j.
  predicate Inside(a: State, at: seq<nat>, j: nat)
    decreases |at|
  {
    |at| > 0 && (RootAt(a, at) == Some(j) || Inside(a, at[..|at| - 1], j))
  }

  // The original of a mirror that can show what is nested under it. A mirror
  // inside its own original cannot, because that would never end.
  function Unfolds(a: State, at: seq<nat>, m: nat): (r: Option<nat>)
    requires m < |a.doc.items|
    ensures r.Some? ==> r.value < |a.doc.items|
  {
    var s := a.doc.items;
    if |at| >= MaxInside() || !Mirror.IsMirror(s[m]) || |Find.Parse(a.query)| > 0 then None
    else match Mirror.TargetOf(s, m)
      case None => None
      case Some(j) =>
        if j <= m < End(s, j) || Inside(a, at, j) then None else Some(j)
  }

  // Whether the rows of a place are on the page: each mirror on the way is on
  // screen and unfolded.
  predicate Shown(a: State, at: seq<nat>)
    decreases |at|
  {
    |at| == 0 ||
    var up := at[..|at| - 1];
    var m := IndexOf(a.doc.items, at[|at| - 1]);
    Shown(a, up) && m < |a.doc.items| && !a.doc.items[m].collapsed && m in OnScreenAt(a, up) && Unfolds(a, up, m).Some?
  }

  // A row of the page, with the mirrors that it is under. `number` is the place
  // among the numbered items right above it, or 0.
  datatype Row = Row(item: Item, level: nat, parent: bool, at: seq<nat>, mirror: bool, kind: string, number: nat)

  // A mirror is what its original is.
  function KindAt(s: seq<Item>, i: nat): string
    requires i < |s|
  {
    if !Mirror.IsMirror(s[i]) then KindOf(s[i])
    else match Mirror.TargetOf(s, i) case Some(j) => KindOf(s[j]) case None => ""
  }

  function NumberAt(s: seq<Item>, i: nat): (r: nat)
    requires WF(s) && i < |s|
    ensures r > 0 <==> KindAt(s, i) == "number"
    decreases i
  {
    if KindAt(s, i) != "number" then 0
    else match PrevSibling(s, i, false)
      case None => 1
      case Some(p) => 1 + NumberAt(s, p)
  }

  function Rows(a: State): seq<Row>
    requires Good(a)
  {
    var g := RegionAt(a, []);
    var on := OnScreenAt(a, []);
    UnfoldAll(a, seq(|on|, k requires 0 <= k < |on| => RowOf(a, [], 0, g.floor, on[k])), 0)
  }

  function RowOf(a: State, at: seq<nat>, level: nat, floor: nat, i: nat): Row
    requires Good(a) && i < |a.doc.items|
  {
    var s := a.doc.items;
    Row(s[i], level + if s[i].depth >= floor then s[i].depth - floor else 0,
        if Mirror.IsMirror(s[i]) then (match Unfolds(a, at, i) case Some(j) => HasChildren(s, j) case None => false) else HasChildren(s, i),
        at, Mirror.IsMirror(s[i]), KindAt(s, i), NumberAt(s, i))
  }

  // Adds the rows of a place, from the one at position k of `on`, without what
  // mirrors among them show.
  function RowsAt(a: State, at: seq<nat>, level: nat, floor: nat, on: seq<nat>, k: nat, acc: Stack<Row>): Stack<Row>
    requires Good(a) && k <= |on| && forall i :: 0 <= i < |on| ==> on[i] < |a.doc.items|
    decreases |on| - k
  {
    if k == |on| then acc else RowsAt(a, at, level, floor, on, k + 1, Push(acc, RowOf(a, at, level, floor, on[k])))
  }

  function RowsUnder(a: State, at: seq<nat>, level: nat, acc: Stack<Row>): Stack<Row>
    requires Good(a)
  {
    RowsAt(a, at, level, RegionAt(a, at).floor, OnScreenAt(a, at), 0, acc)
  }

  // Unfolds the mirrors that are inside n other mirrors.
  function Unfold(a: State, list: seq<Row>, n: nat, k: nat, acc: Stack<Row>): Stack<Row>
    requires Good(a) && k <= |list|
    decreases |list| - k
  {
    if k == |list| then acc
    else
      var x := list[k];
      var next := Push(acc, x);
      Unfold(a, list, n, k + 1,
             if x.mirror && x.parent && !x.item.collapsed && |x.at| == n then RowsUnder(a, x.at + [x.item.id], x.level + 1, next) else next)
  }

  // Outer mirrors come first, and then the ones that they brought along.
  function UnfoldAll(a: State, list: seq<Row>, n: nat): seq<Row>
    requires Good(a)
    decreases if n < MaxInside() then MaxInside() - n else 0
  {
    if n >= MaxInside() || !Waiting(list, n, 0) then list else UnfoldAll(a, Unfold(a, list, n, 0, Empty).Seq(), n + 1)
  }

  predicate Waiting(list: seq<Row>, n: nat, k: nat)
    requires k <= |list|
    decreases |list| - k
  {
    if k == |list| then false else if list[k].mirror && |list[k].at| == n then true else Waiting(list, n, k + 1)
  }

  // The item that is zoomed into.
  function Title(a: State): Option<Item>
  {
    match PageRoot(a) case None => None case Some(i) => Some(a.doc.items[i])
  }

  // Whether the page is a board.
  predicate OnBoard(a: State) { match Title(a) case Some(x) => Board.IsBoard(x) case None => false }

  // The items above the one that is zoomed into, outermost first.
  function Crumbs(a: State): seq<Item>
    requires Good(a)
  {
    match PageRoot(a)
    case None => []
    case Some(i) =>
      var up := Ancestors(a.doc.items, i);
      seq(|up|, k requires 0 <= k < |up| => a.doc.items[up[k]])
  }

  // ----- Keeping the cursor on screen -----

  function LastBelow(r: seq<nat>, i: nat): (q: Option<nat>)
    ensures q.Some? ==> q.value in r && q.value < i
  {
    var p := Place(r, i, 0);
    if p == 0 then None else Some(r[p - 1])
  }

  function FirstFrom(r: seq<nat>, i: nat): (q: Option<nat>)
    ensures q.Some? ==> q.value in r && q.value >= i
  {
    var p := Place(r, i, 0);
    if p == |r| then None else Some(r[p])
  }

  function EndOf(s: seq<Item>, i: nat): Cursor
    requires i < |s|
  {
    Caret(s[i].id, TextField, |s[i].text|)
  }

  function Clamp(p: nat, n: nat): nat { if p <= n then p else n }

  // The nearest place for a cursor at row i: the row itself if it is on
  // screen, or else one next to it.
  function Near(a: State, on: seq<nat>, i: nat): Cursor
    requires forall k :: 0 <= k < |on| ==> on[k] < |a.doc.items|
  {
    match LastBelow(on, i)
    case Some(k) => EndOf(a.doc.items, k)
    case None =>
      match FirstFrom(on, i)
      case Some(k) => Caret(a.doc.items[k].id, TextField, 0)
      case None => match RootRow(a) case Some(k) => EndOf(a.doc.items, k) case None => Nowhere
  }

  // Whether the cursor is at something that is drawn.
  ghost predicate CursorShown(a: State)
  {
    var s := a.doc.items;
    var shown := (id: nat) =>
      var i := IndexOf(s, id);
      i < |s| && (i in OnScreenNow(a) || RootRow(a) == Some(i));
    match a.cursor
    case Nowhere => true
    case Caret(id, field, pos) => shown(id) &&
      pos <= (if field.TextField? then |s[IndexOf(s, id)].text| else |s[IndexOf(s, id)].note|)
    case Range(x, y) => IndexOf(s, x) in OnScreenNow(a) && IndexOf(s, y) in OnScreenNow(a)
  }

  // Leaves a zoom whose item is gone, and moves a cursor that would be off
  // screen to the closest row that is on screen.
  function Settle(a: State): (r: State)
    ensures r.doc == a.doc && r.past == a.past && r.future == a.future
  {
    var a := if a.zoom.Some? && PageRoot(a).None? then a.(zoom := None) else a;
    var a := if |a.at| == 0 || (!a.cursor.Nowhere? && Shown(a, a.at)) then a
             else a.(at := [], cursor := if a.cursor.Nowhere? then Nowhere else Caret(a.at[0], TextField, 0));
    ToMirror(SettleHere(a))
  }

  // The row of an original, seen from under a mirror, is the mirror itself.
  function ToMirror(a: State): (r: State)
    ensures r.doc == a.doc && r.past == a.past && r.future == a.future
  {
    var s := a.doc.items;
    if |a.at| == 0 || !a.cursor.Caret? || RootRow(a) != Some(IndexOf(s, a.cursor.id)) then a
    else
      var id := a.at[|a.at| - 1];
      var m := IndexOf(s, id);
      if m == |s| then a
      else a.(at := a.at[..|a.at| - 1],
              cursor := Caret(id, a.cursor.field, Clamp(a.cursor.pos, if a.cursor.field.TextField? then |s[m].text| else |s[m].note|)))
  }

  function SettleHere(a: State): (r: State)
    ensures r.doc == a.doc && r.past == a.past && r.future == a.future
    ensures r.zoom == a.zoom && r.at == a.at && r.query == a.query && r.hideDone == a.hideDone
  {
    var s := a.doc.items;
    if a.cursor.Nowhere? then a
    else
      var on := OnScreenNow(a);
      match a.cursor
      case Caret(id, field, pos) =>
        var i := IndexOf(s, id);
        if i < |s| && (RootRow(a) == Some(i) || i in on) then
          a.(cursor := Caret(id, field, Clamp(pos, if field.TextField? then |s[i].text| else |s[i].note|)))
        else a.(cursor := Near(a, on, i))
      case Range(x, y) =>
        var i, j := IndexOf(s, x), IndexOf(s, y);
        if i < |s| && j < |s| && i in on && j in on then a else a.(cursor := Near(a, on, j))
      case Nowhere => a
  }

  // After any command, the cursor is at a row that is drawn, or nowhere.
  lemma SettleShows(a: State)
    requires Good(a)
    ensures CursorShown(Settle(a))
  {
    var a1 := if a.zoom.Some? && PageRoot(a).None? then a.(zoom := None) else a;
    var a2 := if |a1.at| == 0 || (!a1.cursor.Nowhere? && Shown(a1, a1.at)) then a1
              else a1.(at := [], cursor := if a1.cursor.Nowhere? then Nowhere else Caret(a1.at[0], TextField, 0));
    SettleHereShows(a2);
    var r := SettleHere(a2);
    if |r.at| > 0 && r.cursor.Caret? && RootRow(r) == Some(IndexOf(a.doc.items, r.cursor.id)) {
      var up := r.at[..|r.at| - 1];
      var m := IndexOf(a.doc.items, r.at[|r.at| - 1]);
      assert Shown(a2, a2.at);
      assert |Find.Parse(a2.query)| == 0;
      assert m in OnScreenAt(a2, up);
      assert RegionAt(Settle(a), up) == RegionAt(a2, up);
      assert OnScreenAt(Settle(a), up) == OnScreenAt(a2, up);
    }
  }

  lemma SettleHereShows(a1: State)
    requires Good(a1)
    ensures CursorShown(SettleHere(a1))
  {
    var a := a1;
    var r := SettleHere(a);
    var s := a.doc.items;
    var g := RegionOf(a1);
    assert RegionOf(r) == g && RootRow(r) == RootRow(a1);
    var q := Find.Parse(a1.query);
    var base := OnScreenRows(s, g.lo, g.hi, HidesDone(a1), q);
    assert forall k :: k in base ==> k in OnScreenNow(a1) && k in OnScreenNow(r) by {
      WithRowKeeps(base, if a1.cursor.Caret? then IndexOf(s, a1.cursor.id) else 0);
      WithRowKeeps(base, if r.cursor.Caret? then IndexOf(s, r.cursor.id) else 0);
    }
    assert forall k :: 0 <= k < |s| ==> IndexOf(s, s[k].id) == k;
  }

  lemma WithRowKeeps(r: seq<nat>, i: nat)
    ensures forall k :: k in r ==> k in WithRow(r, i)
  {
    var p := Place(r, i, 0);
    assert r == r[..p] + r[p..];
  }

  // ----- Undo -----

  function Now(a: State): Snapshot { Snapshot(a.doc, a.cursor, a.zoom, a.at) }

  function Remember(past: seq<Snapshot>, x: Snapshot): (r: seq<Snapshot>)
    ensures |r| > 0 && r[|r| - 1] == x
    ensures forall k :: 0 <= k < |r| ==> r[k] in past || r[k] == x
  {
    (if |past| < MaxUndo() then past else past[|past| - MaxUndo() + 1..]) + [x]
  }

  // Makes a change that can be undone. Without an actual change to the outline
  // there is nothing to undo, so nothing is remembered.
  function Commit(a: State, doc: Doc, cursor: Cursor, group: Group): (r: State)
    requires Good(a) && Valid(doc)
    ensures Good(r) && r.doc == doc
    ensures doc != a.doc && (group.NoGroup? || group != a.group) ==>
              |r.past| > 0 && r.past[|r.past| - 1] == Now(a) && r.made == a.made + 1
  {
    if doc == a.doc then a.(cursor := cursor)
    else if group.Typing? && group == a.group then a.(doc := doc, cursor := cursor, future := [])
    else a.(doc := doc, cursor := cursor, group := group, future := [], past := Remember(a.past, Now(a)), made := a.made + 1)
  }

  function UndoLast(a: State): (r: State)
    requires Good(a)
    ensures Good(r)
  {
    if |a.past| == 0 then a
    else
      var x := a.past[|a.past| - 1];
      Settle(a.(doc := x.doc, cursor := x.cursor, zoom := x.zoom, at := x.at, group := NoGroup,
                past := a.past[..|a.past| - 1], future := a.future + [Now(a)]))
  }

  function RedoLast(a: State): (r: State)
    requires Good(a)
    ensures Good(r)
  {
    if |a.future| == 0 then a
    else
      var x := a.future[|a.future| - 1];
      Settle(a.(doc := x.doc, cursor := x.cursor, zoom := x.zoom, at := x.at, group := NoGroup,
                future := a.future[..|a.future| - 1], past := a.past + [Now(a)]))
  }

  // Redo puts back exactly what undo took away.
  lemma RedoUndo(a: State)
    requires Good(a) && |a.past| > 0
    ensures RedoLast(UndoLast(a)).doc == a.doc
  {}

  // ----- Commands -----

  datatype Command =
    // Typing. `join` says that this continues the previous run of typing.
    | SetText(id: nat, text: string, pos: nat, join: bool, kinds: seq<string>)
    | SetNote(id: nat, text: string, pos: nat, join: bool)
    // Styles, as in Format.dfy, for a part of a text or for all items from x to y.
    | Style(id: nat, a: nat, b: nat, kind: string)
    | StyleRun(x: nat, y: nat, kind: string)
    // Keys. `a` and `b` are where the selection starts and ends in the text.
    | Enter(id: nat, a: nat, b: nat)
    | Backspace(id: nat)
    | DeleteForward(id: nat)
    // Commands on all items from x to y.
    | Indent(x: nat, y: nat)
    | Outdent(x: nat, y: nat)
    | MoveUp(x: nat, y: nat)
    | MoveDown(x: nat, y: nat)
    | MoveTo(x: nat, y: nat, target: nat, place: Edits.Place)
    | Delete(x: nat, y: nat)
    | Duplicate(x: nat, y: nat)
    | ToggleDone(x: nat, y: nat)
    | SetCollapsed(id: nat, collapsed: bool)
    | SetKind(x: nat, y: nat, kind: string)
    | AddLast
    | AddIn(id: nat)
    | SetBoard(id: nat, on: bool)
    | Paste(id: nat, a: nat, b: nat, own: string, html: string, plain: string)
    | PasteRaw(id: nat, a: nat, b: nat, plain: string)
    | Replace(items: seq<Item>)
    // Looking around.
    | ZoomTo(to: Option<nat>)
    | ZoomOut
    | Search(query: string)
    | ToggleHideDone
    | SetCursor(cursor: Cursor, at: seq<nat>)
    // Puts a mirror of an item that has a reference at item `id`, which it
    // replaces if that is empty, or next to a target.
    | PutMirror(of: nat, id: nat)
    | MirrorTo(x: nat, y: nat, target: nat, place: Edits.Place)
    | Extend(down: bool)
    | Undo
    | Redo

  // The rows from item x to item y, widened to complete siblings with
  // everything nested under them. Only rows below the zoomed item count.
  function RunOf(a: State, x: nat, y: nat): (r: Option<(nat, nat)>)
    requires Good(a)
    ensures r.Some? ==> Block(a.doc.items, r.value.0, r.value.1)
  {
    var s := a.doc.items;
    var g := RegionOf(a);
    var i0, j0 := IndexOf(s, x), IndexOf(s, y);
    var i, j := if i0 <= j0 then i0 else j0, if i0 <= j0 then j0 else i0;
    if !(g.lo <= i && j < g.hi) then None
    else
      var d := MinDepth(s, i, j, s[i].depth);
      var b := PrevAt(s, i, d);
      var e := NextAt(s, j + 1, d);
      assert forall k :: b <= k < e ==> s[k].depth >= d;
      if b < g.lo then None else Some((b, e))
  }

  // The smallest depth among the rows from i to j, or m if that is smaller.
  function MinDepth(s: seq<Item>, i: nat, j: nat, m: nat): (r: nat)
    requires i <= j + 1 <= |s|
    ensures r <= m
    ensures forall k :: i <= k <= j ==> s[k].depth >= r
    decreases j + 1 - i
  {
    if i > j then m else MinDepth(s, i + 1, j, if s[i].depth <= m then s[i].depth else m)
  }

  function Blank(depth: nat): (x: Item)
    ensures CleanItem(x)
  {
    Item(0, depth, "", "", false, false, [])
  }

  // The empty item that Enter puts after an item.
  function BlankAfter(y: Item): (x: Item)
    requires CleanItem(y)
    ensures CleanItem(x) && x.depth == y.depth
  {
    WithKind(Blank(y.depth), Next(KindOf(y)))
  }

  // Makes the items from row b to e, without those nested under them, what `k`
  // says. For a mirror that is its original.
  function SetKinds(d: Doc, b: nat, e: nat, top: nat, k: string): (r: Doc)
    requires Valid(d) && b <= e <= |d.items| && (k == "" || IsKind(k))
    ensures Valid(r) && |r.items| == |d.items|
  {
    // All at once, because changing them one by one would copy the outline each time.
    var s := d.items;
    var r := d.(items := seq(|s|, i requires 0 <= i < |s| =>
      if b <= i < e && s[i].depth == top && !Mirror.IsMirror(s[i]) then WithKind(s[i], k) else s[i]));
    assert Valid(r);
    SetOriginals(r, b, e, top, k)
  }

  function SetOriginals(d: Doc, b: nat, e: nat, top: nat, k: string): (r: Doc)
    requires Valid(d) && b <= e <= |d.items| && (k == "" || IsKind(k))
    ensures Valid(r) && |r.items| == |d.items|
    decreases e - b
  {
    if b == e then d
    else if d.items[b].depth != top then SetOriginals(d, b + 1, e, top, k)
    else match Mirror.TargetOf(d.items, b)
      case Some(j) => SetOriginals(SetItem(d, j, WithKind(d.items[j], k)), b + 1, e, top, k)
      case None => SetOriginals(d, b + 1, e, top, k)
  }

  function IsEmpty(s: seq<Item>, i: nat): bool
    requires i < |s|
  {
    s[i].text == "" && s[i].note == "" && !HasChildren(s, i)
  }

  function OnEnter(a: State, i: nat, from: nat, to: nat): (r: State)
    requires Good(a) && i < |a.doc.items|
    ensures Good(r)
  {
    var d := a.doc;
    var s := d.items;
    var x := s[i];
    var g := RegionOf(a);
    var new_ := Caret(d.next, TextField, 0);
    if RootRow(a) == Some(i) then
      Commit(a, AddRows(d, i + 1, [Blank(x.depth + 1)]), new_, NoGroup)
    else if IsEmpty(s, i) && Leaves(KindOf(x)) then
      Commit(a, SetItem(d, i, WithKind(x, "")), a.cursor, NoGroup)
    else if IsEmpty(s, i) && x.depth > g.floor && (i + 1 == |s| || s[i + 1].depth < x.depth) then
      Commit(a, Edits.Outdent(d, i, End(s, i), g.floor), a.cursor, NoGroup)
    else if from >= |x.text| then
      if HasChildren(s, i) && (!x.collapsed || a.query != "") then
        Commit(a, AddRows(d, i + 1, [Blank(x.depth + 1)]), new_, NoGroup)
      else if !x.collapsed && Unfolds(a, a.at, i).Some? && HasChildren(s, Unfolds(a, a.at, i).value) then
        // Under an unfolded mirror, that is the first child of the original.
        var j := Unfolds(a, a.at, i).value;
        Commit(a, AddRows(d, j + 1, [Blank(s[j].depth + 1)]), new_, NoGroup).(at := a.at + [x.id])
      else
        Commit(a, AddRows(d, End(s, i), [BlankAfter(x)]), new_, NoGroup)
    else
      var to' := if to < from then from else Clamp(to, |x.text|);
      Commit(a, Split(d, i, from, to'), Caret(x.id, TextField, 0), NoGroup)
  }

  // Whether row i can be joined with the one above it. An item that is in
  // several places would change or disappear in all of them.
  predicate CanJoin(s: seq<Item>, i: nat)
    requires 0 < i < |s|
  {
    !Mirror.IsMirror(s[i]) && !Mirror.IsMirror(s[i - 1]) && !Mirror.Mirrored(s, i)
  }

  function OnBackspace(a: State, i: nat): (r: State)
    requires Good(a) && i < |a.doc.items|
    ensures Good(r)
  {
    var s := a.doc.items;
    var on := OnScreenNow(a);
    if RootRow(a) != Some(i) && Leaves(KindOf(s[i])) then
      Commit(a, SetItem(a.doc, i, WithKind(s[i], "")), a.cursor, NoGroup)
    else if RootRow(a) == Some(i) || |s| == 1 then a
    else if IsEmpty(s, i) then
      Commit(a, Edits.Delete(a.doc, i, i + 1), Near(a, on, i), NoGroup)
    else
      match LastBelow(on, i)
      case Some(p) =>
        if p + 1 == i && CanJoin(s, i) then Commit(a, Join(a.doc, i), EndOf(s, p), NoGroup) else a
      case None => a
  }

  function OnDeleteForward(a: State, i: nat): (r: State)
    requires Good(a) && i < |a.doc.items|
    ensures Good(r)
  {
    var s := a.doc.items;
    var on := OnScreenNow(a);
    if RootRow(a) == Some(i) then a
    else
      match FirstFrom(on, i + 1)
      case Some(n) =>
        if IsEmpty(s, i) then Commit(a, Edits.Delete(a.doc, i, i + 1), Caret(s[n].id, TextField, 0), NoGroup)
        else if n == i + 1 && CanJoin(s, n) then Commit(a, Join(a.doc, n), EndOf(s, i), NoGroup)
        else a
      case None => a
  }

  function OnPaste(a: State, i: nat, from: nat, to: nat, p: Paste.Pasted): (r: State)
    requires Good(a) && i < |a.doc.items| && Paste.GoodPaste(p)
    ensures Good(r)
  {
    var d := a.doc;
    var s := d.items;
    var x := s[i];
    match p
    case Nothing => a
    case Inline(t, more) =>
      var f := Clamp(from, |x.text|);
      var e := if to < f then f else Clamp(to, |x.text|);
      var m := Format.MarksOf(x);
      var x' := Format.WithMarks(x.(text := x.text[..f] + t + x.text[e..]),
        if |more| > 0 then Format.Joined(Format.Joined(Format.Cut(m, 0, f), f, Format.Cut(more, 0, |t|)), f + |t|, Format.Cut(m, e, |x.text|))
        else Format.Splice(m, |x.text|, f, e, |t|));
      Commit(a, SetItem(d, i, x'), Caret(x.id, TextField, f + |t|), NoGroup)
    case Rows(items) =>
      if RootRow(a) != Some(i) && IsEmpty(s, i) then
        var d1 := Edits.Delete(d, i, i + 1);
        var d2 := PasteAt(d1, i, x.depth, items);
        Commit(a, d2, LastPasted(d1, items), NoGroup)
      else if RootRow(a) == Some(i) || (HasChildren(s, i) && !x.collapsed) then
        Commit(a, PasteAt(d, i + 1, x.depth + 1, items), LastPasted(d, items), NoGroup)
      else
        Commit(a, PasteAt(d, End(s, i), x.depth, items), LastPasted(d, items), NoGroup)
  }

  function PasteAt(d: Doc, q: nat, depth: nat, items: seq<Item>): (r: Doc)
    requires Valid(d) && Clean(items) && |items| > 0 && Loose(items, 0) && Fits(d.items, q, depth)
    ensures Valid(r)
  {
    ShiftLoose(items, depth);
    var blk := Shift(items, depth);
    assert Clean(blk) by { forall k | 0 <= k < |blk| ensures CleanItem(blk[k]) { assert CleanItem(items[k]); } }
    AddRows(d, q, blk)
  }

  function LastPasted(d: Doc, items: seq<Item>): Cursor
    requires |items| > 0
  {
    Caret(d.next + |items| - 1, TextField, |items[|items| - 1].text|)
  }

  function OnAddLast(a: State): (r: State)
    requires Good(a)
    ensures Good(r)
  {
    var a := a.(at := []);
    var g := RegionOf(a);
    var s := a.doc.items;
    if g.hi > g.lo && s[g.hi - 1].depth == g.floor && IsEmpty(s, g.hi - 1) && !(a.hideDone && s[g.hi - 1].done) then
      a.(cursor := Caret(s[g.hi - 1].id, TextField, 0))
    else Commit(a, AddRows(a.doc, g.hi, [Blank(g.floor)]), Caret(a.doc.next, TextField, 0), NoGroup)
  }

  // A new item after the last one under row i. Under a mirror, that is where
  // the items of the original are.
  function OnAddIn(a: State, i: nat): (r: State)
    requires Good(a) && i < |a.doc.items|
    ensures Good(r)
  {
    var x := a.doc.items[i];
    var d := Edits.SetCollapsed(a.doc, i, false);
    var new_ := Caret(d.next, TextField, 0);
    match if Mirror.IsMirror(x) then Mirror.TargetOf(a.doc.items, i) else None
    case Some(j) => if j < |d.items| then Commit(a, AddRows(d, End(d.items, j), [Blank(d.items[j].depth + 1)]), new_, NoGroup).(at := a.at + [x.id]) else a
    case None => if i < |d.items| then Commit(a, AddRows(d, End(d.items, i), [Blank(d.items[i].depth + 1)]), new_, NoGroup) else a
  }

  function OnExtend(a: State, down: bool): State
  {
    var s := a.doc.items;
    var on := OnScreenNow(a);
    match a.cursor
    case Nowhere => a
    case Caret(id, _, _) => if IndexOf(s, id) in on then a.(cursor := Range(id, id)) else a
    case Range(x, y) =>
      var i := IndexOf(s, y);
      match if down then FirstFrom(on, i + 1) else LastBelow(on, i)
      case Some(k) => a.(cursor := Range(x, s[k].id))
      case None => a
  }

  function OnReplace(a: State, items: seq<Item>): (r: State)
    requires Good(a)
    ensures Good(r)
  {
    if !IsValidRestore(items) then a
    else
      var d := Doc(Renumber(items, a.doc.next), a.doc.next + |items|);
      Commit(a.(zoom := None, at := []), d, Nowhere, NoGroup)
  }

  // A run-time check, so that this command is safe for any list of items.
  predicate IsValidRestore(s: seq<Item>)
    ensures IsValidRestore(s) ==> WF(s) && Clean(s)
  {
    (|s| > 0 ==> s[0].depth == 0) &&
    (forall i :: 0 < i < |s| ==> s[i].depth <= s[i - 1].depth + 1) &&
    (forall i :: 0 <= i < |s| ==>
      (forall k :: 0 <= k < |s[i].text| ==> TextChar(s[i].text[k])) &&
      (forall k :: 0 <= k < |s[i].note| ==> NoteChar(s[i].note[k])) &&
      (forall k :: 0 <= k < |s[i].meta| ==> Key(s[i].meta[k].key)) &&
      (forall k :: 0 <= k < |s[i].meta| ==>
        forall j :: 0 <= j < |s[i].meta[k].value| ==> NoteChar(s[i].meta[k].value[j])))
  }

  function OnZoomOut(a: State): State
    requires Good(a)
  {
    match PageRoot(a)
    case None => a
    case Some(i) =>
      var up := Ancestors(a.doc.items, i);
      a.(zoom := if |up| == 0 then None else Some(a.doc.items[up[|up| - 1]].id),
         at := [], query := "", cursor := Caret(a.doc.items[i].id, TextField, 0))
  }

  // A text after typing. `kinds` are the styles that were turned on or off just
  // before, with nothing selected.
  function Typed(x: Item, text: string, pos: nat, kinds: seq<string>): (r: Item)
    requires CleanItem(x)
    ensures CleanItem(r) && r.id == x.id && r.depth == x.depth && r.text == ToText(text)
  {
    var m := Format.MarksOf(x);
    var x' := x.(text := ToText(text));
    if |m| == 0 && |kinds| == 0 then Format.WithMarks(x', [])
    else
      var (m', p, q) := Format.Edited(m, x.text, x'.text, pos);
      Format.WithMarks(x', if p < q then Format.ToggleAll(m', p, q, kinds) else m')
  }

  function OnStyle(a: State, i: nat, from: nat, to: nat, kind: string): (r: State)
    requires Good(a) && i < |a.doc.items|
    ensures Good(r)
  {
    var x := a.doc.items[i];
    var x' := Format.WithMarks(x, Format.Toggle(Format.MarksOf(x), from, Clamp(to, |x.text|), kind));
    Commit(a, SetItem(a.doc, i, x'), a.cursor, NoGroup)
  }

  // Gives several items a style, or takes it away if all of them have it.
  function StyleRows(d: Doc, b: nat, e: nat, kind: string): (r: Doc)
    requires Valid(d) && b < e <= |d.items|
    ensures Valid(r)
  {
    var s := d.items;
    var have := Format.GoodKind(kind) && forall k :: b <= k < e ==> Format.AllStyled(Format.MarksOf(s[k]), 0, |s[k].text|, kind);
    d.(items := seq(|s|, k requires 0 <= k < |s| =>
      if b <= k < e then
        var m := Format.MarksOf(s[k]);
        Format.WithMarks(s[k], if have then Format.Clear(m, 0, |s[k].text|, Format.Group(kind)) else Format.Apply(m, 0, |s[k].text|, kind))
      else s[k]))
  }

  function OnType(a: State, id: nat, field: Field, text: string, pos: nat, join: bool, kinds: seq<string>): (r: State)
    requires Good(a)
    ensures Good(r)
  {
    var i := IndexOf(a.doc.items, id);
    if i == |a.doc.items| then a
    else
      var x := a.doc.items[i];
      var x' := if field.TextField? then Typed(x, text, pos, kinds) else x.(note := ToNote(text));
      Commit(if join then a else a.(group := NoGroup), SetItem(a.doc, i, x'),
             Caret(id, field, Clamp(pos, |text|)), Typing(id, field))
  }

  function OnPutMirror(a: State, i: nat, x: Item): (r: State)
    requires Good(a) && i < |a.doc.items| && CleanItem(x)
    ensures Good(r)
  {
    var d := a.doc;
    var s := d.items;
    if RootRow(a) == Some(i) then
      Commit(a, AddRows(d, i + 1, [Mirror.NewMirror(x, s[i].depth + 1)]), Caret(d.next, TextField, |x.text|), NoGroup)
    else if IsEmpty(s, i) && !Mirror.Mirrored(s, i) then
      Commit(a, SetItem(d, i, Mirror.NewMirror(x, s[i].depth).(id := s[i].id)), Caret(s[i].id, TextField, |x.text|), NoGroup)
    else
      Commit(a, AddRows(d, End(s, i), [Mirror.NewMirror(x, s[i].depth)]), Caret(d.next, TextField, |x.text|), NoGroup)
  }

  // Mirrors of the items of a run, without what is nested under them.
  function MirrorsOf(s: seq<Item>, b: nat, e: nat, depth: nat): (r: seq<Item>)
    requires b < e <= |s| && Clean(s)
    ensures |r| > 0 && Clean(r) && Loose(r, depth) && forall k :: 0 <= k < |r| ==> r[k].depth == depth
  {
    [Mirror.NewMirror(s[b], depth)] + MoreMirrors(s, s[b].depth, b + 1, e, depth)
  }

  function MoreMirrors(s: seq<Item>, top: nat, i: nat, e: nat, depth: nat): (r: seq<Item>)
    requires i <= e <= |s| && Clean(s)
    ensures Clean(r) && forall k :: 0 <= k < |r| ==> r[k].depth == depth
    decreases e - i
  {
    if i == e then []
    else (if s[i].depth == top then [Mirror.NewMirror(s[i], depth)] else []) + MoreMirrors(s, top, i + 1, e, depth)
  }

  // Puts mirrors of a run next to row t.
  function AddMirrors(d: Doc, b: nat, e: nat, t: nat, place: Edits.Place): (r: Doc)
    requires Valid(d) && b < e <= |d.items| && t < |d.items|
    ensures Valid(r)
  {
    var s := d.items;
    match place
    case Before => AddRows(d, t, MirrorsOf(s, b, e, s[t].depth))
    case Following => AddRows(d, End(s, t), MirrorsOf(s, b, e, s[t].depth))
    case Inside => AddRows(Edits.SetCollapsed(d, t, false), t + 1, MirrorsOf(s, b, e, s[t].depth + 1))
    case Last => AddRows(d, End(s, t), MirrorsOf(s, b, e, s[t].depth + 1))
  }

  function OnRun(a: State, c: Command, x: nat, y: nat): (r: State)
    requires Good(a)
    ensures Good(r)
  {
    match RunOf(a, x, y)
    case None => a
    case Some((b, e)) =>
      var d := a.doc;
      match c
      case Indent(_, _) => Commit(a, Edits.Indent(d, b, e, a.hideDone), a.cursor, NoGroup)
      case Outdent(_, _) => Commit(a, Edits.Outdent(d, b, e, RegionOf(a).floor), a.cursor, NoGroup)
      case MoveUp(_, _) => Commit(a, Edits.MoveUp(d, b, e, a.hideDone), a.cursor, NoGroup)
      case MoveDown(_, _) => Commit(a, Edits.MoveDown(d, b, e, a.hideDone), a.cursor, NoGroup)
      case MoveTo(_, _, target, place) =>
        var t := IndexOf(d.items, target);
        if t < |d.items| then Commit(a, MoveNextTo(d, b, e, t, place), a.cursor, NoGroup) else a
      case MirrorTo(_, _, target, place) =>
        var t := IndexOf(d.items, target);
        if t < |d.items| then Commit(a, AddMirrors(d, b, e, t, place), a.cursor, NoGroup) else a
      case Delete(_, _) =>
        var left := Edits.Delete(d, b, e);
        // An outline always has a line to type on.
        if |left.items| == 0 then Commit(a, AddRows(left, 0, [Blank(0)]), Caret(left.next, TextField, 0), NoGroup)
        else Commit(a, left, AfterDelete(a, b, e), NoGroup)
      case Duplicate(_, _) => Commit(a, Edits.Duplicate(d, b, e), Caret(d.next, TextField, 0), NoGroup)
      case ToggleDone(_, _) => Commit(a, SetDone(d, b, e, !AllDone(d.items, b, e)), a.cursor, NoGroup)
      case SetKind(_, _, k) => if k == "" || IsKind(k) then Commit(a, SetKinds(d, b, e, d.items[b].depth, k), a.cursor, NoGroup) else a
      case StyleRun(_, _, kind) => Commit(a, StyleRows(d, b, e, kind), a.cursor, NoGroup)
      case _ => a
  }

  function AfterDelete(a: State, b: nat, e: nat): Cursor
  {
    var on := OnScreenNow(a);
    match LastBelow(on, b)
    case Some(k) => EndOf(a.doc.items, k)
    case None =>
      match FirstFrom(on, e)
      case Some(k) => Caret(a.doc.items[k].id, TextField, 0)
      case None =>
        // Nothing is left under a mirror, so the cursor goes to the mirror.
        match RootRow(a) case Some(k) => (if |a.at| > 0 then EndOf(a.doc.items, k) else Nowhere) case None => Nowhere
  }

  function Apply(a: State, c: Command): (r: State)
    requires Good(a)
    ensures Good(r)
  {
    var s := a.doc.items;
    match c
    case SetText(id, text, pos, join, kinds) => OnType(a, id, TextField, text, pos, join, kinds)
    case SetNote(id, text, pos, join) => OnType(a, id, NoteField, text, pos, join, [])
    case Style(id, from, to, kind) => var i := IndexOf(s, id); if i < |s| then OnStyle(a, i, from, to, kind) else a
    case StyleRun(x, y, _) => OnRun(a, c, x, y)
    case Enter(id, from, to) => var i := IndexOf(s, id); if i < |s| then OnEnter(a, i, from, to) else a
    case Backspace(id) => var i := IndexOf(s, id); if i < |s| then OnBackspace(a, i) else a
    case DeleteForward(id) => var i := IndexOf(s, id); if i < |s| then OnDeleteForward(a, i) else a
    case Indent(x, y) => OnRun(a, c, x, y)
    case Outdent(x, y) => OnRun(a, c, x, y)
    case MoveUp(x, y) => OnRun(a, c, x, y)
    case MoveDown(x, y) => OnRun(a, c, x, y)
    case MoveTo(x, y, _, _) => OnRun(a, c, x, y)
    case Delete(x, y) => OnRun(a, c, x, y)
    case Duplicate(x, y) => OnRun(a, c, x, y)
    case ToggleDone(x, y) =>
      // The zoomed item itself can be completed too.
      var i := IndexOf(s, x);
      if x == y && RootRow(a) == Some(i)
      then Commit(a, SetItem(a.doc, i, s[i].(done := !s[i].done)), a.cursor, NoGroup)
      else OnRun(a, c, x, y)
    case SetCollapsed(id, v) =>
      var i := IndexOf(s, id); if i < |s| then Commit(a, Edits.SetCollapsed(a.doc, i, v), a.cursor, NoGroup) else a
    case SetKind(x, y, _) => OnRun(a, c, x, y)
    case AddLast => OnAddLast(a)
    case AddIn(id) => var i := IndexOf(s, id); if i < |s| then OnAddIn(a, i) else a
    case SetBoard(id, on) => var i := IndexOf(s, id); if i < |s| then Commit(a, SetItem(a.doc, i, Board.WithBoard(s[i], on)), a.cursor, NoGroup) else a
    case Paste(id, from, to, own, html, plain) =>
      var i := IndexOf(s, id); if i < |s| then OnPaste(a, i, from, to, Document.Parse(own, html, plain)) else a
    case PasteRaw(id, from, to, plain) =>
      var i := IndexOf(s, id); if i < |s| then OnPaste(a, i, from, to, Document.Raw(plain)) else a
    case Replace(items) => OnReplace(a, items)
    case ZoomTo(to) =>
      a.(zoom := match to case None => None case Some(id) => Some(Mirror.OwnId(s, id)), at := [], query := "", group := NoGroup,
         // The row of a mirror is not on the page of its original.
         cursor := if to.Some? && a.cursor.Caret? && a.cursor.id == to.value then a.cursor.(id := Mirror.OwnId(s, to.value)) else a.cursor)
    case ZoomOut => OnZoomOut(a).(group := NoGroup)
    case Search(q) => a.(query := q, at := [], group := NoGroup)
    case ToggleHideDone => a.(hideDone := !a.hideDone)
    case SetCursor(k, at) => a.(cursor := k, at := at)
    case PutMirror(of, id) =>
      var i, j := IndexOf(s, id), IndexOf(s, of);
      if i < |s| && j < |s| && i != j then OnPutMirror(a, i, s[j]) else a
    case MirrorTo(x, y, _, _) => OnRun(a, c, x, y)
    case Extend(down) => OnExtend(a, down)
    case Undo => UndoLast(a)
    case Redo => RedoLast(a)
  }

  // Runs one command. Whatever the command, the outline stays valid.
  function Step(a: State, c: Command): (r: State)
    requires Good(a)
    ensures Good(r)
  {
    // Typing cannot move anything on or off screen, so it skips that check.
    if c.SetText? || c.SetNote? then Apply(a, c) else Settle(Apply(a, c))
  }

  // Undo gives back the outline as it was before the last command, whichever
  // command that was. Typing that continues a run is taken back with the run.
  lemma UndoStep(a: State, c: Command)
    requires Good(a) && !c.Undo? && !c.Redo?
    requires (c.SetText? || c.SetNote?) ==> !c.join
    requires Step(a, c).doc != a.doc
    ensures Step(Step(a, c), Command.Undo).doc == a.doc
  {
    hide AddRows, Edits.Delete, Edits.Duplicate, Edits.Indent, Edits.Outdent, Edits.MoveUp, Edits.MoveDown,
         MoveNextTo, Join, Split, SetDone, PasteAt, OnScreenNow, Document.Parse, Document.Raw, IsValidRestore, Valid;
    var r := Step(a, c);
    assert |r.past| > 0 && r.past[|r.past| - 1].doc == a.doc;
  }

  // The commands that only rearrange or look around keep all that was written.
  lemma StepKeepsContents(a: State, c: Command)
    requires Good(a)
    requires c.Indent? || c.Outdent? || c.MoveUp? || c.MoveDown? || c.MoveTo? || c.SetCollapsed? || c.ZoomTo?
             || c.ZoomOut? || c.Search? || c.ToggleHideDone? || c.SetCursor? || c.Extend?
    ensures Contents(Step(a, c).doc.items) == Contents(a.doc.items)
  {
    hide Contents, Edits.Indent, Edits.Outdent, Edits.MoveUp, Edits.MoveDown, MoveNextTo, OnScreenNow;
    var d := a.doc;
    if c.SetCollapsed? {
      var i := IndexOf(d.items, c.id);
      if i < |d.items| { SetCollapsedContents(d, i, c.collapsed); }
    }
    if c.Indent? || c.Outdent? || c.MoveUp? || c.MoveDown? || c.MoveTo? {
      match RunOf(a, c.x, c.y) {
        case None =>
        case Some((b, e)) =>
          IndentKeepsContents(d, b, e, a.hideDone);
          OutdentKeepsContents(d, b, e, RegionOf(a).floor);
          MoveUpKeepsContents(d, b, e, a.hideDone);
          MoveDownKeepsContents(d, b, e, a.hideDone);
          if c.MoveTo? {
            var t := IndexOf(d.items, c.target);
            if t < |d.items| { MoveNextToKeepsContents(d, b, e, t, c.place); }
          }
      }
    }
  }

  // ----- Starting, saving and restoring -----

  function Fresh(): (r: State)
    ensures Good(r)
  {
    State(Doc([Blank(0)], 1), Nowhere, None, [], false, "", [], [], NoGroup, 0)
  }

  // The state for a saved outline, or None if the text is not one.
  function Load(file: string): (r: Option<State>)
    ensures r.Some? ==> Good(r.value)
  {
    match Opml.Read(file)
    case Bad(_) => None
    case Good(items) => Some(State(Doc(items, |items|), Nowhere, None, [], false, "", [], [], NoGroup, 0))
  }

  // The state for items that come from the log.
  function FromItems(items: seq<Item>): (r: State)
    requires WF(items) && Clean(items) && forall k :: 0 <= k < |items| ==> items[k].id == k
    ensures Good(r) && (|items| > 0 ==> r.doc.items == items)
  {
    // An outline always has a line to type on.
    if |items| == 0 then Fresh() else State(Doc(items, |items|), Nowhere, None, [], false, "", [], [], NoGroup, 0)
  }

  function Save(a: State): string
    requires Good(a)
  {
    Opml.Write(a.doc.items)
  }

  // What is saved can always be loaded, and loading it loses nothing.
  lemma LoadSave(a: State)
    requires Good(a)
    ensures Load(Save(a)).Some?
    ensures Load(Save(a)).value.doc.items == Renumber(a.doc.items, 0)
  {
    Opml.RoundTrip(a.doc.items);
  }

  // Restoring a backup in a running application gives the outline that was
  // backed up, and undo gives back what was there before.
  lemma RestoreBackup(a: State, b: State)
    requires Good(a) && Good(b)
    ensures Opml.Read(Save(b)).Good?
    ensures var r := Step(a, Replace(Opml.Read(Save(b)).items));
            r.doc.items == Renumber(b.doc.items, a.doc.next)
  {
    Opml.RoundTrip(b.doc.items);
    var items := Opml.Read(Save(b)).items;
    assert IsValidRestore(items) by {
      forall i | 0 <= i < |items| ensures CleanItem(items[i]) { assert CleanItem(b.doc.items[i]); }
    }
    assert Renumber(items, a.doc.next) == Renumber(b.doc.items, a.doc.next);
  }

  // ----- Copying -----

  datatype Clip = Clip(own: string, html: string, plain: string)

  // Items that are cut keep everything, because they will be the same items
  // when they are pasted.
  function Copy(a: State, x: nat, y: nat, cut: bool): Option<Clip>
    requires Good(a)
  {
    match RunOf(a, x, y)
    case None => None
    case Some((b, e)) =>
      BlockLoose(a.doc.items, b, e);
      var blk := a.doc.items[b..e];
      var kept := if cut then (if Mirror.AnyMirror(a.doc.items, 0, |a.doc.items|) then Mirror.Taken(a.doc.items, b, e, b, []) else blk) else Copies(blk);
      ShiftLoose(kept, 0);
      var top := Shift(kept, 0);
      Some(Clip(Opml.Write(top), Paste.ToHtml(top), Paste.ToPlain(top)))
  }

  // Copies mirrors of items instead of the items. The items need references.
  // Other applications get the text.
  function CopyMirrors(a: State, x: nat, y: nat): Option<Clip>
    requires Good(a)
  {
    match RunOf(a, x, y)
    case None => None
    case Some((b, e)) => var top := MirrorsOf(a.doc.items, b, e, 0); Some(Clip(Opml.Write(top), Paste.ToHtml(top), Paste.ToPlain(top)))
  }

  // Items as a Markdown document.
  function CopyMarkdown(a: State, x: nat, y: nat): Option<string>
    requires Good(a)
  {
    match RunOf(a, x, y)
    case None => None
    case Some((b, e)) =>
      BlockLoose(a.doc.items, b, e);
      ShiftLoose(a.doc.items[b..e], 0);
      Some(Document.Export(Shift(a.doc.items[b..e], 0)))
  }

  // The page that is open, with everything in it, or the whole outline.
  function PageMarkdown(a: State): string
    requires Good(a)
  {
    var s := a.doc.items;
    match PageRoot(a)
    case None => Document.Export(s)
    case Some(i) =>
      BlockLoose(s, i, End(s, i));
      ShiftLoose(s[i..End(s, i)], 0);
      var page := Shift(s[i..End(s, i)], 0);
      assert Clean(page) by { assert forall k :: 0 <= k < |page| ==> page[k] == s[i + k].(depth := page[k].depth); forall k | 0 <= k < |page| ensures CleanItem(page[k]) { assert CleanItem(s[i + k]); } }
      Document.ExportPage(page)
  }

  // A part of one text.
  function CopyText(a: State, id: nat, from: nat, to: nat): Clip
  {
    var i := IndexOf(a.doc.items, id);
    if i == |a.doc.items| then Clip("", "", "")
    else
      var x := a.doc.items[i];
      var e := Clamp(to, |x.text|);
      var f := Clamp(from, e);
      var part := Format.WithMarks(x.(text := x.text[f..e]), Format.Cut(Format.MarksOf(x), f, e));
      Clip("", Format.ToHtml(part), part.text)
  }

  // ----- When to offer a backup -----

  // Times are in milliseconds. A backup is offered when there are changes that
  // no backup has, and `every` has passed since the last backup (or since the
  // first change, if there is none) and since the last time it was declined.
  predicate BackupDue(now: int, since: int, declined: int, every: int, changed: bool)
  {
    changed && every > 0 && now - since >= every && now - declined >= SnoozeTime(every)
  }

  // Declining puts the offer off for a day, or less if backups are more
  // frequent than that.
  function SnoozeTime(every: int): int { if every < 86400000 then every else 86400000 }

  // ----- When an encrypted outline locks by itself -----

  // Times are in milliseconds. `used` is when the app was last used, in any tab,
  // and `left` is when this page went out of sight, if it is. It locks when
  // nobody used it for `after`, unless that is 0, and with `leaving` also when
  // it is left. Going to another tab of the app is not leaving, and that one
  // needs a moment to say that it is used. A session or a task that runs keeps
  // it open, because locking would stop its time.
  predicate LockDue(now: int, used: int, left: Option<int>, after: int, leaving: bool, timing: bool)
  {
    !timing && ((after > 0 && now - used >= after) || (leaving && left.Some? && now - left.value >= LeaveTime() && used < left.value))
  }
  function LeaveTime(): int { 1500 }

  // Whether an outline can stay open for longer with the second setting than
  // with the first.
  predicate Looser(after: int, leaving: bool, after': int, leaving': bool)
  { (after > 0 && (after' <= 0 || after' > after)) || (leaving && !leaving') }

  // With a setting that is not looser, it locks whenever it did before.
  lemma StricterLocks(now: int, used: int, left: Option<int>, after: int, leaving: bool, after': int, leaving': bool, timing: bool)
    requires !Looser(after, leaving, after', leaving')
    requires LockDue(now, used, left, after, leaving, timing)
    ensures LockDue(now, used, left, after', leaving', timing)
  {}

  // Without a setting it stays open, and being used keeps it open.
  lemma LocksOnlyWhenAsked(now: int, used: int, left: Option<int>, after: int, leaving: bool, timing: bool)
    requires LockDue(now, used, left, after, leaving, timing)
    ensures !timing && (after > 0 || leaving) && (left.None? ==> now - used >= after > 0)
  {}

  // Once it is time to lock, it stays so until somebody comes back.
  lemma LockStaysDue(now: int, later: int, used: int, left: Option<int>, after: int, leaving: bool)
    requires LockDue(now, used, left, after, leaving, false) && now <= later
    ensures LockDue(later, used, left, after, leaving, false)
  {}

  // ----- The size of the text -----

  // In percent. The steps grow with the text, so that each one is as noticeable.
  const TextSizes: seq<int> := [75, 85, 100, 115, 130, 150, 175, 200]

  function NextLarger(now: int, i: nat): int
    requires i < |TextSizes|
    decreases |TextSizes| - i
  {
    if i == |TextSizes| - 1 || TextSizes[i] > now then TextSizes[i] else NextLarger(now, i + 1)
  }

  function NextSmaller(now: int, i: nat): int
    requires i < |TextSizes|
  {
    if i == 0 || TextSizes[i] < now then TextSizes[i] else NextSmaller(now, i - 1)
  }

  function OtherTextSize(now: int, larger: bool): int
  { if larger then NextLarger(now, 0) else NextSmaller(now, |TextSizes| - 1) }

  // What the browser kept may be anything.
  function TextSize(kept: int): int
  { if kept in TextSizes then kept else 100 }

  // It is always one of the sizes, and moves the way that was asked for, until
  // the last one. The way back leads to the same size.
  lemma {:fuel NextLarger, 9} {:fuel NextSmaller, 9} TextSizeSteps(now: int, larger: bool)
    requires now in TextSizes
    ensures TextSize(now) == now
    ensures var to := OtherTextSize(now, larger);
      to in TextSizes &&
      (to == now ==> now == if larger then 200 else 75) &&
      (to != now ==> (to > now <==> larger) && OtherTextSize(to, !larger) == now)
  {
    var i :| 0 <= i < |TextSizes| && TextSizes[i] == now;
    assert i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7;
  }
}
