include "Edits.dfy"
include "View.dfy"
include "Paste.dfy"

// The whole application as a state and the commands that change it. The browser
// code sends commands here and draws the state that comes back. It has no
// outline logic of its own.
module App {
  import opened Base
  import opened Text
  import opened Outline
  import opened Edits
  import opened View
  import Paste
  import Format
  import Opml

  // ----- State -----

  datatype Field = TextField | NoteField

  datatype Cursor =
    | Nowhere
    | Caret(id: nat, field: Field, pos: nat)
    | Range(anchor: nat, head: nat) // whole items, from one to the other

  datatype Snapshot = Snapshot(doc: Doc, cursor: Cursor, zoom: Option<nat>)

  // Which run of typing the last change belongs to, so that undo takes back a
  // run and not a single letter.
  datatype Group = NoGroup | Typing(id: nat, field: Field)

  datatype State = State(
    doc: Doc, cursor: Cursor, zoom: Option<nat>, hideDone: bool, query: string,
    past: seq<Snapshot>, future: seq<Snapshot>, group: Group)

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

  function RootRow(a: State): (r: Option<nat>)
    ensures r.Some? ==> r.value < |a.doc.items|
  {
    match a.zoom
    case None => None
    case Some(id) => var i := IndexOf(a.doc.items, id); if i < |a.doc.items| then Some(i) else None
  }

  function RegionOf(a: State): (r: Region)
    ensures r.lo <= r.hi <= |a.doc.items|
    ensures Valid(a.doc) ==> Fits(a.doc.items, r.hi, r.floor) && Fits(a.doc.items, r.lo, r.floor)
  {
    match RootRow(a)
    case None => Region(0, |a.doc.items|, 0)
    case Some(i) => Region(i + 1, End(a.doc.items, i), a.doc.items[i].depth + 1)
  }

  function OnScreenNow(a: State): (r: seq<nat>)
    ensures forall k :: 0 <= k < |r| ==> r[k] < |a.doc.items|
  {
    var g := RegionOf(a);
    var words := Words(a.query);
    OnScreenRowsSpec(a.doc.items, g.lo, g.hi, a.hideDone, words);
    var r := OnScreenRows(a.doc.items, g.lo, g.hi, a.hideDone, words);
    assert forall k :: 0 <= k < |r| ==> r[k] in r;
    // An item that is being edited stays while it does not match a search.
    if |words| == 0 || !a.cursor.Caret? then r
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

  datatype Row = Row(item: Item, level: nat, parent: bool)

  function Rows(a: State): seq<Row>
  {
    var g := RegionOf(a);
    var on := OnScreenNow(a);
    seq(|on|, k requires 0 <= k < |on| =>
      var x := a.doc.items[on[k]];
      Row(x, if x.depth >= g.floor then x.depth - g.floor else 0, HasChildren(a.doc.items, on[k])))
  }

  // The item that is zoomed into.
  function Title(a: State): Option<Item>
  {
    match RootRow(a) case None => None case Some(i) => Some(a.doc.items[i])
  }

  // The items above the one that is zoomed into, outermost first.
  function Crumbs(a: State): seq<Item>
    requires Good(a)
  {
    match RootRow(a)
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
    var a := if a.zoom.Some? && RootRow(a).None? then a.(zoom := None) else a;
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
    var a1 := if a.zoom.Some? && RootRow(a).None? then a.(zoom := None) else a;
    var r := Settle(a);
    var s := a.doc.items;
    var g := RegionOf(a1);
    assert RegionOf(r) == g && RootRow(r) == RootRow(a1);
    var words := Words(a1.query);
    var base := OnScreenRows(s, g.lo, g.hi, a1.hideDone, words);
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

  function Now(a: State): Snapshot { Snapshot(a.doc, a.cursor, a.zoom) }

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
              |r.past| > 0 && r.past[|r.past| - 1] == Now(a)
  {
    if doc == a.doc then a.(cursor := cursor)
    else if group.Typing? && group == a.group then a.(doc := doc, cursor := cursor, future := [])
    else a.(doc := doc, cursor := cursor, group := group, future := [], past := Remember(a.past, Now(a)))
  }

  function UndoLast(a: State): (r: State)
    requires Good(a)
    ensures Good(r)
  {
    if |a.past| == 0 then a
    else
      var x := a.past[|a.past| - 1];
      Settle(a.(doc := x.doc, cursor := x.cursor, zoom := x.zoom, group := NoGroup,
                past := a.past[..|a.past| - 1], future := a.future + [Now(a)]))
  }

  function RedoLast(a: State): (r: State)
    requires Good(a)
    ensures Good(r)
  {
    if |a.future| == 0 then a
    else
      var x := a.future[|a.future| - 1];
      Settle(a.(doc := x.doc, cursor := x.cursor, zoom := x.zoom, group := NoGroup,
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
    | AddLast
    | Paste(id: nat, a: nat, b: nat, own: string, html: string, plain: string)
    | Replace(items: seq<Item>)
    // Looking around.
    | ZoomTo(to: Option<nat>)
    | ZoomOut
    | Search(query: string)
    | ToggleHideDone
    | SetCursor(cursor: Cursor)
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
    else if IsEmpty(s, i) && x.depth > g.floor && (i + 1 == |s| || s[i + 1].depth < x.depth) then
      Commit(a, Edits.Outdent(d, i, End(s, i), g.floor), a.cursor, NoGroup)
    else if from >= |x.text| then
      if HasChildren(s, i) && (!x.collapsed || a.query != "") then
        Commit(a, AddRows(d, i + 1, [Blank(x.depth + 1)]), new_, NoGroup)
      else
        Commit(a, AddRows(d, End(s, i), [Blank(x.depth)]), new_, NoGroup)
    else
      var to' := if to < from then from else Clamp(to, |x.text|);
      Commit(a, Split(d, i, from, to'), Caret(x.id, TextField, 0), NoGroup)
  }

  function OnBackspace(a: State, i: nat): (r: State)
    requires Good(a) && i < |a.doc.items|
    ensures Good(r)
  {
    var s := a.doc.items;
    var on := OnScreenNow(a);
    if RootRow(a) == Some(i) || |s| == 1 then a
    else if IsEmpty(s, i) then
      Commit(a, Edits.Delete(a.doc, i, i + 1), Near(a, on, i), NoGroup)
    else
      match LastBelow(on, i)
      case Some(p) =>
        if p + 1 == i then Commit(a, Join(a.doc, i), EndOf(s, p), NoGroup) else a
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
        else if n == i + 1 then Commit(a, Join(a.doc, n), EndOf(s, i), NoGroup)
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
    var g := RegionOf(a);
    var s := a.doc.items;
    if g.hi > g.lo && s[g.hi - 1].depth == g.floor && IsEmpty(s, g.hi - 1) && !(a.hideDone && s[g.hi - 1].done) then
      a.(cursor := Caret(s[g.hi - 1].id, TextField, 0))
    else Commit(a, AddRows(a.doc, g.hi, [Blank(g.floor)]), Caret(a.doc.next, TextField, 0), NoGroup)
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
      Commit(a.(zoom := None), d, Nowhere, NoGroup)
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
    match RootRow(a)
    case None => a
    case Some(i) =>
      var up := Ancestors(a.doc.items, i);
      a.(zoom := if |up| == 0 then None else Some(a.doc.items[up[|up| - 1]].id),
         query := "", cursor := Caret(a.doc.items[i].id, TextField, 0))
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
      case Delete(_, _) =>
        var left := Edits.Delete(d, b, e);
        // An outline always has a line to type on.
        if |left.items| == 0 then Commit(a, AddRows(left, 0, [Blank(0)]), Caret(left.next, TextField, 0), NoGroup)
        else Commit(a, left, AfterDelete(a, b, e), NoGroup)
      case Duplicate(_, _) => Commit(a, Edits.Duplicate(d, b, e), Caret(d.next, TextField, 0), NoGroup)
      case ToggleDone(_, _) => Commit(a, SetDone(d, b, e, !AllDone(d.items, b, e)), a.cursor, NoGroup)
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
      case None => Nowhere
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
    case AddLast => OnAddLast(a)
    case Paste(id, from, to, own, html, plain) =>
      var i := IndexOf(s, id); if i < |s| then OnPaste(a, i, from, to, Paste.Parse(own, html, plain)) else a
    case Replace(items) => OnReplace(a, items)
    case ZoomTo(to) => a.(zoom := to, query := "", group := NoGroup)
    case ZoomOut => OnZoomOut(a).(group := NoGroup)
    case Search(q) => a.(query := q, group := NoGroup)
    case ToggleHideDone => a.(hideDone := !a.hideDone)
    case SetCursor(k) => a.(cursor := k)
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
         MoveNextTo, Join, Split, SetDone, PasteAt, OnScreenNow, Paste.Parse, IsValidRestore, Valid;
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
    State(Doc([Blank(0)], 1), Nowhere, None, false, "", [], [], NoGroup)
  }

  // The state for a saved outline, or None if the text is not one.
  function Load(file: string): (r: Option<State>)
    ensures r.Some? ==> Good(r.value)
  {
    match Opml.Read(file)
    case Bad(_) => None
    case Good(items) => Some(State(Doc(items, |items|), Nowhere, None, false, "", [], [], NoGroup))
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
      var blk := a.doc.items[b..e];
      BlockLoose(a.doc.items, b, e);
      var kept := if cut then blk else Copies(blk);
      ShiftLoose(kept, 0);
      var top := Shift(kept, 0);
      Some(Clip(Opml.Write(top), Paste.ToHtml(top), Paste.ToPlain(top)))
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
}
