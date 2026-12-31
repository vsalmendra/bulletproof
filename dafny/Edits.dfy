include "Outline.dfy"
include "Format.dfy"
include "Kinds.dfy"

// Every way to change an outline. Each operation returns a valid document, and
// the ones that only rearrange are proved to keep every item and its content.
module Edits {
  import opened Base
  import opened Text
  import opened Outline
  import Format
  import Kinds

  // `next` is an identifier that no item has used yet.
  datatype Doc = Doc(items: seq<Item>, next: nat)

  ghost predicate Valid(d: Doc)
  {
    WF(d.items) && Distinct(d.items) && Below(d.items, d.next) && Clean(d.items)
  }

  // ----- Changing one row -----

  function SetItem(d: Doc, i: nat, x: Item): (r: Doc)
    requires Valid(d) && i < |d.items|
    requires x.id == d.items[i].id && x.depth == d.items[i].depth && CleanItem(x)
    ensures Valid(r)
    ensures |r.items| == |d.items| && r.items[i] == x
    ensures forall k :: 0 <= k < |d.items| && k != i ==> r.items[k] == d.items[k]
  {
    d.(items := d.items[i := x])
  }

  function SetCollapsed(d: Doc, i: nat, v: bool): (r: Doc)
    requires Valid(d) && i < |d.items|
    ensures Valid(r) && |r.items| == |d.items|
    ensures forall k :: 0 <= k < |d.items| ==> r.items[k] == (if k == i then d.items[k].(collapsed := v) else d.items[k])
  {
    if d.items[i].collapsed == v then d else SetItem(d, i, d.items[i].(collapsed := v))
  }

  lemma SetCollapsedContents(d: Doc, i: nat, v: bool)
    requires Valid(d) && i < |d.items|
    ensures Contents(SetCollapsed(d, i, v).items) == Contents(d.items)
  {
    var f := (s: seq<Item>) => seq(|s|, i requires 0 <= i < |s| => Bare(s[i]));
    assert f(SetCollapsed(d, i, v).items) == f(d.items);
  }

  // Marks the items of a run (not the ones nested under them).
  function SetDone(d: Doc, b: nat, e: nat, v: bool): (r: Doc)
    requires Valid(d) && b < e <= |d.items|
    ensures Valid(r) && |r.items| == |d.items|
    ensures forall k :: 0 <= k < |d.items| ==> 
      r.items[k] == (if b <= k < e && d.items[k].depth == d.items[b].depth then d.items[k].(done := v) else d.items[k])
  {
    d.(items := seq(|d.items|, k requires 0 <= k < |d.items| =>
      if b <= k < e && d.items[k].depth == d.items[b].depth then d.items[k].(done := v) else d.items[k]))
  }

  predicate AllDone(s: seq<Item>, b: nat, e: nat)
    requires b < e <= |s|
  {
    forall k :: b <= k < e && s[k].depth == s[b].depth ==> s[k].done
  }

  // ----- Adding and removing rows -----

  function Renumber(blk: seq<Item>, next: nat): (r: seq<Item>)
    ensures |r| == |blk|
    ensures forall k :: 0 <= k < |blk| ==> r[k] == blk[k].(id := next + k)
    ensures Distinct(r)
  {
    seq(|blk|, k requires 0 <= k < |blk| => blk[k].(id := next + k))
  }

  function AddRows(d: Doc, q: nat, blk: seq<Item>): (r: Doc)
    requires Valid(d) && Clean(blk)
    requires |blk| > 0 && Loose(blk, blk[0].depth) && Fits(d.items, q, blk[0].depth)
    ensures Valid(r)
    ensures r.items == Insert(d.items, q, Renumber(blk, d.next))
  {
    var added := Renumber(blk, d.next);
    assert Ids(d.items) !! Ids(added);
    InsertDistinct(d.items, q, added);
    InsertWF(d.items, q, added, blk[0].depth);
    Doc(Insert(d.items, q, added), d.next + |blk|)
  }

  function Delete(d: Doc, b: nat, e: nat): (r: Doc)
    requires Valid(d) && Block(d.items, b, e)
    ensures Valid(r)
    ensures r.items == Remove(d.items, b, e)
  {
    RemoveWF(d.items, b, e);
    RemoveDistinct(d.items, b, e);
    d.(items := Remove(d.items, b, e))
  }

  // Puts a copy of a run right after it.
  function Duplicate(d: Doc, b: nat, e: nat): (r: Doc)
    requires Valid(d) && Block(d.items, b, e)
    ensures Valid(r)
    ensures r.items == Insert(d.items, e, Renumber(Copies(d.items[b..e]), d.next))
  {
    BlockLoose(d.items, b, e);
    AddRows(d, e, Copies(d.items[b..e]))
  }

  // ----- Moving -----

  // Takes the run out and puts it back at position q of what remains, with its
  // first item at depth dep.
  function Move(d: Doc, b: nat, e: nat, q: nat, dep: nat): (r: Doc)
    requires Valid(d) && Block(d.items, b, e)
    requires Fits(Remove(d.items, b, e), q, dep)
    ensures Valid(r)
    ensures r.items == Insert(Remove(d.items, b, e), q, Shift(d.items[b..e], dep))
    ensures |r.items| == |d.items| && r.next == d.next
  {
    var s := d.items;
    var blk := s[b..e];
    BlockLoose(s, b, e);
    ShiftLoose(blk, dep);
    RemoveWF(s, b, e);
    RemoveDistinct(s, b, e);
    var rest := Remove(s, b, e);
    var moved := Shift(blk, dep);
    assert Ids(moved) == Ids(blk) by {
      assert forall k :: 0 <= k < |blk| ==> moved[k].id == blk[k].id;
      forall x | x in Ids(blk) ensures x in Ids(moved) {
        var k :| 0 <= k < |blk| && blk[k].id == x;
        assert moved[k].id == x;
      }
    }
    InsertDistinct(rest, q, moved);
    InsertWF(rest, q, moved, dep);
    assert Clean(moved) by {
      forall k | 0 <= k < |moved| ensures CleanItem(moved[k]) { assert CleanItem(s[b + k]); }
    }
    InsertClean(rest, q, moved);
    d.(items := Insert(rest, q, moved))
  }

  // Moving loses nothing and duplicates nothing.
  lemma MoveKeepsContents(d: Doc, b: nat, e: nat, q: nat, dep: nat)
    requires Valid(d) && Block(d.items, b, e) && Fits(Remove(d.items, b, e), q, dep)
    ensures Contents(Move(d, b, e, q, dep).items) == Contents(d.items)
  {
    var s := d.items;
    ShiftContents(s[b..e], dep);
    InsertContents(Remove(s, b, e), q, Shift(s[b..e], dep));
    InsertContents(Remove(s, b, e), b, s[b..e]);
    RemoveInsert(s, b, e);
  }

  // Moving a run does not change how the other items are nested in each other.
  lemma MoveKeepsOthers(d: Doc, b: nat, e: nat, q: nat, dep: nat, i: nat, j: nat)
    requires Valid(d) && Block(d.items, b, e) && Fits(Remove(d.items, b, e), q, dep)
    requires i < |d.items| - (e - b) && j < |d.items| - (e - b)
    ensures var n := e - b;
            Within(Move(d, b, e, q, dep).items, After(q, n, i), After(q, n, j)) <==>
            Within(d.items, After(b, n, i), After(b, n, j))
  {
    var s := d.items;
    BlockLoose(s, b, e);
    ShiftLoose(s[b..e], dep);
    RemoveKeepsNesting(s, b, e, i, j);
    InsertKeepsNesting(Remove(s, b, e), q, Shift(s[b..e], dep), dep, i, j);
  }

  // Moving a run does not change how its own items are nested in each other.
  lemma MoveKeepsInside(d: Doc, b: nat, e: nat, q: nat, dep: nat, i: nat, j: nat)
    requires Valid(d) && Block(d.items, b, e) && Fits(Remove(d.items, b, e), q, dep)
    requires i < e - b && j < e - b
    ensures Within(Move(d, b, e, q, dep).items, q + i, q + j) <==> Within(d.items, b + i, b + j)
  {
    var s := d.items;
    BlockLoose(s, b, e);
    ShiftLoose(s[b..e], dep);
    ShiftKeepsNesting(s[b..e], dep, i, j);
    InsertKeepsBlock(Remove(s, b, e), q, Shift(s[b..e], dep), dep, i, j);
    InsertKeepsBlock(Remove(s, b, e), b, s[b..e], s[b].depth, i, j);
    RemoveInsert(s, b, e);
  }

  // The closest earlier sibling that is on screen.
  function PrevSibling(s: seq<Item>, b: nat, hideDone: bool): (r: Option<nat>)
    requires WF(s) && b < |s|
    ensures r.Some? ==> r.value < b && s[r.value].depth == s[b].depth
    ensures r.Some? ==> !(hideDone && s[r.value].done)
    ensures r.Some? ==> forall k :: r.value <= k < b ==> s[k].depth >= s[b].depth
    decreases b
  {
    if b == 0 || s[b - 1].depth < s[b].depth then None
    else
      var p := PrevAt(s, b - 1, s[b].depth);
      if hideDone && s[p].done then PrevSibling(s, p, hideDone) else Some(p)
  }

  // The closest later sibling, starting the search at row e, that is on screen.
  function NextSibling(s: seq<Item>, e: nat, dep: nat, hideDone: bool): (r: Option<nat>)
    requires e <= |s|
    requires e < |s| ==> s[e].depth <= dep
    ensures r.Some? ==> e <= r.value < |s| && s[r.value].depth == dep
    ensures r.Some? ==> !(hideDone && s[r.value].done)
    ensures r.Some? ==> forall k :: e <= k <= r.value ==> s[k].depth >= dep
    decreases |s| - e
  {
    if e == |s| || s[e].depth < dep then None
    else if hideDone && s[e].done then NextSibling(s, End(s, e), dep, hideDone)
    else Some(e)
  }

  // Tab: the run becomes the last children of the item above it.
  function Indent(d: Doc, b: nat, e: nat, hideDone: bool): (r: Doc)
    requires Valid(d) && Block(d.items, b, e)
    ensures Valid(r)
    ensures PrevSibling(d.items, b, hideDone).None? ==> r == d
  {
    match PrevSibling(d.items, b, hideDone)
    case None => d
    case Some(p) =>
      var d1 := SetCollapsed(d, p, false);
      Move(d1, b, e, End(d1.items, p), d.items[b].depth + 1)
  }

  // Shift+Tab: the run becomes siblings that follow its former parent. `floor`
  // is the smallest depth that is on screen.
  function Outdent(d: Doc, b: nat, e: nat, floor: nat): (r: Doc)
    requires Valid(d) && Block(d.items, b, e)
    ensures Valid(r)
    ensures d.items[b].depth <= floor ==> r == d
  {
    var dep := d.items[b].depth;
    if dep <= floor then d
    else
      var p := Parent(d.items, b);
      assert Within(d.items, p, e - 1);
      Move(d, b, e, End(d.items, p) - (e - b), dep - 1)
  }

  function MoveUp(d: Doc, b: nat, e: nat, hideDone: bool): (r: Doc)
    requires Valid(d) && Block(d.items, b, e)
    ensures Valid(r)
  {
    match PrevSibling(d.items, b, hideDone)
    case None => d
    case Some(p) => Move(d, b, e, p, d.items[b].depth)
  }

  function MoveDown(d: Doc, b: nat, e: nat, hideDone: bool): (r: Doc)
    requires Valid(d) && Block(d.items, b, e)
    ensures Valid(r)
  {
    match NextSibling(d.items, e, d.items[b].depth, hideDone)
    case None => d
    case Some(n) => Move(d, b, e, End(d.items, n) - (e - b), d.items[b].depth)
  }

  datatype Place = Before | Following | Inside | Last

  // Drag and drop: next to row t, or as its first or its last child.
  function MoveNextTo(d: Doc, b: nat, e: nat, t: nat, place: Place): (r: Doc)
    requires Valid(d) && Block(d.items, b, e) && t < |d.items|
    ensures Valid(r)
    ensures b <= t < e ==> r == d
  {
    if b <= t < e then d
    else
      var d1 := if place.Inside? || place.Last? then SetCollapsed(d, t, false) else d;
      var rest := Remove(d1.items, b, e);
      RemoveWF(d1.items, b, e);
      var t' := if t < b then t else t - (e - b);
      match place
      case Before => Move(d1, b, e, t', rest[t'].depth)
      case Following => Move(d1, b, e, End(rest, t'), rest[t'].depth)
      case Inside => Move(d1, b, e, t' + 1, rest[t'].depth + 1)
      case Last => Move(d1, b, e, End(rest, t'), rest[t'].depth + 1)
  }

  // Each of the five ways to move keeps everything the person wrote.
  lemma IndentKeepsContents(d: Doc, b: nat, e: nat, hideDone: bool)
    requires Valid(d) && Block(d.items, b, e)
    ensures Contents(Indent(d, b, e, hideDone).items) == Contents(d.items)
  {
    var prev := PrevSibling(d.items, b, hideDone);
    if prev.Some? {
      var d1 := SetCollapsed(d, prev.value, false);
      SetCollapsedContents(d, prev.value, false);
      MoveKeepsContents(d1, b, e, End(d1.items, prev.value), d.items[b].depth + 1);
    }
  }

  lemma OutdentKeepsContents(d: Doc, b: nat, e: nat, floor: nat)
    requires Valid(d) && Block(d.items, b, e)
    ensures Contents(Outdent(d, b, e, floor).items) == Contents(d.items)
  {
    var dep := d.items[b].depth;
    if dep > floor {
      var p := Parent(d.items, b);
      assert Within(d.items, p, e - 1);
      MoveKeepsContents(d, b, e, End(d.items, p) - (e - b), dep - 1);
    }
  }

  lemma MoveUpKeepsContents(d: Doc, b: nat, e: nat, hideDone: bool)
    requires Valid(d) && Block(d.items, b, e)
    ensures Contents(MoveUp(d, b, e, hideDone).items) == Contents(d.items)
  {
    var prev := PrevSibling(d.items, b, hideDone);
    if prev.Some? { MoveKeepsContents(d, b, e, prev.value, d.items[b].depth); }
  }

  lemma MoveDownKeepsContents(d: Doc, b: nat, e: nat, hideDone: bool)
    requires Valid(d) && Block(d.items, b, e)
    ensures Contents(MoveDown(d, b, e, hideDone).items) == Contents(d.items)
  {
    var n := NextSibling(d.items, e, d.items[b].depth, hideDone);
    if n.Some? { MoveKeepsContents(d, b, e, End(d.items, n.value) - (e - b), d.items[b].depth); }
  }

  lemma MoveNextToKeepsContents(d: Doc, b: nat, e: nat, t: nat, place: Place)
    requires Valid(d) && Block(d.items, b, e) && t < |d.items|
    ensures Contents(MoveNextTo(d, b, e, t, place).items) == Contents(d.items)
  {
    if b <= t < e { return; }
    var d1 := if place.Inside? || place.Last? then SetCollapsed(d, t, false) else d;
    SetCollapsedContents(d, t, false);
    var rest := Remove(d1.items, b, e);
    RemoveWF(d1.items, b, e);
    var t' := if t < b then t else t - (e - b);
    match place
    case Before => MoveKeepsContents(d1, b, e, t', rest[t'].depth);
    case Following => MoveKeepsContents(d1, b, e, End(rest, t'), rest[t'].depth);
    case Inside => MoveKeepsContents(d1, b, e, t' + 1, rest[t'].depth + 1);
    case Last => MoveKeepsContents(d1, b, e, End(rest, t'), rest[t'].depth + 1);
  }

  // After Tab, the item is nested under the sibling that was above it.
  lemma IndentNests(d: Doc, b: nat, e: nat, hideDone: bool)
    requires Valid(d) && Block(d.items, b, e)
    requires PrevSibling(d.items, b, hideDone).Some?
    ensures var p := PrevSibling(d.items, b, hideDone).value;
            var r := Indent(d, b, e, hideDone).items;
            var q := End(d.items, p);
            q < |r| && r[q].id == d.items[b].id && r[p].id == d.items[p].id
            && r[q].depth == r[p].depth + 1 && Within(r, p, q)
  {
    var p := PrevSibling(d.items, b, hideDone).value;
    var d1 := SetCollapsed(d, p, false);
    var q := End(d.items, p);
    assert End(d1.items, p) == q by {
      assert forall j :: p <= j < |d.items| ==> (Within(d.items, p, j) <==> Within(d1.items, p, j));
      var q1 := End(d1.items, p);
      if q1 < q { assert Within(d.items, p, q1); assert Within(d1.items, p, q1); }
      if q < q1 { assert Within(d1.items, p, q); assert Within(d.items, p, q); }
    }
    var r := Indent(d, b, e, hideDone).items;
    assert forall k :: 0 <= k < q ==> r[k] == d1.items[k];
  }

  // ----- Splitting and joining -----

  // Enter inside a text: what is before the cursor becomes a new item above,
  // and the rest keeps the note and everything nested under it.
  function Split(d: Doc, i: nat, a: nat, b: nat): (r: Doc)
    requires Valid(d) && i < |d.items| && a <= b <= |d.items[i].text|
    ensures Valid(r)
    ensures |r.items| == |d.items| + 1
    ensures r.items[i].text == d.items[i].text[..a] && r.items[i + 1].text == d.items[i].text[b..]
    ensures r.items[i + 1] == d.items[i].(text := d.items[i].text[b..], meta := r.items[i + 1].meta)
    ensures Format.MarksOf(d.items[i]) == [] ==> r.items[i + 1].meta == Format.WithMarks(d.items[i], []).meta
  {
    var x := d.items[i];
    var m := Format.MarksOf(x);
    var kind := if a > 0 || Kinds.Next(Kinds.KindOf(x)) != "" then Kinds.KindOf(x) else "";
    var above := Format.WithMarks(Kinds.WithKind(Item(0, x.depth, x.text[..a], "", x.done, false, []), kind), Format.Cut(m, 0, a));
    var below := Format.WithMarks(x.(text := x.text[b..]), Format.Cut(m, b, |x.text|));
    var d1 := SetItem(d, i, below);
    AddRows(d1, i, [above])
  }

  function JoinNotes(a: string, b: string): (r: string)
    requires CleanNote(a) && CleanNote(b)
    ensures CleanNote(r)
  {
    if a == "" then b else if b == "" then a else a + "\n" + b
  }

  // Backspace at the start of a text: joins row i with the row right above it.
  // Items nested under i become nested under the joined item.
  function Join(d: Doc, i: nat): (r: Doc)
    requires Valid(d) && 0 < i < |d.items|
    ensures Valid(r)
    ensures |r.items| == |d.items| - 1
    ensures r.items[i - 1].id == d.items[i - 1].id
    ensures r.items[i - 1].text == d.items[i - 1].text + d.items[i].text
    ensures forall k :: 0 <= k < i - 1 ==> r.items[k] == d.items[k]
    ensures forall k :: i <= k < |r.items| ==> Bare(r.items[k]) == Bare(d.items[k + 1])
  {
    var s := d.items;
    var x := s[i];
    var p := s[i - 1];
    var e := End(s, i);
    var joined := Format.WithMarks(
      p.(text := p.text + x.text, note := JoinNotes(p.note, x.note), collapsed := x.collapsed && e > i + 1,
         meta := JoinMeta(p.meta, x.meta)),
      Format.Joined(Format.MarksOf(p), |p.text|, Format.MarksOf(x)));
    var d1 := SetItem(d, i - 1, joined);
    var d2 := Delete(d1, i, e);
    if e == i + 1 then d2
    else
      var kids := s[i + 1..e];
      assert Loose(kids, x.depth + 1);
      ShiftLoose(kids, p.depth + 1);
      var moved := Shift(kids, p.depth + 1);
      InsertWF(d2.items, i, moved, p.depth + 1);
      RemoveDistinct(d1.items, i, e);
      assert Ids(moved) <= Ids(d1.items[i..e]) by {
        assert forall k :: 0 <= k < |moved| ==> moved[k].id == d1.items[i..e][k + 1].id;
      }
      assert Distinct(moved);
      InsertDistinct(d2.items, i, moved);
      d2.(items := Insert(d2.items, i, moved))
  }
}
