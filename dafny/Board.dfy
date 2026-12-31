include "Outline.dfy"

// An item whose page is a board: the items under it are the columns, and the
// items under those are the cards. It stays an ordinary part of the outline.
module Board {
  import opened Base
  import opened Text
  import opened Outline

  function ViewKey(): string { "view" }

  predicate IsBoard(x: Item) { Get(x.meta, ViewKey()) == Some("board") }

  function WithBoard(x: Item, on: bool): (r: Item)
    requires CleanItem(x)
    ensures CleanItem(r) && IsBoard(r) == on
    ensures r == x.(meta := r.meta) && forall j :: j != ViewKey() ==> Get(r.meta, j) == Get(x.meta, j)
  {
    assert Key(ViewKey());
    if on then x.(meta := Put(x.meta, ViewKey(), "board")) else x.(meta := Drop(x.meta, ViewKey()))
  }

  // `levels` says how deep each row of the page is. A column starts at a row of
  // level 0, and what is above the first one belongs to the first column.
  predicate Starts(levels: seq<nat>, c: nat) requires c < |levels| { c == 0 || levels[c] == 0 }

  // The row that starts the column that row i is in.
  function ColumnOf(levels: seq<nat>, i: nat): (c: nat)
    requires i < |levels|
    ensures c <= i && Starts(levels, c)
    ensures forall k :: c < k <= i ==> !Starts(levels, k)
  {
    if Starts(levels, i) then i else ColumnOf(levels, i - 1)
  }

  // The first column that starts at row i or below it.
  function ColumnFrom(levels: seq<nat>, i: nat): (r: Option<nat>)
    requires i <= |levels|
    ensures r.Some? ==> i <= r.value < |levels| && Starts(levels, r.value) && forall k :: i <= k < r.value ==> !Starts(levels, k)
    ensures r.None? ==> forall k :: i <= k < |levels| ==> !Starts(levels, k)
    decreases |levels| - i
  {
    if i == |levels| then None else if Starts(levels, i) then Some(i) else ColumnFrom(levels, i + 1)
  }

  // The column to the left or to the right of the one that row i is in.
  function Beside(levels: seq<nat>, i: nat, right: bool): (r: Option<nat>)
    requires i < |levels|
    ensures r.Some? ==> r.value < |levels| && Starts(levels, r.value) && ColumnOf(levels, r.value) != ColumnOf(levels, i)
    ensures r.Some? && right ==> i < r.value
    ensures r.Some? && !right ==> r.value < ColumnOf(levels, i)
  {
    var c := ColumnOf(levels, i);
    if right then ColumnFrom(levels, i + 1) else if c == 0 then None else Some(ColumnOf(levels, c - 1))
  }

  // Going there and back ends in the column where one started.
  lemma ThereAndBack(levels: seq<nat>, i: nat, right: bool)
    requires i < |levels| && Beside(levels, i, right).Some?
    ensures Beside(levels, Beside(levels, i, right).value, !right) == Some(ColumnOf(levels, i))
  {
    var c := ColumnOf(levels, i);
    var d := Beside(levels, i, right).value;
    assert ColumnOf(levels, d) == d;
    if right {
      var b := ColumnOf(levels, d - 1);
      assert !(b < c); assert !(c < b);
    } else {
      var n := ColumnFrom(levels, d + 1);
      assert n.Some?; assert !(n.value < c); assert !(c < n.value);
    }
  }
}
