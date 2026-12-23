include "Outline.dfy"

// Why rows with depths are a faithful way to store an outline: they are the
// same thing as trees. Nothing here runs in the application.
module Tree {
  import opened Base
  import opened Outline

  datatype Tree = Node(item: Item, kids: seq<Tree>)

  // Writes a list of trees as rows, starting at depth d.
  ghost function Rows(f: seq<Tree>, d: nat): seq<Item>
  {
    if |f| == 0 then []
    else [f[0].item.(depth := d)] + Rows(f[0].kids, d + 1) + Rows(f[1..], d)
  }

  ghost predicate Forest(s: seq<Item>, d: nat) { |s| == 0 || Loose(s, d) }

  // Reads rows back as trees.
  ghost function Trees(s: seq<Item>, d: nat): seq<Tree>
    requires Forest(s, d)
    decreases |s|
  {
    if |s| == 0 then []
    else
      var e := NextAt(s, 1, d);
      [Node(s[0], Trees(s[1..e], d + 1))] + Trees(s[e..], d)
  }

  lemma ValidIsForest(s: seq<Item>)
    ensures WF(s) <==> Forest(s, 0)
  {}

  // Every list of trees gives valid rows.
  lemma RowsValid(f: seq<Tree>, d: nat)
    ensures Forest(Rows(f, d), d)
  {
    if |f| > 0 {
      RowsValid(f[0].kids, d + 1);
      RowsValid(f[1..], d);
      var a := [f[0].item.(depth := d)] + Rows(f[0].kids, d + 1);
      var b := Rows(f[1..], d);
      assert Loose(a, d);
      var r := a + b;
      assert r == Rows(f, d);
      forall k | 0 < k < |r| ensures r[k].depth <= r[k - 1].depth + 1 {
        if k < |a| { assert r[k] == a[k] && r[k - 1] == a[k - 1]; }
        else if k == |a| { assert r[k] == b[0]; }
        else { assert r[k] == b[k - |a|] && r[k - 1] == b[k - 1 - |a|]; }
      }
      forall k | 0 <= k < |r| ensures r[k].depth >= d {
        if k < |a| { assert r[k] == a[k]; } else { assert r[k] == b[k - |a|]; }
      }
    }
  }

  // Valid rows, read as trees and written again, are unchanged. So every
  // valid list of rows is the picture of some list of trees.
  lemma RowsOfTrees(s: seq<Item>, d: nat)
    requires Forest(s, d)
    ensures Rows(Trees(s, d), d) == s
    decreases |s|
  {
    if |s| > 0 {
      var e := NextAt(s, 1, d);
      RowsOfTrees(s[1..e], d + 1);
      RowsOfTrees(s[e..], d);
      var t := Trees(s, d);
      assert t[1..] == Trees(s[e..], d);
      assert s == [s[0]] + s[1..e] + s[e..];
    }
  }

  // Different trees never give the same rows (the depth stored inside a tree's
  // item is not part of the tree, so it is compared at the depth it is at).
  ghost predicate Placed(f: seq<Tree>, d: nat)
  {
    |f| > 0 ==> f[0].item.depth == d && Placed(f[0].kids, d + 1) && Placed(f[1..], d)
  }

  lemma TreesOfRows(f: seq<Tree>, d: nat)
    requires Placed(f, d)
    ensures Forest(Rows(f, d), d)
    ensures Trees(Rows(f, d), d) == f
  {
    RowsValid(f, d);
    if |f| > 0 {
      var s := Rows(f, d);
      var kids := Rows(f[0].kids, d + 1);
      var more := Rows(f[1..], d);
      RowsValid(f[0].kids, d + 1);
      RowsValid(f[1..], d);
      assert s == [f[0].item] + kids + more;
      var e := NextAt(s, 1, d);
      assert e == 1 + |kids| by {
        if e < 1 + |kids| { assert s[e] == kids[e - 1]; }
        if e > 1 + |kids| { assert s[1 + |kids|] == more[0]; }
      }
      assert s[1..e] == kids && s[e..] == more;
      TreesOfRows(f[0].kids, d + 1);
      TreesOfRows(f[1..], d);
      assert f == [f[0]] + f[1..];
    }
  }
}
