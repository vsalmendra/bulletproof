include "Outline.dfy"

// Which rows are on screen.
module View {
  import opened Base
  import opened Text
  import opened Outline

  // A row that hides what is nested under it.
  predicate Stops(x: Item, hideDone: bool, fold: bool)
  {
    (hideDone && x.done) || (fold && x.collapsed)
  }

  // Row j is not inside a folded or hidden item, and is not itself hidden.
  // Only items from `lo` on count, so zooming into a folded item opens it.
  ghost predicate Open(s: seq<Item>, lo: nat, hideDone: bool, fold: bool, j: int)
  {
    0 <= j < |s| && !(hideDone && s[j].done) &&
    forall i :: lo <= i < j && Within(s, i, j) ==> !Stops(s[i], hideDone, fold)
  }

  // During a search, a row is on screen when it matches or leads to a match.
  ghost predicate Leads(s: seq<Item>, lo: nat, hi: nat, hideDone: bool, words: seq<string>, j: int)
  {
    exists m :: j <= m < hi && Within(s, j, m) && Hit(s, lo, hideDone, words, m)
  }

  ghost predicate Hit(s: seq<Item>, lo: nat, hideDone: bool, words: seq<string>, m: int)
  {
    0 <= m < |s| && Open(s, lo, hideDone, false, m) && Matches(s[m].text, s[m].note, words)
  }

  ghost predicate OnScreen(s: seq<Item>, lo: nat, hi: nat, hideDone: bool, words: seq<string>, j: int)
  {
    if |words| == 0 then Open(s, lo, hideDone, true, j) else Leads(s, lo, hi, hideDone, words, j)
  }

  method OpenRows(s: seq<Item>, lo: nat, hi: nat, hideDone: bool, fold: bool) returns (v: array<bool>)
    requires lo <= hi <= |s|
    ensures fresh(v) && v.Length == hi - lo
    ensures forall j :: lo <= j < hi ==> (v[j - lo] <==> Open(s, lo, hideDone, fold, j))
  {
    v := new bool[hi - lo](_ => false);
    // The outermost hiding item that row j could still be inside of.
    var skip: Option<nat> := None;
    ghost var w: nat := 0;
    var j := lo;
    while j < hi
      invariant lo <= j <= hi
      invariant forall k :: lo <= k < j ==> (v[k - lo] <==> Open(s, lo, hideDone, fold, k))
      invariant forall k :: j - lo <= k < v.Length ==> !v[k]
      invariant forall i :: lo <= i < j && Within(s, i, j - 1) && Stops(s[i], hideDone, fold) ==>
                  skip.Some? && s[i].depth >= skip.value
      invariant skip.Some? ==> lo <= w < j && Within(s, w, j - 1) && Stops(s[w], hideDone, fold) && s[w].depth == skip.value
    {
      if skip.Some? && s[j].depth > skip.value {
        assert Within(s, w, j);
        assert !Open(s, lo, hideDone, fold, j);
        forall i | lo <= i < j + 1 && Within(s, i, j) && Stops(s[i], hideDone, fold)
          ensures s[i].depth >= skip.value
        {
          if i < j { assert Within(s, i, j - 1); }
        }
      } else {
        forall i | lo <= i < j && Within(s, i, j) ensures !Stops(s[i], hideDone, fold) {
          assert Within(s, i, j - 1);
        }
        v[j - lo] := !(hideDone && s[j].done);
        assert v[j - lo] <==> Open(s, lo, hideDone, fold, j);
        if Stops(s[j], hideDone, fold) {
          skip := Some(s[j].depth);
          w := j;
        } else {
          skip := None;
        }
        forall i | lo <= i < j && Within(s, i, j) && Stops(s[i], hideDone, fold)
          ensures false
        {
          assert Within(s, i, j - 1);
        }
      }
      j := j + 1;
    }
  }

  method LeadingRows(s: seq<Item>, lo: nat, hi: nat, hideDone: bool, words: seq<string>) returns (v: array<bool>)
    requires lo <= hi <= |s|
    ensures fresh(v) && v.Length == hi - lo
    ensures forall j :: lo <= j < hi ==> (v[j - lo] <==> Leads(s, lo, hi, hideDone, words, j))
  {
    var o := OpenRows(s, lo, hi, hideDone, false);
    v := new bool[hi - lo](_ => false);
    // Rows above j lead to a match below exactly if they are shallower than
    // `near`.
    var near: Option<nat> := None;
    var j := hi;
    while j > lo
      invariant lo <= j <= hi
      invariant forall k :: lo <= k < hi ==> (o[k - lo] <==> Open(s, lo, hideDone, false, k))
      invariant forall k :: j <= k < hi ==> (v[k - lo] <==> Leads(s, lo, hi, hideDone, words, k))
      invariant forall k :: 0 <= k < j - lo ==> !v[k]
      invariant forall m :: j <= m < hi && Hit(s, lo, hideDone, words, m) ==>
                  near.Some? && exists k :: j <= k <= m && s[k].depth <= near.value
      invariant near.Some? ==> exists m ::
                  j <= m < hi && Hit(s, lo, hideDone, words, m) && (forall k :: j <= k <= m ==> s[k].depth >= near.value)
    {
      j := j - 1;
      var hit := o[j - lo] && Matches(s[j].text, s[j].note, words);
      assert hit <==> Hit(s, lo, hideDone, words, j);
      ghost var old_ := near;
      if hit {
        assert Within(s, j, j);
        v[j - lo] := true;
      } else if near.Some? && near.value > s[j].depth {
        ghost var m :| j + 1 <= m < hi && Hit(s, lo, hideDone, words, m)
                  && forall k :: j + 1 <= k <= m ==> s[k].depth >= near.value;
        assert Within(s, j, m);
        v[j - lo] := true;
      } else {
        forall m | j <= m < hi && Within(s, j, m) && Hit(s, lo, hideDone, words, m) ensures false {
          assert m > j;
          var k :| j + 1 <= k <= m && s[k].depth <= near.value;
        }
      }
      assert v[j - lo] <==> Leads(s, lo, hi, hideDone, words, j);
      if hit || (near.Some? && near.value > s[j].depth) {
        near := Some(s[j].depth);
        forall m | j <= m < hi && Hit(s, lo, hideDone, words, m)
          ensures exists k :: j <= k <= m && s[k].depth <= near.value
        {
          assert s[j].depth <= near.value;
        }
        if hit { assert forall k :: j <= k <= j ==> s[k].depth >= near.value; }
        else {
          ghost var m :| j + 1 <= m < hi && Hit(s, lo, hideDone, words, m)
                  && forall k :: j + 1 <= k <= m ==> s[k].depth >= old_.value;
          assert forall k :: j <= k <= m ==> s[k].depth >= near.value;
        }
      }
    }
  }

  // The rows on screen among the rows from lo up to n.
  ghost function Collect(s: seq<Item>, lo: nat, hi: nat, hideDone: bool, words: seq<string>, n: nat): seq<nat>
    requires lo <= n <= hi <= |s|
    decreases n
  {
    if n == lo then []
    else Collect(s, lo, hi, hideDone, words, n - 1) + (if OnScreen(s, lo, hi, hideDone, words, n - 1) then [n - 1] else [])
  }

  // The rows on screen, from top to bottom.
  function OnScreenRows(s: seq<Item>, lo: nat, hi: nat, hideDone: bool, words: seq<string>): (r: seq<nat>)
    requires lo <= hi <= |s|
  {
    Collect(s, lo, hi, hideDone, words, hi)
  } by method {
    var v: array<bool>;
    if |words| == 0 { v := OpenRows(s, lo, hi, hideDone, true); }
    else { v := LeadingRows(s, lo, hi, hideDone, words); }
    var out: Stack<nat> := Empty;
    var j := lo;
    while j < hi
      invariant lo <= j <= hi
      invariant forall k :: lo <= k < hi ==> (v[k - lo] <==> OnScreen(s, lo, hi, hideDone, words, k))
      invariant out.Seq() == Collect(s, lo, hi, hideDone, words, j)
    {
      if v[j - lo] { out := Push(out, j); }
      j := j + 1;
    }
    return out.Seq();
  }

  lemma CollectSpec(s: seq<Item>, lo: nat, hi: nat, hideDone: bool, words: seq<string>, n: nat)
    requires lo <= n <= hi <= |s|
    ensures var r := Collect(s, lo, hi, hideDone, words, n);
            (forall j :: j in r <==> lo <= j < n && OnScreen(s, lo, hi, hideDone, words, j)) &&
            (forall a, b :: 0 <= a < b < |r| ==> r[a] < r[b])
    decreases n
  {
    if n > lo {
      CollectSpec(s, lo, hi, hideDone, words, n - 1);
      var p := Collect(s, lo, hi, hideDone, words, n - 1);
      assert forall a :: 0 <= a < |p| ==> p[a] in p;
    }
  }

  // The list holds exactly the rows that should be on screen, in order.
  lemma OnScreenRowsSpec(s: seq<Item>, lo: nat, hi: nat, hideDone: bool, words: seq<string>)
    requires lo <= hi <= |s|
    ensures var r := OnScreenRows(s, lo, hi, hideDone, words);
            (forall j :: j in r <==> lo <= j < hi && OnScreen(s, lo, hi, hideDone, words, j)) &&
            (forall a, b :: 0 <= a < b < |r| ==> r[a] < r[b])
  {
    CollectSpec(s, lo, hi, hideDone, words, hi);
  }

  predicate HasChildren(s: seq<Item>, i: nat)
    requires i < |s|
  {
    i + 1 < |s| && s[i + 1].depth > s[i].depth
  }
}
