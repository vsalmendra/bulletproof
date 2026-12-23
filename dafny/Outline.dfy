include "Text.dfy"

// The outline itself.
//
// An outline is stored as its rows from top to bottom, each with a depth. This
// is the same information as a tree (Tree.dfy proves that), and it makes every
// operation a cut and paste on a sequence.
module Outline {
  import opened Base
  import opened Text

  // `meta` holds key-value pairs for features that are not part of the outline
  // itself. The outline carries them along without knowing what they mean.
  datatype Item = Item(id: nat, depth: nat, text: string, note: string, done: bool, collapsed: bool, meta: Meta)

  // ----- Metadata -----

  datatype Pair = Pair(key: string, value: string)
  type Meta = seq<Pair>

  predicate KeyChar(c: char) { 'a' <= c <= 'z' || 'A' <= c <= 'Z' || '0' <= c <= '9' || c == '-' }
  predicate Key(k: string) { |k| > 0 && forall i :: 0 <= i < |k| ==> KeyChar(k[i]) }
  ghost predicate CleanMeta(m: Meta) { forall i :: 0 <= i < |m| ==> Key(m[i].key) && CleanNote(m[i].value) }

  // The value stored under a key.
  function Get(m: Meta, k: string): (r: Option<string>)
    ensures r.Some? && CleanMeta(m) ==> CleanNote(r.value)
  {
    if |m| == 0 then None else if m[0].key == k then Some(m[0].value) else Get(m[1..], k)
  }

  function Drop(m: Meta, k: string): (r: Meta)
    ensures CleanMeta(m) ==> CleanMeta(r)
    ensures Get(r, k) == None
    ensures forall j :: j != k ==> Get(r, j) == Get(m, j)
    ensures |r| <= |m|
  {
    if |m| == 0 then []
    else if m[0].key == k then Drop(m[1..], k)
    else
      var r := [m[0]] + Drop(m[1..], k);
      assert r[1..] == Drop(m[1..], k);
      r
  }

  function Put(m: Meta, k: string, v: string): (r: Meta)
    ensures CleanMeta(m) && Key(k) && CleanNote(v) ==> CleanMeta(r)
    ensures Get(r, k) == Some(v)
    ensures forall j :: j != k ==> Get(r, j) == Get(m, j)
  {
    var r := [Pair(k, v)] + Drop(m, k);
    assert r[1..] == Drop(m, k);
    r
  }

  // What a copy of an item takes over. Keys that start with "own-" describe
  // one item only, such as the time spent on it.
  function Copied(m: Meta): (r: Meta)
    ensures CleanMeta(m) ==> CleanMeta(r)
  {
    if |m| == 0 then []
    else (if StartsAt(m[0].key, 0, "own-") then [] else [m[0]]) + Copied(m[1..])
  }

  // Everything in a, and what b has under other keys.
  function JoinMeta(a: Meta, b: Meta): (r: Meta)
    ensures CleanMeta(a) && CleanMeta(b) ==> CleanMeta(r)
    decreases |b|
  {
    if |b| == 0 then a
    else JoinMeta(if Get(a, b[0].key).None? then a + [b[0]] else a, b[1..])
  }

  // ----- What a valid outline is -----

  // The first row is at the top level, and no row is more than one level
  // deeper than the row above it.
  ghost predicate WF(s: seq<Item>)
  {
    (|s| > 0 ==> s[0].depth == 0) &&
    forall i :: 0 < i < |s| ==> s[i].depth <= s[i - 1].depth + 1
  }

  ghost predicate Distinct(s: seq<Item>)
  {
    forall i, j :: 0 <= i < j < |s| ==> s[i].id != s[j].id
  }

  ghost predicate Below(s: seq<Item>, next: nat)
  {
    forall i :: 0 <= i < |s| ==> s[i].id < next
  }

  ghost predicate CleanItem(x: Item) { CleanText(x.text) && CleanNote(x.note) && CleanMeta(x.meta) }
  ghost predicate Clean(s: seq<Item>) { forall i :: 0 <= i < |s| ==> CleanItem(s[i]) }

  // Row j is row i or is nested somewhere under it.
  ghost predicate Within(s: seq<Item>, i: int, j: int)
  {
    0 <= i <= j < |s| && forall k :: i < k <= j ==> s[k].depth > s[i].depth
  }

  // A run of sibling items together with everything nested under them.
  ghost predicate Block(s: seq<Item>, b: int, e: int)
  {
    0 <= b < e <= |s| &&
    (forall k :: b <= k < e ==> s[k].depth >= s[b].depth) &&
    (e < |s| ==> s[e].depth <= s[b].depth)
  }

  // Rows that can be placed somewhere at depth d.
  ghost predicate Loose(blk: seq<Item>, d: nat)
  {
    |blk| > 0 && blk[0].depth == d &&
    (forall k :: 0 <= k < |blk| ==> blk[k].depth >= d) &&
    (forall k :: 0 < k < |blk| ==> blk[k].depth <= blk[k - 1].depth + 1)
  }

  // Position q accepts rows at depth d without changing what any other row is
  // nested under.
  predicate Fits(s: seq<Item>, q: nat, d: nat)
  {
    q <= |s| &&
    d <= (if q == 0 then 0 else s[q - 1].depth + 1) &&
    (q < |s| ==> s[q].depth <= d)
  }

  // ----- Finding rows -----

  // The position of an item, or |s|.
  function IndexOf(s: seq<Item>, id: nat): (r: nat)
    ensures r <= |s|
    ensures r < |s| ==> s[r].id == id
    ensures forall k :: 0 <= k < r ==> s[k].id != id
  {
    IndexFrom(s, id, 0)
  }

  function IndexFrom(s: seq<Item>, id: nat, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    ensures r < |s| ==> s[r].id == id
    ensures forall k :: i <= k < r ==> s[k].id != id
    decreases |s| - i
  {
    if i == |s| || s[i].id == id then i else IndexFrom(s, id, i + 1)
  } by method {
    var n := Len(s);
    var k := i as u32;
    while k < n && s[k].id != id
      invariant i <= k as int <= |s|
      invariant IndexFrom(s, id, i) == IndexFrom(s, id, k as int)
      decreases n - k
    {
      k := k + 1;
    }
    return k as nat;
  }

  // The first row at or after i whose depth is at most d, or |s|.
  function NextAt(s: seq<Item>, i: nat, d: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    ensures forall k :: i <= k < r ==> s[k].depth > d
    ensures r < |s| ==> s[r].depth <= d
    decreases |s| - i
  {
    if i == |s| || s[i].depth <= d then i else NextAt(s, i + 1, d)
  }

  // The last row at or before i whose depth is at most d. In a valid outline
  // its depth is exactly d.
  function PrevAt(s: seq<Item>, i: nat, d: nat): (r: nat)
    requires WF(s) && i < |s| && d <= s[i].depth
    ensures r <= i && s[r].depth == d
    ensures forall k :: r < k <= i ==> s[k].depth > d
    decreases i
  {
    if s[i].depth <= d then i else PrevAt(s, i - 1, d)
  }

  // Just past everything nested under row i.
  function End(s: seq<Item>, i: nat): (r: nat)
    requires i < |s|
    ensures i < r <= |s|
    ensures Block(s, i, r)
    ensures forall j :: i <= j < |s| ==> (j < r <==> Within(s, i, j))
  {
    var r := NextAt(s, i + 1, s[i].depth);
    assert r < |s| ==> forall j :: r <= j < |s| ==> !Within(s, i, j);
    r
  }

  // The row that row i is directly nested under.
  function Parent(s: seq<Item>, i: nat): (r: nat)
    requires WF(s) && i < |s| && s[i].depth > 0
    ensures r < i && s[r].depth + 1 == s[i].depth && Within(s, r, i)
  {
    PrevAt(s, i, s[i].depth - 1)
  }

  // The rows that row i is nested under, outermost first.
  function Ancestors(s: seq<Item>, i: nat): (r: seq<nat>)
    requires WF(s) && i < |s|
    ensures |r| == s[i].depth
    ensures forall k :: 0 <= k < |r| ==> r[k] < i && s[r[k]].depth == k && Within(s, r[k], i)
    decreases i
  {
    if s[i].depth == 0 then []
    else
      var p := Parent(s, i);
      Ancestors(s, p) + [p]
  }

  // ----- The two primitives -----

  function Remove(s: seq<Item>, b: nat, e: nat): seq<Item>
    requires b <= e <= |s|
  {
    s[..b] + s[e..]
  }

  function Insert(s: seq<Item>, q: nat, blk: seq<Item>): seq<Item>
    requires q <= |s|
  {
    s[..q] + blk + s[q..]
  }

  // The same rows, moved so that the first is at depth d.
  function Shift(blk: seq<Item>, d: nat): (r: seq<Item>)
    requires forall k :: 0 <= k < |blk| ==> blk[k].depth >= blk[0].depth
    ensures |r| == |blk|
    ensures forall k :: 0 <= k < |blk| ==> r[k] == blk[k].(depth := blk[k].depth - blk[0].depth + d)
  {
    seq(|blk|, k requires 0 <= k < |blk| => blk[k].(depth := blk[k].depth - blk[0].depth + d))
  }

  // Copies of rows.
  function Copies(blk: seq<Item>): (r: seq<Item>)
    ensures |r| == |blk|
    ensures forall k :: 0 <= k < |blk| ==> r[k] == blk[k].(meta := Copied(blk[k].meta))
    ensures Clean(blk) ==> Clean(r)
  {
    var r := seq(|blk|, k requires 0 <= k < |blk| => blk[k].(meta := Copied(blk[k].meta)));
    assert Clean(blk) ==> forall k :: 0 <= k < |r| ==> CleanItem(blk[k]);
    r
  }

  lemma ShiftLoose(blk: seq<Item>, d: nat)
    requires |blk| > 0 && Loose(blk, blk[0].depth)
    ensures Loose(Shift(blk, d), d)
  {}

  lemma BlockLoose(s: seq<Item>, b: nat, e: nat)
    requires WF(s) && Block(s, b, e)
    ensures Loose(s[b..e], s[b].depth)
  {}

  lemma RemoveWF(s: seq<Item>, b: nat, e: nat)
    requires WF(s) && Block(s, b, e)
    ensures WF(Remove(s, b, e))
  {
    var r := Remove(s, b, e);
    forall i | 0 < i < |r| ensures r[i].depth <= r[i - 1].depth + 1 {
      if i < b { assert r[i] == s[i] && r[i - 1] == s[i - 1]; }
      else if i == b { assert r[i] == s[e] && r[i - 1] == s[b - 1]; }
      else { assert r[i] == s[i - b + e] && r[i - 1] == s[i - 1 - b + e]; }
    }
  }

  lemma InsertWF(s: seq<Item>, q: nat, blk: seq<Item>, d: nat)
    requires WF(s) && Loose(blk, d) && Fits(s, q, d)
    ensures WF(Insert(s, q, blk))
  {
    var r := Insert(s, q, blk);
    forall i | 0 < i < |r| ensures r[i].depth <= r[i - 1].depth + 1 {
      if i < q { assert r[i] == s[i] && r[i - 1] == s[i - 1]; }
      else if i < q + |blk| { assert r[i] == blk[i - q]; if i > q { assert r[i - 1] == blk[i - 1 - q]; } else { assert r[i - 1] == s[q - 1]; } }
      else if i == q + |blk| { assert r[i] == s[q] && r[i - 1] == blk[|blk| - 1]; }
      else { assert r[i] == s[i - |blk|] && r[i - 1] == s[i - 1 - |blk|]; }
    }
  }

  lemma InsertClean(s: seq<Item>, q: nat, blk: seq<Item>)
    requires q <= |s| && Clean(s) && Clean(blk)
    ensures Clean(Insert(s, q, blk))
  {}

  lemma RemoveInsert(s: seq<Item>, b: nat, e: nat)
    requires b <= e <= |s|
    ensures Insert(Remove(s, b, e), b, s[b..e]) == s
  {
    assert Remove(s, b, e)[..b] == s[..b];
    assert Remove(s, b, e)[b..] == s[e..];
  }

  // ----- Nesting is preserved -----

  // Where a row of `s` ends up after an insertion at q.
  ghost function After(q: nat, n: nat, i: nat): nat { if i < q then i else i + n }

  // Inserting never changes how the rows that were already there are nested.
  lemma InsertKeepsNesting(s: seq<Item>, q: nat, blk: seq<Item>, d: nat, i: nat, j: nat)
    requires Loose(blk, d) && Fits(s, q, d)
    requires i < |s| && j < |s|
    ensures Within(Insert(s, q, blk), After(q, |blk|, i), After(q, |blk|, j)) <==> Within(s, i, j)
  {
    var r := Insert(s, q, blk);
    var n := |blk|;
    var i', j' := After(q, n, i), After(q, n, j);
    assert forall k {:trigger After(q, n, k)} :: 0 <= k < |s| ==> r[After(q, n, k)] == s[k];
    assert r[i'] == s[i];
    if Within(s, i, j) {
      forall k | i' < k <= j' ensures r[k].depth > r[i'].depth {
        if k < q { assert r[k] == s[k]; }
        else if k < q + n { assert r[k] == blk[k - q]; assert s[q].depth > s[i].depth; }
        else { assert r[k] == s[k - n]; }
      }
    }
    if Within(r, i', j') {
      forall k | i < k <= j ensures s[k].depth > s[i].depth {
        assert i' < After(q, n, k) <= j';
      }
    }
  }

  // Removing never changes how the remaining rows are nested.
  lemma RemoveKeepsNesting(s: seq<Item>, b: nat, e: nat, i: nat, j: nat)
    requires Block(s, b, e)
    requires i < |s| - (e - b) && j < |s| - (e - b)
    ensures Within(Remove(s, b, e), i, j) <==> Within(s, After(b, e - b, i), After(b, e - b, j))
  {
    var r := Remove(s, b, e);
    var blk := s[b..e];
    assert Insert(r, b, blk) == s;
    var n := e - b;
    var i', j' := After(b, n, i), After(b, n, j);
    assert forall k {:trigger After(b, n, k)} :: 0 <= k < |r| ==> s[After(b, n, k)] == r[k];
    if Within(s, i', j') {
      forall k | i < k <= j ensures r[k].depth > r[i].depth {
        assert i' < After(b, n, k) <= j';
      }
    }
    if Within(r, i, j) {
      forall k | i' < k <= j' ensures s[k].depth > s[i'].depth {
        if k < b { assert s[k] == r[k]; }
        else if k < e { assert i < b <= j; assert r[b] == s[e]; assert r[b].depth > r[i].depth; }
        else { assert s[k] == r[k - n]; }
      }
    }
  }

  // Rows inside an inserted block stay nested as they were in the block.
  lemma InsertKeepsBlock(s: seq<Item>, q: nat, blk: seq<Item>, d: nat, i: nat, j: nat)
    requires q <= |s| && Loose(blk, d) && i < |blk| && j < |blk|
    ensures Within(Insert(s, q, blk), q + i, q + j) <==> Within(blk, i, j)
  {
    var r := Insert(s, q, blk);
    assert forall k :: 0 <= k < |blk| ==> r[q + k] == blk[k];
    if Within(r, q + i, q + j) {
      forall k | i < k <= j ensures blk[k].depth > blk[i].depth { assert r[q + k] == blk[k]; }
    }
    if Within(blk, i, j) {
      forall k | q + i < k <= q + j ensures r[k].depth > r[q + i].depth { assert r[k] == blk[k - q]; }
    }
  }

  lemma ShiftKeepsNesting(blk: seq<Item>, d: nat, i: nat, j: nat)
    requires |blk| > 0 && Loose(blk, blk[0].depth) && i < |blk| && j < |blk|
    ensures Within(Shift(blk, d), i, j) <==> Within(blk, i, j)
  {}

  // ----- Identity and content -----

  ghost function Ids(s: seq<Item>): set<nat> { set i | 0 <= i < |s| :: s[i].id }

  // What the person wrote: everything about an item except its place and
  // whether it is folded.
  ghost function Bare(x: Item): Item { x.(depth := 0, collapsed := false) }
  ghost function Contents(s: seq<Item>): multiset<Item>
  {
    multiset(seq(|s|, i requires 0 <= i < |s| => Bare(s[i])))
  }

  lemma ContentsConcat(a: seq<Item>, b: seq<Item>)
    ensures Contents(a + b) == Contents(a) + Contents(b)
  {
    var f := (s: seq<Item>) => seq(|s|, i requires 0 <= i < |s| => Bare(s[i]));
    assert f(a + b) == f(a) + f(b);
  }

  lemma ShiftContents(blk: seq<Item>, d: nat)
    requires forall k :: 0 <= k < |blk| ==> blk[k].depth >= blk[0].depth
    ensures Contents(Shift(blk, d)) == Contents(blk)
  {
    var f := (s: seq<Item>) => seq(|s|, i requires 0 <= i < |s| => Bare(s[i]));
    assert f(Shift(blk, d)) == f(blk);
  }

  lemma InsertContents(s: seq<Item>, q: nat, blk: seq<Item>)
    requires q <= |s|
    ensures Contents(Insert(s, q, blk)) == Contents(s) + Contents(blk)
  {
    ContentsConcat(s[..q], blk);
    ContentsConcat(s[..q] + blk, s[q..]);
    ContentsConcat(s[..q], s[q..]);
    assert s[..q] + s[q..] == s;
  }

  lemma InsertDistinct(s: seq<Item>, q: nat, blk: seq<Item>)
    requires q <= |s| && Distinct(s) && Distinct(blk) && Ids(s) !! Ids(blk)
    ensures Distinct(Insert(s, q, blk))
    ensures Ids(Insert(s, q, blk)) == Ids(s) + Ids(blk)
  {
    var r := Insert(s, q, blk);
    var n := |blk|;
    forall i, j | 0 <= i < j < |r| ensures r[i].id != r[j].id {
      var x := if i < q then s[i] else if i < q + n then blk[i - q] else s[i - n];
      var y := if j < q then s[j] else if j < q + n then blk[j - q] else s[j - n];
      assert r[i] == x && r[j] == y;
      if q <= i < q + n && !(q <= j < q + n) { assert x.id in Ids(blk); assert y.id in Ids(s); }
      if q <= j < q + n && !(q <= i < q + n) { assert y.id in Ids(blk); assert x.id in Ids(s); }
    }
    forall x | x in Ids(s) + Ids(blk) ensures x in Ids(r) {
      if x in Ids(s) {
        var i :| 0 <= i < |s| && s[i].id == x;
        assert r[After(q, n, i)] == s[i];
      } else {
        var i :| 0 <= i < n && blk[i].id == x;
        assert r[q + i] == blk[i];
      }
    }
    forall x | x in Ids(r) ensures x in Ids(s) + Ids(blk) {
      var i :| 0 <= i < |r| && r[i].id == x;
      var y := if i < q then s[i] else if i < q + n then blk[i - q] else s[i - n];
      assert r[i] == y;
    }
  }

  lemma RemoveDistinct(s: seq<Item>, b: nat, e: nat)
    requires b <= e <= |s| && Distinct(s)
    ensures Distinct(Remove(s, b, e)) && Distinct(s[b..e])
    ensures Ids(Remove(s, b, e)) !! Ids(s[b..e])
    ensures Ids(Remove(s, b, e)) <= Ids(s) && Ids(s[b..e]) <= Ids(s)
  {
    var r := Remove(s, b, e);
    assert forall i :: 0 <= i < |r| ==> r[i] == s[if i < b then i else i - b + e];
    assert forall i :: 0 <= i < e - b ==> s[b..e][i] == s[b + i];
  }
}
