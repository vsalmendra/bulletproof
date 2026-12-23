include "Sort.dfy"
include "Place.dfy"

// From versions to an outline.
//
// Bullets name their parents. Whatever versions there are, the result is a
// valid outline with every live bullet in it exactly once. Two devices can
// move A under B and B under A, or one can delete a bullet while the other
// writes under it. What hangs from nothing goes to the end of the top level.
module Rows {
  import opened Base
  import opened Outline
  import opened Versions
  import opened Place
  import Sort

  ghost predicate GoodVer(v: Ver)
  {
    0 <= v.id.k <= Max() && InRange(v.pos) && CleanItem(v.item) && v.item.id == 0 && v.item.depth == 0
  }

  ghost predicate GoodTable(t: seq<Ver>) { Table(t) && forall v :: v in t ==> GoodVer(v) }

  // ----- When a table shows an outline -----

  function Content(x: Item): Item { x.(id := 0, depth := 0) }

  ghost function ParentName(s: seq<Item>, u: seq<Uid>, i: nat): Option<Uid>
    requires WF(s) && |u| == |s| && i < |s|
  {
    if Up(s, i) == 0 then None else Some(u[Up(s, i) - 1])
  }

  // Version v is about row i, and has its content and its place.
  ghost predicate Is(v: Ver, s: seq<Item>, u: seq<Uid>, pos: seq<num>, i: nat)
    requires WF(s) && |u| == |s| == |pos| && i < |s|
  {
    v.id == u[i] && v.live && v.parent == ParentName(s, u, i) && v.pos == pos[i] && v.item == Content(s[i])
  }

  ghost predicate Listed(t: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>, i: nat)
    requires WF(s) && |u| == |s| == |pos| && i < |s|
  {
    exists v :: v in t && Is(v, s, u, pos, i)
  }

  ghost predicate Siblings(s: seq<Item>, u: seq<Uid>, pos: seq<num>)
    requires WF(s) && |u| == |s| == |pos|
  {
    forall i, j :: 0 <= i < j < |s| && Up(s, i) == Up(s, j) ==> Lt(pos[i], u[i], pos[j], u[j])
  }

  // The live versions in t are the rows of s, whose names are u.
  ghost predicate Shows(t: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>)
  {
    WF(s) && |u| == |s| == |pos| &&
    (forall i, j :: 0 <= i < j < |u| ==> u[i] != u[j]) &&
    (forall i :: 0 <= i < |s| ==> Listed(t, s, u, pos, i)) &&
    (forall v :: v in t && v.live ==> v.id in u) &&
    Siblings(s, u, pos)
  }

  // ----- Order -----

  // By parent, and then by place among its children.
  predicate ByPlace(a: Ver, b: Ver)
  {
    if a.parent.None? then b.parent.Some? || Lt(a.pos, a.id, b.pos, b.id)
    else b.parent.Some? && (Before(a.parent.value, b.parent.value) || (a.parent == b.parent && Lt(a.pos, a.id, b.pos, b.id)))
  }

  lemma ByPlaceOrders()
    ensures Sort.Order(ByPlace)
  {}

  ghost predicate Once(o: seq<Ver>) { forall i, j :: 0 <= i < j < |o| ==> o[i].id != o[j].id }

  lemma SortedOnce(l: seq<Ver>, o: seq<Ver>)
    requires Table(l) && multiset(o) == multiset(l)
    ensures Once(o) && forall v :: v in o <==> v in l
  {
    assert forall v :: v in o <==> v in multiset(o);
    assert forall v :: v in l <==> v in multiset(l);
    forall i, j | 0 <= i < j < |o| ensures o[i].id != o[j].id {
      if o[i].id == o[j].id {
        assert o[i] in l && o[j] in l;
        OneEach(l);
        var v := o[i];
        assert o == o[..j] + o[j..];
        assert v in o[..j] by { assert o[..j][i] == v; }
        assert v in o[j..] by { assert o[j..][0] == v; }
        assert multiset(o)[v] >= 2;
        Single(l, v);
      }
    }
  }

  lemma Single(l: seq<Ver>, v: Ver)
    requires Table(l)
    ensures multiset(l)[v] <= 1
    decreases |l|
  {
    if |l| > 0 {
      assert l == [l[0]] + l[1..];
      Single(l[1..], v);
      if l[0] == v {
        assert forall w :: w in l[1..] ==> Before(v.id, w.id);
        assert v !in l[1..];
      }
    }
  }

  method Live(t: seq<Ver>) returns (r: seq<Ver>)
    requires Table(t)
    ensures Table(r) && |r| <= |t| && forall v :: v in r <==> v in t && v.live
  {
    var n := Len(t);
    var out: Stack<Ver> := Empty;
    var i: u32 := 0;
    while i < n
      invariant i <= n && |out.Seq()| <= i as int
      invariant Table(out.Seq())
      invariant forall v :: v in out.Seq() <==> v in t[..i] && v.live
    {
      assert t[..i + 1] == t[..i] + [t[i]];
      if t[i].live {
        assert forall v :: v in out.Seq() ==> Before(v.id, t[i].id);
        ghost var was := out.Seq();
        out := Push(out, t[i]);
        assert out.Seq() == was + [t[i]];
      }
      i := i + 1;
    }
    assert t[..n] == t;
    r := out.Seq();
  }

  // The rows of o whose parent is p.
  method Children(o: seq<Ver>, p: Option<Uid>) returns (lo: u32, hi: u32)
    requires Sort.Sorted(o, ByPlace) && |o| < 0x8000_0000
    ensures lo <= hi && hi as int <= |o|
    ensures forall k :: 0 <= k < |o| ==> (lo as int <= k < hi as int <==> o[k].parent == p)
  {
    var n := Len(o);
    if p.None? { lo := 0; }
    else {
      var a: u32, b: u32 := 0, n;
      while a < b
        invariant a <= b <= n
        invariant forall k :: 0 <= k < a as int ==> o[k].parent.None? || Before(o[k].parent.value, p.value)
        invariant forall k :: b as int <= k < |o| ==> !(o[k].parent.None? || Before(o[k].parent.value, p.value))
        decreases b - a
      {
        var m := (a + b) / 2;
        if o[m].parent.None? || Before(o[m].parent.value, p.value) {
          assert forall k :: 0 <= k < m as int ==> !ByPlace(o[m], o[k]);
          a := m + 1;
        } else {
          assert forall k :: m as int < k < |o| ==> !ByPlace(o[k], o[m]);
          b := m;
        }
      }
      lo := a;
    }
    hi := lo;
    while hi < n && o[hi].parent == p
      invariant lo <= hi <= n && forall k :: lo as int <= k < hi as int ==> o[k].parent == p
      decreases n - hi
    {
      hi := hi + 1;
    }
    forall k | hi as int <= k < |o| ensures o[k].parent != p {
      if hi < n && k > hi as int { assert !ByPlace(o[k], o[hi]); }
    }
  }

  // ----- Going through the bullets -----

  datatype Row = Row(i: u32, depth: nat)

  ghost predicate Stepped(r: seq<Row>)
  {
    (|r| > 0 ==> r[0].depth == 0) && forall k :: 0 < k < |r| ==> r[k].depth <= r[k - 1].depth + 1
  }

  ghost predicate Has(r: seq<Row>, i: nat) { exists k :: 0 <= k < |r| && r[k].i as int == i }

  // The rows so far, and which bullets are among them.
  ghost predicate Out(r: seq<Row>, seen: seq<bool>)
  {
    Stepped(r) && (forall k :: 0 <= k < |r| ==> r[k].i as int < |seen| && seen[r[k].i]) &&
    (forall j, k :: 0 <= j < k < |r| ==> r[j].i != r[k].i) &&
    (forall i :: 0 <= i < |seen| && seen[i] ==> Has(r, i))
  }

  // What is waiting, from top to bottom, is never deeper than what is before it.
  ghost predicate Deep(w: Stack<Row>, n: nat, max: nat)
    decreases w
  {
    w.Empty? || (w.top.i as int < n && w.top.depth <= max && Deep(w.rest, n, w.top.depth))
  }

  lemma Deeper(w: Stack<Row>, n: nat, a: nat, b: nat)
    requires Deep(w, n, a) && a <= b
    ensures Deep(w, n, b)
  {}

  ghost function Unseen(b: seq<bool>): nat { if |b| == 0 then 0 else (if b[0] then 0 else 1) + Unseen(b[1..]) }

  lemma See(b: seq<bool>, i: nat)
    requires i < |b| && !b[i]
    ensures Unseen(b[i := true]) == Unseen(b) - 1
  {
    if i > 0 { See(b[1..], i - 1); assert b[i := true][1..] == b[1..][i - 1 := true]; }
    else { assert b[i := true][1..] == b[1..]; }
  }

  lemma Emit(r: seq<Row>, seen: seq<bool>, x: Row)
    requires Out(r, seen) && x.i as int < |seen| && !seen[x.i]
    requires x.depth <= if |r| == 0 then 0 else r[|r| - 1].depth + 1
    ensures Out(r + [x], seen[x.i := true])
  {
    var q := r + [x];
    var s := seen[x.i := true];
    forall i | 0 <= i < |s| && s[i] ensures Has(q, i) {
      if i == x.i as int { assert q[|r|].i as int == i; }
      else { assert Has(r, i); var k :| 0 <= k < |r| && r[k].i as int == i; assert q[k].i as int == i; }
    }
  }

  // ----- The order of the rows of an outline -----

  // Whether the rows from a on, up to e, are complete siblings and what is
  // nested under them.
  ghost predicate Whole(s: seq<Item>, a: nat, e: nat)
  {
    a <= e <= |s| && (e < |s| ==> forall k :: a <= k < e ==> s[k].depth >= s[e].depth)
  }

  // The siblings from row a on, before row e.
  ghost function Chain(s: seq<Item>, a: nat, e: nat): seq<nat>
    requires Whole(s, a, e)
    decreases e - a
  {
    if a == e then [] else [a] + Chain(s, EndIn(s, a, e), e)
  }

  ghost function EndIn(s: seq<Item>, a: nat, e: nat): (r: nat)
    requires Whole(s, a, e) && a < e
    ensures a < r <= e && r == End(s, a)
  {
    var r := End(s, a);
    if r > e then (assert s[e].depth > s[a].depth; e) else r
  }

  lemma ChainSpec(s: seq<Item>, a: nat, e: nat, d: nat)
    requires Whole(s, a, e) && (a < e ==> s[a].depth == d) && forall k :: a <= k < e ==> s[k].depth >= d
    ensures forall r :: r in Chain(s, a, e) <==> a <= r < e && s[r].depth == d
    ensures Rising(Chain(s, a, e))
    decreases e - a
  {
    if a < e {
      var b := EndIn(s, a, e);
      ChainSpec(s, b, e, d);
      assert forall k :: a < k < b ==> s[k].depth > d;
      var c := Chain(s, b, e);
      assert forall j :: 0 <= j < |c| ==> c[j] in c;
    }
  }

  ghost predicate Rising(c: seq<nat>) { forall i, j :: 0 <= i < j < |c| ==> c[i] < c[j] }

  // The rows that are waiting when row k is next.
  ghost function Pend(s: seq<Item>, k: nat): seq<nat>
    requires k <= |s|
    decreases |s| - k
  {
    if k == |s| then [] else [k] + Pend(s, End(s, k))
  }

  lemma PendChain(s: seq<Item>, a: nat, e: nat)
    requires Whole(s, a, e)
    ensures Chain(s, a, e) + Pend(s, e) == Pend(s, a)
    decreases e - a
  {
    if a < e { PendChain(s, EndIn(s, a, e), e); }
  }

  lemma PendIn(s: seq<Item>, k: nat)
    requires k <= |s|
    ensures forall j :: 0 <= j < |Pend(s, k)| ==> k <= Pend(s, k)[j] < |s|
    decreases |s| - k
  {
    if k < |s| { PendIn(s, End(s, k)); }
  }

  // The rows directly under row k.
  lemma Under(s: seq<Item>, k: nat)
    requires WF(s) && k < |s|
    ensures Whole(s, k + 1, End(s, k))
    ensures forall r :: r in Chain(s, k + 1, End(s, k)) <==> 0 <= r < |s| && Up(s, r) == k + 1
    ensures Rising(Chain(s, k + 1, End(s, k)))
    ensures forall r :: r in Chain(s, k + 1, End(s, k)) ==> r < |s| && s[r].depth == s[k].depth + 1
  {
    var e, d := End(s, k), s[k].depth;
    ChainSpec(s, k + 1, e, d + 1);
    forall r | 0 <= r < |s| ensures (k + 1 <= r < e && s[r].depth == d + 1) <==> Up(s, r) == k + 1 {
      if k + 1 <= r < e && s[r].depth == d + 1 {
        PrevSkip(s, r, k, d);
        assert Parent(s, r) == k;
      }
      if Up(s, r) == k + 1 { assert Within(s, k, r); }
    }
  }

  lemma Roots(s: seq<Item>)
    requires WF(s)
    ensures Whole(s, 0, |s|) && Pend(s, 0) == Chain(s, 0, |s|)
    ensures forall r :: r in Chain(s, 0, |s|) <==> 0 <= r < |s| && Up(s, r) == 0
    ensures Rising(Chain(s, 0, |s|))
    ensures forall r :: r in Chain(s, 0, |s|) ==> r < |s| && s[r].depth == 0
  {
    ChainSpec(s, 0, |s|, 0);
    PendChain(s, 0, |s|);
  }

  // ----- Matching rows with versions -----

  // Row i is at position at[i] of o, and o has nothing else.
  ghost predicate Matches(o: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>, at: seq<nat>)
  {
    WF(s) && |u| == |s| == |pos| == |at| && Siblings(s, u, pos) &&
    (forall i, j :: 0 <= i < j < |u| ==> u[i] != u[j]) &&
    (forall i :: 0 <= i < |s| ==> at[i] < |o| && Is(o[at[i]], s, u, pos, i)) &&
    (forall x :: 0 <= x < |o| ==> x in at)
  }

  lemma Match(t: seq<Ver>, o: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>) returns (at: seq<nat>)
    requires Shows(t, s, u, pos) && Once(o) && forall v :: v in o <==> v in t && v.live
    ensures Matches(o, s, u, pos, at)
  {
    at := [];
    while |at| < |s|
      invariant |at| <= |s| && forall i :: 0 <= i < |at| ==> at[i] < |o| && Is(o[at[i]], s, u, pos, i)
    {
      var i := |at|;
      assert Listed(t, s, u, pos, i);
      var v :| v in t && Is(v, s, u, pos, i);
      assert v in o;
      var x :| 0 <= x < |o| && o[x] == v;
      at := at + [x];
    }
    forall x | 0 <= x < |o| ensures x in at {
      assert o[x] in t && o[x].live;
      var i :| 0 <= i < |u| && u[i] == o[x].id;
      assert o[at[i]].id == o[x].id;
      assert at[i] == x;
    }
  }

  lemma Fit(a: seq<nat>, lo: nat, hi: nat)
    requires lo <= hi && (forall i, j :: 0 <= i < j < |a| ==> a[i] < a[j]) && forall x :: x in a <==> lo <= x < hi
    ensures |a| == hi - lo && forall j :: 0 <= j < |a| ==> a[j] == lo + j
    decreases |a|
  {
    if lo < hi {
      assert lo in a;
      assert a[0] in a;
      assert a[0] == lo;
      var b := a[1..];
      forall x ensures x in b <==> lo + 1 <= x < hi {
        assert a == [a[0]] + b;
        if x in b { var j :| 0 <= j < |b| && b[j] == x; assert a[j + 1] == x; assert x in a; }
        if lo + 1 <= x < hi { assert x in a; var j :| 0 <= j < |a| && a[j] == x; assert b[j - 1] == x; }
      }
      Fit(b, lo + 1, hi);
    } else if |a| > 0 { assert a[0] in a; }
  }

  // The children of a bullet are next to each other in o, in the order that
  // they have in the outline.
  lemma InPlace(o: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>, at: seq<nat>, c: seq<nat>, up: nat, lo: nat, hi: nat)
    requires Matches(o, s, u, pos, at) && Sort.Sorted(o, ByPlace) && lo <= hi <= |o| && up <= |s|
    requires forall r :: r in c <==> 0 <= r < |s| && Up(s, r) == up
    requires Rising(c)
    requires forall k :: 0 <= k < |o| ==> (lo <= k < hi <==> o[k].parent == if up == 0 then None else Some(u[up - 1]))
    ensures |c| == hi - lo && forall j :: 0 <= j < |c| ==> c[j] < |s| && at[c[j]] == lo + j
  {
    assert forall j :: 0 <= j < |c| ==> c[j] in c;
    var a := seq(|c|, j requires 0 <= j < |c| => at[c[j]]);
    forall i, j | 0 <= i < j < |c| ensures a[i] < a[j] {
      var p, q := c[i], c[j];
      assert Lt(pos[p], u[p], pos[q], u[q]);
      assert ByPlace(o[at[p]], o[at[q]]);
    }
    forall r | 0 <= r < |s| ensures r in c <==> lo <= at[r] < hi {
      assert Is(o[at[r]], s, u, pos, r);
    }
    forall x ensures x in a <==> lo <= x < hi {
      if lo <= x < hi {
        assert x in at;
        var r :| 0 <= r < |s| && at[r] == x;
        assert r in c;
        var j :| 0 <= j < |c| && c[j] == r;
        assert a[j] == x;
      }
    }
    Fit(a, lo, hi);
    forall j | 0 <= j < |c| ensures c[j] < |s| && at[c[j]] == lo + j { assert a[j] == at[c[j]]; }
  }

  ghost function List(w: Stack<Row>): seq<Row> { if w.Empty? then [] else [w.top] + List(w.rest) }

  ghost predicate Image(r: seq<Row>, c: seq<nat>, s: seq<Item>, at: seq<nat>)
  {
    |at| == |s| && |r| == |c| && forall j :: 0 <= j < |c| ==> c[j] < |s| && r[j].i as int == at[c[j]] && r[j].depth == s[c[j]].depth
  }

  // Everything so far is as in the outline, and so is what is waiting.
  ghost predicate OnTrack(done: seq<Row>, work: Stack<Row>, s: seq<Item>, at: seq<nat>)
  {
    |done| <= |s| == |at| && (forall k :: 0 <= k < |done| ==> done[k].i as int == at[k] && done[k].depth == s[k].depth) &&
    Image(List(work), Pend(s, |done|), s, at)
  }

  method PushAll(rest: Stack<Row>, lo: u32, hi: u32, depth: nat, ghost n: nat) returns (w: Stack<Row>)
    requires lo <= hi && hi as int <= n && Deep(rest, n, depth)
    ensures Deep(w, n, depth)
    ensures List(w) == seq((hi - lo) as int, j requires 0 <= j < (hi - lo) as int => Row(lo + j as u32, depth)) + List(rest)
  {
    w := rest;
    var j := hi;
    while j > lo
      invariant lo <= j <= hi && Deep(w, n, depth)
      invariant List(w) == seq((hi - j) as int, i requires 0 <= i < (hi - j) as int => Row(j + i as u32, depth)) + List(rest)
      decreases j
    {
      j := j - 1;
      w := Push(w, Row(j, depth));
    }
  }

  method Visit(o: seq<Ver>, lo: u32, hi: u32, seen: array<bool>, out0: Stack<Row>,
               ghost known: bool, ghost s: seq<Item>, ghost u: seq<Uid>, ghost pos: seq<num>, ghost at: seq<nat>)
    returns (out: Stack<Row>)
    requires |o| == seen.Length < 0x8000_0000 && Sort.Sorted(o, ByPlace)
    requires lo <= hi && hi as int <= |o|
    requires Out(out0.Seq(), seen[..])
    requires known ==> Matches(o, s, u, pos, at) && out0.Empty? && forall k :: 0 <= k < |o| ==> (lo as int <= k < hi as int <==> o[k].parent == None)
    modifies seen
    ensures Out(out.Seq(), seen[..])
    ensures forall i :: 0 <= i < seen.Length && old(seen[i]) ==> seen[i]
    ensures lo < hi ==> seen[lo]
    ensures known ==> OnTrack(out.Seq(), Empty, s, at) && |out.Seq()| == |s|
  {
    hide Matches, OnTrack, Out;
    out := out0;
    var none: Stack<Row> := Empty;
    var work := PushAll(none, lo, hi, 0, |o|);
    ghost var first := lo < hi;
    assert first ==> List(work)[0] == Row(lo, 0);
    if known { Begin(o, s, u, pos, at, work, lo, hi); }
    while work.Push?
      invariant Out(out.Seq(), seen[..])
      invariant Deep(work, |o|, if out.Empty? then 0 else out.top.depth + 1)
      invariant forall i :: 0 <= i < |o| && old(seen[i]) ==> seen[i]
      invariant if first then work.Push? && work.top.i == lo else lo < hi ==> seen[lo]
      invariant known ==> OnTrack(out.Seq(), work, s, at)
      decreases Unseen(seen[..]), work
    {
      var x := work.top;
      ghost var was := out.Seq();
      if known { Next(o, s, u, pos, at, was, work, seen[..]); }
      work := work.rest;
      if !seen[x.i] {
        ghost var b := seen[..];
        Emit(was, b, x);
        See(b, x.i as nat);
        seen[x.i] := true;
        assert seen[..] == b[x.i := true];
        out := Push(out, x);
        assert out.Seq() == was + [x];
        Deeper(work, |o|, x.depth, x.depth + 1);
        var a, e := Children(o, Some(o[x.i].id));
        ghost var rest := work;
        work := PushAll(work, a, e, x.depth + 1, |o|);
        if known { Follow(o, s, u, pos, at, was, x, rest, work, a, e); }
      } else {
        Deeper(work, |o|, x.depth, if out.Empty? then 0 else out.top.depth + 1);
      }
      first := false;
    }
    if known { Done(o, s, u, pos, at, out.Seq()); }
  }

  lemma Begin(o: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>, at: seq<nat>, work: Stack<Row>, lo: u32, hi: u32)
    requires Matches(o, s, u, pos, at) && Sort.Sorted(o, ByPlace) && lo <= hi && hi as int <= |o|
    requires forall k :: 0 <= k < |o| ==> (lo as int <= k < hi as int <==> o[k].parent == None)
    requires List(work) == seq((hi - lo) as int, j requires 0 <= j < (hi - lo) as int => Row(lo + j as u32, 0)) + []
    ensures OnTrack([], work, s, at)
  {
    Roots(s);
    InPlace(o, s, u, pos, at, Chain(s, 0, |s|), 0, lo as nat, hi as nat);
  }

  lemma Done(o: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>, at: seq<nat>, done: seq<Row>)
    requires Matches(o, s, u, pos, at) && OnTrack(done, Empty, s, at)
    ensures |done| == |s|
  {
    assert List(Empty) == [];
  }

  // After a bullet, what waits is its children and then what waited before.
  lemma Follow(o: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>, at: seq<nat>, was: seq<Row>, x: Row,
               rest: Stack<Row>, work: Stack<Row>, a: u32, e: u32)
    requires Matches(o, s, u, pos, at) && Sort.Sorted(o, ByPlace) && |was| < |s| && x.i as int < |o|
    requires x.i as int == at[|was|] && x.depth == s[|was|].depth
    requires forall k :: 0 <= k < |was| ==> was[k].i as int == at[k] && was[k].depth == s[k].depth
    requires Image(List(rest), Pend(s, End(s, |was|)), s, at)
    requires a <= e && e as int <= |o| < 0x8000_0000
    requires forall k :: 0 <= k < |o| ==> (a as int <= k < e as int <==> o[k].parent == Some(o[x.i].id))
    requires List(work) == seq((e - a) as int, j requires 0 <= j < (e - a) as int => Row(a + j as u32, x.depth + 1)) + List(rest)
    ensures OnTrack(was + [x], work, s, at)
  {
    var k := |was|;
    Under(s, k);
    assert Is(o[at[k]], s, u, pos, k);
    var c := Chain(s, k + 1, End(s, k));
    InPlace(o, s, u, pos, at, c, k + 1, a as nat, e as nat);
    PendChain(s, k + 1, End(s, k));
    forall j | 0 <= j < |c| ensures s[c[j]].depth == x.depth + 1 { assert c[j] in c; }
    Grow(was, x, rest, work, s, at, c, a);
  }

  // The bullet that comes next has not been seen.
  lemma Next(o: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>, at: seq<nat>, done: seq<Row>, work: Stack<Row>, seen: seq<bool>)
    requires Matches(o, s, u, pos, at) && OnTrack(done, work, s, at) && work.Push? && Out(done, seen) && |seen| == |o|
    ensures WF(s) && |done| < |s| == |at| && work.top.i as int == at[|done|] && work.top.depth == s[|done|].depth && !seen[work.top.i]
    ensures Image(List(work.rest), Pend(s, End(s, |done|)), s, at)
    ensures forall k :: 0 <= k < |done| ==> done[k].i as int == at[k] && done[k].depth == s[k].depth
    ensures |at| == |s|
  {
    var k := |done|;
    var p := Pend(s, k);
    var l := List(work);
    assert |l| > 0 && l[0] == work.top;
    assert p[0] == k;
    assert p[1..] == Pend(s, End(s, k));
    assert l[1..] == List(work.rest);
    forall j | 0 <= j < |l| - 1 ensures l[1..][j] == l[j + 1] && p[1..][j] == p[j + 1] {}
    if seen[work.top.i] {
      assert Has(done, work.top.i as nat);
      var j :| 0 <= j < |done| && done[j].i == work.top.i;
      assert at[j] == at[k];
      assert Is(o[at[j]], s, u, pos, j) && Is(o[at[k]], s, u, pos, k);
    }
  }

  lemma Grow(was: seq<Row>, x: Row, rest: Stack<Row>, work: Stack<Row>, s: seq<Item>, at: seq<nat>, c: seq<nat>, a: u32)
    requires var k := |was|; k < |s| == |at| && x.i as int == at[k] && x.depth == s[k].depth
    requires forall k :: 0 <= k < |was| ==> was[k].i as int == at[k] && was[k].depth == s[k].depth
    requires Image(List(rest), Pend(s, End(s, |was|)), s, at)
    requires c + Pend(s, End(s, |was|)) == Pend(s, |was| + 1)
    requires a as int + |c| < 0x8000_0000 && forall j :: 0 <= j < |c| ==> c[j] < |s| && at[c[j]] == a as int + j && s[c[j]].depth == x.depth + 1
    requires List(work) == seq(|c|, j requires 0 <= j < |c| => Row(a + j as u32, x.depth + 1)) + List(rest)
    ensures OnTrack(was + [x], work, s, at)
  {
    var l, p, q := List(work), Pend(s, |was| + 1), Pend(s, End(s, |was|));
    forall j | 0 <= j < |p| ensures p[j] < |s| && l[j].i as int == at[p[j]] && l[j].depth == s[p[j]].depth {
      if j < |c| { assert p[j] == c[j]; } else { assert p[j] == q[j - |c|]; assert l[j] == List(rest)[j - |c|]; }
    }
  }

  // ----- The outline -----

  // The outline that a table shows, and the names of its rows. For a table
  // that shows a known outline, the result is that outline.
  method Outlined(t: seq<Ver>, ghost known: bool, ghost s: seq<Item>, ghost u: seq<Uid>, ghost pos: seq<num>)
    returns (items: seq<Item>, names: seq<Uid>)
    requires GoodTable(t) && |t| < 0x8000_0000
    requires known ==> Shows(t, s, u, pos)
    ensures WF(items) && Clean(items) && |names| == |items|
    ensures forall k :: 0 <= k < |items| ==> items[k].id == k
    // Every live bullet is there once, with its content.
    ensures forall i, j :: 0 <= i < j < |names| ==> names[i] != names[j]
    ensures forall v :: v in t && v.live ==> v.id in names
    ensures forall k :: 0 <= k < |items| ==> exists v :: v in t && v.live && v.id == names[k] && Content(v.item) == Content(items[k])
    ensures known ==> names == u && |items| == |s| && forall k :: 0 <= k < |s| ==> items[k] == s[k].(id := k)
  {
    var l := Live(t);
    ByPlaceOrders();
    var o := Sort.Sort(l, ByPlace);
    SortedOnce(l, o);
    assert |o| == |l| by { assert |multiset(o)| == |multiset(l)|; }
    ghost var at: seq<nat> := [];
    if known { at := Match(t, o, s, u, pos); }
    var n := Len(o);
    var seen := new bool[n](_ => false);
    var none: Stack<Row> := Empty;
    var a, e := Children(o, None);
    var out := Visit(o, a, e, seen, none, known, s, u, pos, at);
    var i: u32 := 0;
    while i < n
      invariant i <= n && Out(out.Seq(), seen[..])
      invariant forall k :: 0 <= k < i as int ==> seen[k]
      invariant known ==> OnTrack(out.Seq(), Empty, s, at) && |out.Seq()| == |s|
    {
      if !seen[i] {
        if known {
          assert i as nat in at;
          var k :| 0 <= k < |s| && at[k] == i as nat;
          assert out.Seq()[k].i == i;
        }
        out := Visit(o, i, i + 1, seen, out, false, s, u, pos, at);
      }
      i := i + 1;
    }
    var r := out.Seq();
    assert |seen[..]| == |o|;
    assert forall k :: 0 <= k < |r| ==> r[k].i as int < |o|;
    items := seq(|r|, k requires 0 <= k < |r| => o[r[k].i].item.(id := k, depth := r[k].depth));
    names := seq(|r|, k requires 0 <= k < |r| => o[r[k].i].id);
    forall k | 0 <= k < |items| ensures CleanItem(items[k]) && exists v :: v in t && v.live && v.id == names[k] && Content(v.item) == Content(items[k]) {
      var v := o[r[k].i];
      assert v in o;
      assert v in t && v.live && v.id == names[k] && Content(v.item) == Content(items[k]);
    }
    forall v | v in t && v.live ensures v.id in names {
      assert v in o;
      var x :| 0 <= x < |o| && o[x] == v;
      assert seen[..][x];
      assert Has(r, x);
      var k :| 0 <= k < |r| && r[k].i as int == x;
      assert names[k] == v.id;
    }
    if known {
      forall k | 0 <= k < |s| ensures items[k] == s[k].(id := k) && names[k] == u[k] {
        assert Is(o[at[k]], s, u, pos, k);
      }
      assert names == u;
    }
  }
}
