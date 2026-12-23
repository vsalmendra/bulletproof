include "Versions.dfy"

// Where bullets are among their siblings.
//
// A bullet has a position, which is a number. Siblings are ordered by position,
// and by name if two devices used the same number. A bullet that is put
// between two others gets a number between theirs, so the others stay as they
// are.
module Place {
  import opened Base
  import opened Outline
  import opened Versions

  // ----- The parent of every row -----

  // The row above that row i is nested under, counted from 1, or 0 at the top.
  ghost function Up(s: seq<Item>, i: nat): nat
    requires WF(s) && i < |s|
  {
    if s[i].depth == 0 then 0 else Parent(s, i) + 1
  }

  lemma PrevSkip(s: seq<Item>, x: nat, y: nat, e: nat)
    requires WF(s) && y <= x < |s| && e <= s[x].depth && e <= s[y].depth
    requires forall k :: y < k <= x ==> s[k].depth > e
    ensures PrevAt(s, x, e) == PrevAt(s, y, e)
    decreases x
  {
    if x > y { PrevSkip(s, x - 1, y, e); }
  }

  method Parents(s: seq<Item>) returns (p: seq<u32>)
    requires WF(s) && |s| < 0x8000_0000
    ensures |p| == |s| && forall i :: 0 <= i < |s| ==> p[i] as int == Up(s, i)
  {
    var n := Len(s);
    var a := new u32[n](_ => 0);
    var i: u32 := 0;
    while i < n
      invariant i <= n && forall k :: 0 <= k < i as int ==> a[k] as int == Up(s, k)
    {
      a[i] := 0;
      if s[i].depth > 0 {
        // Goes up from the row before, past everything that is as deep.
        var x := i - 1;
        ghost var e: nat := s[i].depth - 1;
        assert PrevAt(s, i as nat, e) == PrevAt(s, x as nat, e);
        while s[x].depth >= s[i].depth
          invariant x < i && e <= s[x].depth
          invariant forall k :: 0 <= k < i as int ==> a[k] as int == Up(s, k)
          invariant PrevAt(s, i as nat, e) == PrevAt(s, x as nat, e)
          decreases x
        {
          assert a[x] as int == Up(s, x as nat);
          PrevSkip(s, x as nat, Parent(s, x as nat), e);
          x := a[x] - 1;
        }
        assert Up(s, i as nat) == x as int + 1;
        a[i] := x + 1;
      }
      i := i + 1;
    }
    p := a[..];
  }

  // ----- Siblings -----

  // The rows with parent q among the first n, from top to bottom.
  ghost function Kids(p: seq<u32>, q: nat, n: nat): (r: seq<u32>)
    requires n <= |p| < 0x8000_0000
    ensures forall k :: 0 <= k < |r| ==> r[k] as int < n && p[r[k]] as int == q
    ensures forall j, k :: 0 <= j < k < |r| ==> r[j] < r[k]
  {
    if n == 0 then [] else Kids(p, q, n - 1) + (if p[n - 1] as int == q then [(n - 1) as u32] else [])
  }

  lemma KidsAll(p: seq<u32>, q: nat, n: nat, x: nat)
    requires x < n <= |p| < 0x8000_0000 && p[x] as int == q
    ensures x as u32 in Kids(p, q, n)
  {
    if x < n - 1 { KidsAll(p, q, n - 1, x); }
  }

  method Groups(p: seq<u32>) returns (g: seq<seq<u32>>)
    requires |p| < 0x8000_0000 && forall i :: 0 <= i < |p| ==> p[i] as int <= |p|
    ensures |g| == |p| + 1 && forall q :: 0 <= q <= |p| ==> g[q] == Kids(p, q, |p|)
  {
    var n := Len(p);
    var a := new Stack<u32>[n + 1](_ => Empty);
    var i: u32 := 0;
    while i < n
      invariant i <= n && forall q :: 0 <= q <= |p| ==> a[q].Seq() == Kids(p, q, i as nat)
    {
      a[p[i]] := Push(a[p[i]], i);
      i := i + 1;
    }
    g := seq(|p| + 1, q requires 0 <= q <= |p| reads a => a[q].Seq());
  }

  // ----- Positions -----

  function Max(): num { 0x4_0000_0000_0000 }  // 2^50
  function Far(): num { 0x1_0000_0000 }        // between bullets that are written one after the other
  function Close(): num { 0x1_0000 }           // between those that are put between two others

  predicate InRange(p: num) { -Max() <= p <= Max() }

  predicate Lt(p: num, a: Uid, q: num, b: Uid) { p < q || (p == q && Before(a, b)) }

  // A sibling with the position it has, if it has one here.
  datatype Slot = Slot(id: Uid, pos: Option<num>)

  ghost predicate InOrder(s: seq<Slot>, r: seq<num>)
  {
    |r| == |s| && forall i, j :: 0 <= i < j < |s| ==> Lt(r[i], s[i].id, r[j], s[j].id)
  }

  // Checks positions, so that how they are chosen needs no proof.
  method Check(s: seq<Slot>, r: seq<num>) returns (ok: bool)
    requires |s| == |r| && |s| < 0x8000_0000
    ensures ok ==> InOrder(s, r) && forall i :: 0 <= i < |r| ==> InRange(r[i])
  {
    var n := Len(s);
    var i: u32 := 0;
    while i < n
      invariant i <= n
      invariant forall x, y :: 0 <= x < y < i as int ==> Lt(r[x], s[x].id, r[y], s[y].id)
      invariant forall x :: 0 <= x < i as int ==> InRange(r[x])
    {
      if !InRange(r[i]) || (i > 0 && !Lt(r[i - 1], s[i - 1].id, r[i], s[i].id)) { return false; }
      i := i + 1;
    }
    return true;
  }

  // Which siblings stay as they are. Going down keeps the ones that were moved
  // up as they are, and going up the ones that were moved down. After one move,
  // the better of the two changes only what was moved.
  method Down(s: seq<Slot>) returns (keep: seq<bool>, count: u32)
    requires |s| < 0x8000_0000
    ensures |keep| == |s| && forall i :: 0 <= i < |s| && keep[i] ==> s[i].pos.Some?
  {
    var n := Len(s);
    var a := new bool[n](_ => false);
    count := 0;
    var last: Option<u32> := None;
    var i: u32 := 0;
    while i < n
      invariant i <= n && count <= i && (last.Some? ==> last.value < i && s[last.value].pos.Some?)
      invariant forall k :: 0 <= k < a.Length && a[k] ==> s[k].pos.Some?
    {
      if s[i].pos.Some? && (last.None? || Lt(s[last.value].pos.value, s[last.value].id, s[i].pos.value, s[i].id)) {
        a[i] := true;
        last := Some(i);
        count := count + 1;
      }
      i := i + 1;
    }
    keep := a[..];
  }

  method Upwards(s: seq<Slot>) returns (keep: seq<bool>, count: u32)
    requires |s| < 0x8000_0000
    ensures |keep| == |s| && forall i :: 0 <= i < |s| && keep[i] ==> s[i].pos.Some?
  {
    var n := Len(s);
    var a := new bool[n](_ => false);
    count := 0;
    var last: Option<u32> := None;
    var i := n;
    while i > 0
      invariant i <= n && count <= n - i && (last.Some? ==> last.value < n && s[last.value].pos.Some?)
      invariant forall k :: 0 <= k < a.Length && a[k] ==> s[k].pos.Some?
    {
      i := i - 1;
      if s[i].pos.Some? && (last.None? || Lt(s[i].pos.value, s[i].id, s[last.value].pos.value, s[last.value].id)) {
        a[i] := true;
        last := Some(i);
        count := count + 1;
      }
    }
    keep := a[..];
  }

  // Positions for the bullets that do not stay, between those that do.
  method Fill(s: seq<Slot>, keep: seq<bool>) returns (r: seq<num>)
    requires |s| == |keep| && |s| < 0x8000_0000
    requires forall i :: 0 <= i < |s| && s[i].pos.Some? ==> InRange(s[i].pos.value)
    requires forall i :: 0 <= i < |s| && keep[i] ==> s[i].pos.Some?
    ensures |r| == |s|
  {
    var n := Len(s);
    var a := new num[n](_ => 0);
    var i: u32 := 0;
    var at: num := 0; // the position before row i
    while i < n
      invariant i <= n && InRange(at)
    {
      if keep[i] {
        at := s[i].pos.value;
        a[i] := at;
        i := i + 1;
      } else {
        var e := i + 1;
        while e < n && !keep[e]
          invariant i < e <= n
        {
          e := e + 1;
        }
        var gap := (e - i) as num;
        var step := Far();
        if e < n {
          var next := s[e].pos.value;
          if i > 0 {
            step := if next > at then (next - at) / (gap + 1) else 0;
            if step > Close() { step := Close(); }
          } else {
            at := if gap < 0x1_0000 then next - (gap + 1) * Far() else -Max();
            if !InRange(at) { at := -Max(); }
          }
        }
        while i < e
          invariant i <= e <= n && InRange(at) && 0 <= step <= Far()
        {
          at := if at + step <= Max() then at + step else Max();
          a[i] := at;
          i := i + 1;
        }
      }
    }
    r := a[..];
  }

  lemma Less(a: int, b: int, c: int)
    requires a <= b && 0 <= c
    ensures a * c <= b * c
  {}

  lemma Room(max: int, n: int, step: int)
    requires n > 0 && 0 <= step <= max / n
    ensures (n - 1) * step <= max
  {
    assert n * step <= n * (max / n) <= max;
  }

  // New positions for all, when there is no room left between two of them.
  method Afresh(s: seq<Slot>) returns (r: seq<num>)
    requires |s| < 0x8000_0000
    ensures InOrder(s, r) && forall i :: 0 <= i < |r| ==> InRange(r[i])
  {
    var n := Len(s);
    var a := new num[n](_ => 0);
    var step := Max() / (n as num + 1);
    if step > Far() { step := Far(); }
    var i: u32 := 0;
    var at: num := 0;
    assert n as int * step as int <= Max() as int by { Room(Max() as int, n as int + 1, step as int); }
    while i < n
      invariant i <= n && 0 <= at && at as int == i as int * step as int
      invariant forall x :: 0 <= x < i as int ==> 0 <= a[x] <= at
      invariant forall x, y :: 0 <= x < y < i as int ==> a[x] < a[y]
    {
      assert (i as int + 1) * step as int <= n as int * step as int by { Less(i as int + 1, n as int, step as int); }
      at := at + step;
      a[i] := at;
      i := i + 1;
    }
    r := a[..];
  }

  method Spread(s: seq<Slot>) returns (r: seq<num>)
    requires |s| < 0x8000_0000
    requires forall i :: 0 <= i < |s| && s[i].pos.Some? ==> InRange(s[i].pos.value)
    ensures InOrder(s, r) && forall i :: 0 <= i < |r| ==> InRange(r[i])
  {
    var k1, c1 := Down(s);
    if c1 as int < |s| {
      var k2, c2 := Upwards(s);
      if c2 > c1 { k1 := k2; }
    }
    r := Fill(s, k1);
    var ok := Check(s, r);
    if !ok { r := Afresh(s); }
  }

  // Positions for all rows, given their parents.
  method Positions(p: seq<u32>, slots: seq<Slot>) returns (r: seq<num>)
    requires |p| == |slots| && |p| < 0x8000_0000 && forall i :: 0 <= i < |p| ==> p[i] as int <= |p|
    requires forall i :: 0 <= i < |p| && slots[i].pos.Some? ==> InRange(slots[i].pos.value)
    ensures |r| == |p| && forall i :: 0 <= i < |r| ==> InRange(r[i])
    ensures forall i, j :: 0 <= i < j < |p| && p[i] == p[j] ==> Lt(r[i], slots[i].id, r[j], slots[j].id)
  {
    var n := Len(p);
    var g := Groups(p);
    var a := new num[n](_ => 0);
    var q: u32 := 0;
    while q <= n
      invariant q <= n + 1 && forall i :: 0 <= i < |p| ==> InRange(a[i])
      invariant forall i, j :: 0 <= i < j < |p| && p[i] == p[j] && p[i] < q ==> Lt(a[i], slots[i].id, a[j], slots[j].id)
      decreases n + 1 - q
    {
      var kids := g[q];
      if |kids| > 0 {
        ghost var was := a[..];
        KidsFew(p, q as nat, |p|);
        var mine := seq(|kids|, k requires 0 <= k < |kids| => slots[kids[k]]);
        var where_ := Spread(mine);
        var m := Len(kids);
        var k: u32 := 0;
        while k < m
          invariant k <= m && forall i :: 0 <= i < |p| ==> InRange(a[i])
          invariant forall x :: 0 <= x < k as int ==> a[kids[x]] == where_[x]
          invariant forall i :: 0 <= i < |p| && p[i] != q ==> a[i] == was[i]
        {
          a[kids[k]] := where_[k];
          k := k + 1;
        }
        forall i, j | 0 <= i < j < |p| && p[i] == p[j] && p[i] <= q ensures Lt(a[i], slots[i].id, a[j], slots[j].id) {
          if p[i] == q {
            KidsAll(p, q as nat, |p|, i);
            KidsAll(p, q as nat, |p|, j);
            var x :| 0 <= x < |kids| && kids[x] as int == i;
            var y :| 0 <= y < |kids| && kids[y] as int == j;
            assert x < y;
            assert mine[x] == slots[i] && mine[y] == slots[j];
            assert Lt(where_[x], mine[x].id, where_[y], mine[y].id);
          } else { assert a[i] == was[i] && a[j] == was[j]; }
        }
      } else {
        forall i | 0 <= i < |p| ensures p[i] != q { if p[i] == q { KidsAll(p, q as nat, |p|, i); } }
      }
      q := q + 1;
    }
    r := a[..];
  }

  lemma KidsFew(p: seq<u32>, q: nat, n: nat)
    requires n <= |p| < 0x8000_0000
    ensures |Kids(p, q, n)| <= n
  {
    if n > 0 { KidsFew(p, q, n - 1); }
  }
}
