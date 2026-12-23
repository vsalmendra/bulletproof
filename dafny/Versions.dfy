include "Outline.dfy"

// Versions of bullets, and how they are put together.
//
// A version never changes once it is written. What an outline is follows from
// a set of versions: of each bullet, the newest one counts. So it does not
// matter in which order versions arrive, or whether one arrives twice.
module Versions {
  import opened Base
  import opened Outline

  // Whole numbers that JavaScript can hold exactly. They compile to plain
  // numbers, which are much faster to compare than those without a limit.
  newtype num = x: int | -0x1F_FFFF_FFFF_FFFF <= x <= 0x1F_FFFF_FFFF_FFFF

  // The lasting name of a bullet: which tab made it, and a count in that tab.
  datatype Uid = Uid(tab: num, k: num)

  // `n` counts the versions of a bullet, and `tab` is the tab that wrote this
  // one. A bullet that was deleted has a version that is not live. `parent` and
  // `pos` say where the bullet is, so moving it needs no new version of any
  // other bullet. The identifier and the depth in `item` are always 0.
  datatype Ver = Ver(id: Uid, n: nat, tab: num, live: bool, parent: Option<Uid>, pos: num, item: Item)

  predicate Before(a: Uid, b: Uid) { a.tab < b.tab || (a.tab == b.tab && a.k < b.k) }
  predicate Newer(a: Ver, b: Ver) { a.n > b.n || (a.n == b.n && a.tab > b.tab) }

  // Ordered by name, with one version of each bullet.
  ghost predicate Table(s: seq<Ver>) { forall i, j :: 0 <= i < j < |s| ==> Before(s[i].id, s[j].id) }

  lemma OneEach(s: seq<Ver>)
    requires Table(s)
    ensures forall x, y :: x in s && y in s && x.id == y.id ==> x == y
  {}

  // ----- Putting versions together -----

  function MergeAt(a: seq<Ver>, b: seq<Ver>, i: nat, j: nat): seq<Ver>
    requires i <= |a| && j <= |b|
    decreases |a| - i + |b| - j
  {
    if i == |a| && j == |b| then []
    else if i == |a| then [b[j]] + MergeAt(a, b, i, j + 1)
    else if j == |b| then [a[i]] + MergeAt(a, b, i + 1, j)
    else if Before(a[i].id, b[j].id) then [a[i]] + MergeAt(a, b, i + 1, j)
    else if Before(b[j].id, a[i].id) then [b[j]] + MergeAt(a, b, i, j + 1)
    else [if Newer(b[j], a[i]) then b[j] else a[i]] + MergeAt(a, b, i + 1, j + 1)
  }

  function Merge(a: seq<Ver>, b: seq<Ver>): seq<Ver> { MergeAt(a, b, 0, 0) }
  by method {
    if |a| == 0 { MergeNone(a, b, 0); return b; }
    var n := Len(a);
    var m := Len(b);
    var i: u32, j: u32 := 0, 0;
    var out: Stack<Ver> := Empty;
    while i < n || j < m
      invariant i <= n && j <= m
      invariant out.Seq() + MergeAt(a, b, i as nat, j as nat) == MergeAt(a, b, 0, 0)
      decreases |a| - i as int + |b| - j as int
    {
      ghost var before := out.Seq();
      ghost var rest := MergeAt(a, b, i as nat, j as nat);
      if i == n { out := Push(out, b[j]); j := j + 1; }
      else if j == m { out := Push(out, a[i]); i := i + 1; }
      else if Before(a[i].id, b[j].id) { out := Push(out, a[i]); i := i + 1; }
      else if Before(b[j].id, a[i].id) { out := Push(out, b[j]); j := j + 1; }
      else { out := Push(out, if Newer(b[j], a[i]) then b[j] else a[i]); i := i + 1; j := j + 1; }
      assert out.Seq() == before + [rest[0]];
      assert rest == [rest[0]] + MergeAt(a, b, i as nat, j as nat);
    }
    return out.Seq();
  }

  lemma MergeNone(a: seq<Ver>, b: seq<Ver>, j: nat)
    requires |a| == 0 && j <= |b|
    ensures MergeAt(a, b, 0, j) == b[j..]
    decreases |b| - j
  {
    if j < |b| { MergeNone(a, b, j + 1); }
  }

  // Files never change, so two versions with the same name, number and writer
  // are the same.
  ghost predicate Immutable(a: seq<Ver>, b: seq<Ver>)
  {
    forall x, y :: x in a && y in b && x.id == y.id && x.n == y.n && x.tab == y.tab ==> x == y
  }

  // Nothing in s is a newer version of the same bullet.
  ghost predicate Top(v: Ver, s: seq<Ver>) { forall w :: w in s && w.id == v.id ==> w == v || Newer(v, w) }

  // The result is a table made of the given versions, whatever they are.
  lemma MergeSafe(a: seq<Ver>, b: seq<Ver>)
    requires Table(a) && Table(b)
    ensures Table(Merge(a, b))
    ensures forall v :: v in Merge(a, b) ==> v in a || v in b
  {
    MergeAtSafe(a, b, 0, 0);
  }

  lemma MergeAtSafe(a: seq<Ver>, b: seq<Ver>, i: nat, j: nat)
    requires Table(a) && Table(b) && i <= |a| && j <= |b|
    ensures Table(MergeAt(a, b, i, j))
    ensures forall v :: v in MergeAt(a, b, i, j) ==> v in a[i..] || v in b[j..]
    decreases |a| - i + |b| - j
  {
    if i < |a| { assert a[i..] == [a[i]] + a[i + 1..]; assert forall v :: v in a[i + 1..] ==> Before(a[i].id, v.id); }
    if j < |b| { assert b[j..] == [b[j]] + b[j + 1..]; assert forall v :: v in b[j + 1..] ==> Before(b[j].id, v.id); }
    if i == |a| && j == |b| {}
    else if i == |a| || (j < |b| && Before(b[j].id, a[i].id)) { MergeAtSafe(a, b, i, j + 1); }
    else if j == |b| || Before(a[i].id, b[j].id) { MergeAtSafe(a, b, i + 1, j); }
    else { MergeAtSafe(a, b, i + 1, j + 1); }
  }

  lemma MergeAtSpec(a: seq<Ver>, b: seq<Ver>, i: nat, j: nat)
    requires Table(a) && Table(b) && Immutable(a, b) && i <= |a| && j <= |b|
    ensures forall v :: v in MergeAt(a, b, i, j) <==> (v in a[i..] || v in b[j..]) && Top(v, a[i..]) && Top(v, b[j..])
    decreases |a| - i + |b| - j
  {
    if i < |a| { assert a[i..] == [a[i]] + a[i + 1..]; assert forall v :: v in a[i + 1..] ==> Before(a[i].id, v.id); }
    if j < |b| { assert b[j..] == [b[j]] + b[j + 1..]; assert forall v :: v in b[j + 1..] ==> Before(b[j].id, v.id); }
    if i == |a| && j == |b| {}
    else if i == |a| || (j < |b| && Before(b[j].id, a[i].id)) {
      MergeAtSpec(a, b, i, j + 1);
      assert forall v :: v in a[i..] ==> Before(b[j].id, v.id);
    }
    else if j == |b| || Before(a[i].id, b[j].id) {
      MergeAtSpec(a, b, i + 1, j);
      assert forall v :: v in b[j..] ==> Before(a[i].id, v.id);
    }
    else {
      MergeAtSpec(a, b, i + 1, j + 1);
      assert a[i] in a && b[j] in b;
    }
  }

  // Of each bullet, the newest version is kept.
  lemma MergeSpec(a: seq<Ver>, b: seq<Ver>)
    requires Table(a) && Table(b) && Immutable(a, b)
    ensures Table(Merge(a, b))
    ensures forall v :: v in Merge(a, b) <==> (v in a || v in b) && Top(v, a) && Top(v, b)
  {
    MergeSafe(a, b);
    MergeAtSpec(a, b, 0, 0);
    assert a[0..] == a && b[0..] == b;
  }

  // When everything in b is newer, all of b is kept, and what b does not have
  // stays as it is in a.
  lemma MergeWins(a: seq<Ver>, b: seq<Ver>)
    requires Table(a) && Table(b)
    requires forall x, y :: x in a && y in b && x.id == y.id ==> Newer(y, x)
    ensures Table(Merge(a, b))
    ensures forall v :: v in Merge(a, b) <==> v in b || (v in a && forall w :: w in b ==> w.id != v.id)
  {
    MergeSpec(a, b);
    OneEach(a);
    OneEach(b);
  }

  // Tables with the same versions are the same table.
  lemma Same(a: seq<Ver>, b: seq<Ver>)
    requires Table(a) && Table(b) && forall v :: v in a <==> v in b
    ensures a == b
  {
    if |a| == 0 { if |b| > 0 { assert b[0] in a; } }
    else {
      assert a[0] in b;
      assert b[0] in a;
      assert a[0] == b[0];
      forall v ensures v in a[1..] <==> v in b[1..] {
        assert a == [a[0]] + a[1..] && b == [b[0]] + b[1..];
        assert v in a[1..] ==> v in a && Before(a[0].id, v.id);
        assert v in b[1..] ==> v in b && Before(b[0].id, v.id);
      }
      Same(a[1..], b[1..]);
    }
  }

  // ----- The order does not matter -----

  lemma Commutes(a: seq<Ver>, b: seq<Ver>)
    requires Table(a) && Table(b) && Immutable(a, b)
    ensures Merge(a, b) == Merge(b, a)
  {
    MergeSpec(a, b);
    MergeSpec(b, a);
    Same(Merge(a, b), Merge(b, a));
  }

  lemma Associates(a: seq<Ver>, b: seq<Ver>, c: seq<Ver>)
    requires Table(a) && Table(b) && Table(c) && Immutable(a, b) && Immutable(b, c) && Immutable(a, c)
    ensures Merge(Merge(a, b), c) == Merge(a, Merge(b, c))
  {
    MergeSpec(a, b);
    MergeSpec(b, c);
    var ab, bc := Merge(a, b), Merge(b, c);
    MergeSpec(ab, c);
    MergeSpec(a, bc);
    forall v ensures v in Merge(ab, c) <==> v in Merge(a, bc) {
      if v in a || v in b || v in c { TopBoth(v, a, b); TopBoth(v, b, c); }
    }
    Same(Merge(ab, c), Merge(a, bc));
  }

  // Every version is in the merge, or a newer one is.
  lemma Kept(a: seq<Ver>, b: seq<Ver>)
    requires Table(a) && Table(b) && Immutable(a, b)
    ensures forall w :: w in a || w in b ==> exists m :: m in Merge(a, b) && m.id == w.id && (m == w || Newer(m, w))
  {
    MergeSpec(a, b);
    OneEach(a);
    OneEach(b);
    forall w | w in a || w in b ensures exists m :: m in Merge(a, b) && m.id == w.id && (m == w || Newer(m, w)) {
      if !(Top(w, a) && Top(w, b)) {
        var x :| (x in a || x in b) && x.id == w.id && x != w && !Newer(w, x);
        assert Newer(x, w);
        assert Top(x, a) && Top(x, b);
      }
    }
  }

  lemma TopBoth(v: Ver, a: seq<Ver>, b: seq<Ver>)
    requires Table(a) && Table(b) && Immutable(a, b)
    ensures Top(v, Merge(a, b)) <==> Top(v, a) && Top(v, b)
  {
    Kept(a, b);
    var m := Merge(a, b);
    assert forall w :: w in m ==> w in a || w in b by { MergeSpec(a, b); }
    if Top(v, m) {
      forall w | (w in a || w in b) && w.id == v.id ensures w == v || Newer(v, w) {
        var x :| x in m && x.id == w.id && (x == w || Newer(x, w));
        assert x == v || Newer(v, x);
      }
    }
  }

  // ----- Changes and checkpoints -----

  // Reads changes in order.
  function Replay(s: seq<Ver>, log: seq<seq<Ver>>): seq<Ver>
    decreases |log|
  {
    if |log| == 0 then s else Replay(Merge(s, log[0]), log[1..])
  }

  // Starting from a checkpoint gives the same as starting from the beginning.
  lemma Checkpoint(s: seq<Ver>, a: seq<seq<Ver>>, b: seq<seq<Ver>>)
    ensures Replay(s, a + b) == Replay(Replay(s, a), b)
    decreases |a|
  {
    if |a| == 0 { assert a + b == b; }
    else { assert (a + b)[1..] == a[1..] + b; Checkpoint(Merge(s, a[0]), a[1..], b); }
  }

  ghost predicate Coherent(log: seq<seq<Ver>>)
  {
    (forall i :: 0 <= i < |log| ==> Table(log[i])) &&
    (forall i, j :: 0 <= i < |log| && 0 <= j < |log| ==> Immutable(log[i], log[j]))
  }

  // Joins many changes at once. Joining neighbours first is much faster than
  // reading the changes one by one, because each of those steps goes through
  // the whole outline. JoinIsReplay proves that it gives the same.
  function Join(log: seq<seq<Ver>>): seq<Ver>
    decreases |log|
  {
    if |log| == 0 then [] else if |log| == 1 then log[0]
    else Merge(Join(log[..|log| / 2]), Join(log[|log| / 2..]))
  }

  lemma JoinSafe(log: seq<seq<Ver>>)
    requires forall i :: 0 <= i < |log| ==> Table(log[i])
    ensures Table(Join(log))
    ensures forall v :: v in Join(log) ==> exists i :: 0 <= i < |log| && v in log[i]
    decreases |log|
  {
    if |log| > 1 {
      var h := |log| / 2;
      JoinSafe(log[..h]);
      JoinSafe(log[h..]);
      MergeSafe(Join(log[..h]), Join(log[h..]));
    }
  }

  lemma JoinIsReplay(s: seq<Ver>, log: seq<seq<Ver>>)
    requires Table(s) && Coherent(log) && forall i :: 0 <= i < |log| ==> Immutable(s, log[i])
    ensures Merge(s, Join(log)) == Replay(s, log)
    decreases |log|
  {
    if |log| == 0 {
      MergeSpec(s, []);
      OneEach(s);
      Same(Merge(s, []), s);
    } else if |log| == 1 {
      assert log[1..] == [];
    } else {
      var h := |log| / 2;
      var a, b := log[..h], log[h..];
      assert log == a + b;
      JoinSafe(a);
      JoinSafe(b);
      JoinIsReplay(s, a);
      Associates(s, Join(a), Join(b));
      MergeSafe(s, Join(a));
      JoinIsReplay(Merge(s, Join(a)), b);
      Checkpoint(s, a, b);
    }
  }

  // An old change can be purged once a checkpoint has something at least as new
  // for everything in it: reading it again would change nothing.
  lemma PurgeIsSafe(kept: seq<Ver>, gone: seq<Ver>)
    requires Table(kept) && Table(gone) && Immutable(kept, gone)
    requires forall w :: w in gone ==> exists m :: m in kept && m.id == w.id && (m == w || Newer(m, w))
    ensures Merge(kept, gone) == kept
  {
    MergeSpec(kept, gone);
    OneEach(kept);
    Same(Merge(kept, gone), kept);
  }

  // ----- Finding -----

  // The position of a bullet in a table, or |s|.
  method FindVer(s: seq<Ver>, id: Uid) returns (r: u32)
    requires Table(s) && |s| < 0x8000_0000
    ensures r as int <= |s|
    ensures r as int < |s| ==> s[r].id == id
    ensures r as int == |s| ==> forall v :: v in s ==> v.id != id
  {
    var n := Len(s);
    var a: u32, b: u32 := 0, n;
    while a < b
      invariant a <= b <= n
      invariant forall k :: 0 <= k < a as int ==> Before(s[k].id, id)
      invariant forall k :: b as int <= k < |s| ==> !Before(s[k].id, id)
      decreases b - a
    {
      var m := (a + b) / 2;
      if Before(s[m].id, id) { a := m + 1; } else { b := m; }
    }
    if a < n && s[a].id == id { return a; }
    forall v | v in s ensures v.id != id {
      var k :| 0 <= k < |s| && s[k] == v;
      if k >= a as int && k > a as int { assert Before(s[a].id, s[k].id); }
    }
    return n;
  }

  // ----- Writing on top of what others wrote -----

  // Numbers a change again after versions by others arrived, so that this
  // change, which is saved later, wins.
  method Rebase(t: seq<Ver>, c: seq<Ver>) returns (r: seq<Ver>)
    requires Table(t) && Table(c) && |t| < 0x8000_0000
    ensures Table(r) && |r| == |c|
    ensures forall i :: 0 <= i < |c| ==> r[i] == c[i].(n := r[i].n) && r[i].n >= c[i].n
    ensures forall x, y :: x in t && y in r && x.id == y.id ==> Newer(y, x)
  {
    var out := new Ver[|c|](i requires 0 <= i < |c| => c[i]);
    var n := Len(c);
    var i: u32 := 0;
    while i < n
      invariant i <= n
      invariant forall k :: i as int <= k < |c| ==> out[k] == c[k]
      invariant forall k :: 0 <= k < i as int ==> out[k] == c[k].(n := out[k].n) && out[k].n >= c[k].n
      invariant forall k, x :: 0 <= k < i as int && x in t && x.id == c[k].id ==> Newer(out[k], x)
    {
      var f := FindVer(t, c[i].id);
      if f as int < |t| && !Newer(c[i], t[f]) { out[i] := c[i].(n := t[f].n + 1); }
      OneEach(t);
      i := i + 1;
    }
    r := out[..];
  }
}
