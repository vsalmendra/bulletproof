include "Base.dfy"

// Sorting with any order.
module Sort {
  import opened Base

  // `lt` orders everything, up to elements that count as equal.
  ghost predicate Order<T(!new)>(lt: (T, T) -> bool)
  {
    (forall x :: !lt(x, x)) &&
    (forall x, y :: lt(x, y) ==> !lt(y, x)) &&
    (forall x, y, z :: !lt(y, x) && !lt(z, y) ==> !lt(z, x))
  }

  ghost predicate Sorted<T>(s: seq<T>, lt: (T, T) -> bool)
  {
    forall i, j :: 0 <= i < j < |s| ==> !lt(s[j], s[i])
  }

  method Join<T(!new)>(a: seq<T>, b: seq<T>, lt: (T, T) -> bool) returns (r: seq<T>)
    requires Order(lt) && Sorted(a, lt) && Sorted(b, lt)
    ensures Sorted(r, lt) && multiset(r) == multiset(a) + multiset(b)
  {
    if |a| == 0 { assert multiset(a) == multiset{}; return b; }
    var n := Len(a);
    var m := Len(b);
    expect |a| + |b| < 0x1_0000_0000, "sequence too long";
    var out := new T[|a| + |b|](_ => a[0]);
    var i: u32, j: u32, k: u32 := 0, 0, 0;
    while k < n + m
      invariant i <= n && j <= m && k == i + j
      invariant multiset(out[..k]) == multiset(a[..i]) + multiset(b[..j])
      invariant forall x, y :: 0 <= x < y < k as int ==> !lt(out[y], out[x])
      invariant forall x, y :: 0 <= x < k as int && i as int <= y < |a| ==> !lt(a[y], out[x])
      invariant forall x, y :: 0 <= x < k as int && j as int <= y < |b| ==> !lt(b[y], out[x])
      decreases n + m - k
    {
      if j == m || (i < n && !lt(b[j], a[i])) {
        assert a[..i + 1] == a[..i] + [a[i]];
        forall y | j as int <= y < |b| ensures !lt(b[y], a[i]) {
          if y > j as int { assert !lt(b[y], b[j]); assert !lt(b[j], a[i]); }
        }
        out[k] := a[i];
        i := i + 1;
      } else {
        assert b[..j + 1] == b[..j] + [b[j]];
        forall y | i as int <= y < |a| ensures !lt(a[y], b[j]) {
          assert !lt(a[i], b[j]);
          if y > i as int { assert !lt(a[y], a[i]); }
        }
        out[k] := b[j];
        j := j + 1;
      }
      assert out[..k + 1] == out[..k] + [out[k]];
      k := k + 1;
    }
    assert a[..n] == a && b[..m] == b && out[..k] == out[..];
    r := out[..];
  }

  method Sort<T(!new)>(s: seq<T>, lt: (T, T) -> bool) returns (r: seq<T>)
    requires Order(lt)
    ensures Sorted(r, lt) && multiset(r) == multiset(s)
    decreases |s|
  {
    if |s| < 2 { return s; }
    var m := |s| / 2;
    var a := Sort(s[..m], lt);
    var b := Sort(s[m..], lt);
    assert s == s[..m] + s[m..];
    r := Join(a, b, lt);
  }

  // ----- Without repetition -----

  ghost predicate Different<T(!new)>(s: seq<T>) { forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j] }

  lemma DifferentOnce<T(!new)>(s: seq<T>, v: T)
    requires Different(s)
    ensures multiset(s)[v] <= 1
  {
    if |s| > 0 {
      assert s == [s[0]] + s[1..];
      DifferentOnce(s[1..], v);
      if s[0] == v { assert v !in s[1..]; }
    }
  }

  lemma OnceDifferent<T(!new)>(s: seq<T>)
    requires forall v :: multiset(s)[v] <= 1
    ensures Different(s)
  {
    forall i, j | 0 <= i < j < |s| ensures s[i] != s[j] {
      if s[i] == s[j] {
        assert s == s[..j] + s[j..];
        assert s[i] in s[..j] by { assert s[..j][i] == s[i]; }
        assert s[i] in s[j..] by { assert s[j..][0] == s[i]; }
        assert multiset(s)[s[i]] >= 2;
      }
    }
  }

  // Joining lists that have nothing in common repeats nothing.
  lemma JoinDifferent<T(!new)>(a: seq<T>, b: seq<T>, r: seq<T>)
    requires Different(a) && Different(b) && multiset(r) == multiset(a) + multiset(b)
    requires forall x :: x in a ==> x !in b
    ensures Different(r)
  {
    forall v ensures multiset(r)[v] <= 1 {
      DifferentOnce(a, v);
      DifferentOnce(b, v);
      assert v in a <==> v in multiset(a);
      assert v in b <==> v in multiset(b);
    }
    OnceDifferent(r);
  }
}
