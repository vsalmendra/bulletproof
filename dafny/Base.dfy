// Small building blocks shared by every other module.
module Base {
  // Compiles to a plain JavaScript number, which keeps character loops fast.
  newtype u32 = x: int | 0 <= x < 0x1_0000_0000

  datatype Option<+T> = None | Some(value: T)

  // The length of a sequence as a native number. JavaScript engines cannot
  // hold a sequence this long, and if one ever could, the program stops here
  // instead of computing a wrong answer. The code of the log has a few more such
  // checks (`expect`); nothing is assumed.
  method Len<T>(s: seq<T>) returns (n: u32)
    ensures n as int == |s|
  {
    expect |s| < 0x1_0000_0000, "sequence too long";
    n := |s| as u32;
  }

  // A list that grows at the end in constant time.
  datatype Stack<+T> = Empty | Push(rest: Stack<T>, top: T)
  {
    ghost function Size(): nat { if Empty? then 0 else rest.Size() + 1 }

    function Seq(): (r: seq<T>)
      ensures |r| == Size()
    {
      if Empty? then [] else rest.Seq() + [top]
    } by method {
      if this.Empty? { return []; }
      var n: nat := 0;
      var st := this;
      while !st.Empty?
        invariant n + st.Size() == Size()
        decreases st
      {
        st := st.rest;
        n := n + 1;
      }
      var a := new T[n](_ => top);
      st := this;
      var i := n;
      while !st.Empty?
        invariant 0 <= i <= n
        invariant i == st.Size()
        invariant st.Seq() + a[i..] == Seq()
        decreases st
      {
        i := i - 1;
        a[i] := st.top;
        assert a[i..] == [st.top] + a[i + 1..];
        st := st.rest;
      }
      r := seq(n, k requires 0 <= k < n reads a => a[k]);
      assert r == a[..];
    }
  }

  // Joins strings.
  function Concat(parts: seq<string>): string
  {
    if |parts| == 0 then "" else parts[0] + Concat(parts[1..])
  } by method {
    if |parts| == 0 { return ""; }
    if |parts| == 1 { assert parts[1..] == []; return parts[0]; }
    var mid := |parts| / 2;
    ConcatSplit(parts[..mid], parts[mid..]);
    assert parts == parts[..mid] + parts[mid..];
    var l := Concat(parts[..mid]);
    var r := Concat(parts[mid..]);
    return l + r;
  }

  lemma ConcatSplit(a: seq<string>, b: seq<string>)
    ensures Concat(a + b) == Concat(a) + Concat(b)
  {
    if |a| == 0 {
      assert a + b == b;
    } else {
      assert (a + b)[1..] == a[1..] + b;
      ConcatSplit(a[1..], b);
    }
  }

  lemma ConcatSnoc(a: seq<string>, x: string)
    ensures Concat(a + [x]) == Concat(a) + x
  {
    ConcatSplit(a, [x]);
    assert [x][1..] == [];
  }

  predicate StartsAt(s: string, i: nat, p: string)
  {
    i + |p| <= |s| && s[i..i + |p|] == p
  } by method {
    if i + |p| > |s| { return false; }
    var k := 0;
    while k < |p|
      invariant 0 <= k <= |p|
      invariant s[i..i + k] == p[..k]
    {
      if s[i + k] != p[k] {
        assert s[i..i + |p|][k] != p[k];
        return false;
      }
      assert s[i..i + k + 1] == s[i..i + k] + [s[i + k]];
      assert p[..k + 1] == p[..k] + [p[k]];
      k := k + 1;
    }
    assert p[..k] == p;
    return true;
  }

  // The first position at or after i that holds c, or |s|.
  function Find(s: string, i: nat, c: char): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    ensures forall k :: i <= k < r ==> s[k] != c
    ensures r < |s| ==> s[r] == c
    decreases |s| - i
  {
    if i == |s| || s[i] == c then i else Find(s, i + 1, c)
  } by method {
    var n := Len(s);
    var k := i as u32;
    while k < n && s[k] != c
      invariant i <= k as int <= |s|
      invariant Find(s, i, c) == Find(s, k as int, c)
      decreases n - k
    {
      k := k + 1;
    }
    return k as nat;
  }

  // The first position at or after i where p occurs, or |s|.
  function FindStr(s: string, i: nat, p: string): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    ensures r < |s| ==> StartsAt(s, r, p)
    decreases |s| - i
  {
    if i == |s| || StartsAt(s, i, p) then i else FindStr(s, i + 1, p)
  }
}
