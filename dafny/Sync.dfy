include "Base.dfy"

// Which files on Google Drive to read, and which to remove.
//
// The folder there has numbered files: change k, for k from 1 on, and now and
// then a checkpoint c, which has everything that is in the changes up to c.
// Files are never edited. This decides with the numbers alone. That a
// checkpoint can stand for its changes is proved in Versions.dfy.
module Sync {
  import opened Base

  // `age` is the time since the file was made, in milliseconds.
  datatype File = File(n: nat, whole: bool, age: nat)

  ghost predicate HasChange(s: seq<File>, k: nat) { exists f :: f in s && !f.whole && f.n == k }
  ghost predicate HasWhole(s: seq<File>, k: nat) { exists f :: f in s && f.whole && f.n == k }

  // Everything up to `top` can be read: there is a checkpoint, or the
  // beginning, and all the changes after it.
  ghost predicate From(s: seq<File>, c: nat, top: nat)
  {
    (c == 0 || HasWhole(s, c)) && forall k :: c < k <= top ==> HasChange(s, k)
  }
  ghost predicate Complete(s: seq<File>, top: nat) { exists c: nat :: c <= top && From(s, c, top) }

  // Whether a device that has everything up to `have` gets everything up to
  // `top` by reading `r`.
  ghost predicate Enough(r: seq<File>, have: nat, top: nat)
  {
    exists c: nat :: Reaches(r, c, have, top)
  }
  ghost predicate Reaches(r: seq<File>, c: nat, have: nat, top: nat)
  {
    (c <= have || HasWhole(r, c)) && forall k :: c < k <= top && have < k ==> HasChange(r, k)
  }

  method Last(s: seq<File>) returns (top: nat)
    ensures forall f :: f in s ==> f.n <= top
    ensures top == 0 || exists f :: f in s && f.n == top
  {
    top := 0;
    for i := 0 to |s|
      invariant forall k :: 0 <= k < i ==> s[k].n <= top
      invariant top == 0 || exists f :: f in s && f.n == top
    {
      if s[i].n > top { top := s[i].n; }
    }
  }

  method NewestWhole(s: seq<File>, minAge: nat) returns (c: nat)
    ensures c == 0 || exists f :: f in s && f.whole && f.age >= minAge && f.n == c
    ensures forall f :: f in s && f.whole && f.age >= minAge ==> f.n <= c
  {
    c := 0;
    for i := 0 to |s|
      invariant c == 0 || exists f :: f in s && f.whole && f.age >= minAge && f.n == c
      invariant forall k :: 0 <= k < i && s[k].whole && s[k].age >= minAge ==> s[k].n <= c
    {
      if s[i].whole && s[i].age >= minAge && s[i].n > c { c := s[i].n; }
    }
  }

  method Changes(s: seq<File>, after: nat) returns (r: seq<File>)
    ensures forall f :: f in r <==> f in s && !f.whole && f.n > after
  {
    r := [];
    for i := 0 to |s|
      invariant forall f :: f in r <==> f in s[..i] && !f.whole && f.n > after
    {
      if !s[i].whole && s[i].n > after { r := r + [s[i]]; }
    }
    assert s[..|s|] == s;
  }

  // Whether all changes after `have`, up to `top`, are there.
  method Unbroken(s: seq<File>, have: nat, top: nat) returns (b: bool)
    ensures b <==> forall k :: have < k <= top ==> HasChange(s, k)
  {
    if top <= have { return true; }
    var n := top - have;
    // Every change takes its place, and then no place may be empty.
    var seen := new bool[n](_ => false);
    for i := 0 to |s|
      invariant forall j :: 0 <= j < n && seen[j] ==> HasChange(s, have + 1 + j)
      invariant forall k :: 0 <= k < i && !s[k].whole && have < s[k].n <= top ==> seen[s[k].n - have - 1]
    {
      if !s[i].whole && have < s[i].n <= top {
        assert s[i] in s;
        seen[s[i].n - have - 1] := true;
      }
    }
    for j := 0 to n
      invariant forall k :: 0 <= k < j ==> seen[k]
    {
      if !seen[j] {
        assert !HasChange(s, have + 1 + j);
        return false;
      }
    }
    forall k | have < k <= top ensures HasChange(s, k) { assert seen[k - have - 1]; }
    return true;
  }

  // The files to read for a device that has everything up to `have`. It goes
  // on with the changes if it can and they are not too many, and otherwise reads
  // the newest checkpoint.
  method ToRead(s: seq<File>, have: nat) returns (r: seq<File>, top: nat, enough: bool)
    ensures forall f :: f in r ==> f in s
    ensures forall f :: f in s ==> f.n <= top
    ensures enough ==> Enough(r, have, top)
    // It is only not enough when files are missing.
    ensures Complete(s, top) ==> enough
  {
    top := Last(s);
    var c := NewestWhole(s, 0);
    var b := Unbroken(s, have, top);
    // One checkpoint is faster to read than many changes.
    if b && c <= have + 50 {
      enough := true;
      r := Changes(s, have);
      assert Enough(r, have, top) by {
        forall k | have < k <= top ensures HasChange(r, k) {
          assert HasChange(s, k);
          var f :| f in s && !f.whole && f.n == k;
          assert f in r;
        }
        assert Reaches(r, have, have, top);
      }
      return;
    }
    r := Changes(s, c);
    enough := Unbroken(s, c, top);
    if c > 0 {
      var i := 0;
      while i < |s| && !(s[i].whole && s[i].n == c)
        invariant 0 <= i <= |s| && forall k :: 0 <= k < i ==> !(s[k].whole && s[k].n == c)
      { i := i + 1; }
      ghost var later := r;
      r := [s[i]] + r;
      assert s[i] in r && forall f :: f in later ==> f in r;
    }
    if Complete(s, top) {
      var d: nat :| d <= top && From(s, d, top);
      assert d <= c;
      assert forall k :: c < k <= top ==> HasChange(s, k);
    }
    if enough {
      forall k | c < k <= top ensures HasChange(r, k) {
        assert HasChange(s, k);
        var f :| f in s && !f.whole && f.n == k;
        assert f in r;
      }
      assert c == 0 || HasWhole(r, c);
      assert Reaches(r, c, have, top);
    }
  }

  // Whether the files do not have everything up to `have`, which this device
  // knows: a new device could not get it from there. Then files were deleted, or
  // old ones were put back.
  method Older(s: seq<File>, have: nat) returns (less: bool)
    ensures less <==> forall top: nat :: top >= have ==> !Complete(s, top)
  {
    var c := NewestWhole(s, 0);
    if c >= have {
      assert From(s, c, c);
      assert Complete(s, c);
      return false;
    }
    var b := Unbroken(s, c, have);
    if b { assert From(s, c, have); assert Complete(s, have); }
    else {
      forall top: nat | top >= have ensures !Complete(s, top) {
        if Complete(s, top) {
          var d: nat :| d <= top && From(s, d, top);
          assert d <= c;
        }
      }
    }
    return !b;
  }

  // The numbers that more than one file has. Google should not let that happen,
  // and if it does, a device may have read only one of them.
  method Twice(s: seq<File>) returns (r: seq<nat>)
    ensures forall n :: n in r <==> exists i, j :: 0 <= i < j < |s| && !s[i].whole && !s[j].whole && s[i].n == n && s[j].n == n
  {
    var top := Last(s);
    var seen := new bool[top + 1](_ => false);
    r := [];
    for k := 0 to |s|
      invariant forall n :: 0 <= n <= top ==> (seen[n] <==> exists i :: 0 <= i < k && !s[i].whole && s[i].n == n)
      invariant forall n :: n in r <==> exists i, j :: 0 <= i < j < k && !s[i].whole && !s[j].whole && s[i].n == n && s[j].n == n
    {
      assert s[k] in s;
      if !s[k].whole {
        if seen[s[k].n] { r := r + [s[k].n]; }
        seen[s[k].n] := true;
      }
    }
  }

  // Files that can go: those that an old checkpoint makes unnecessary. Devices
  // that were away for less than `minAge` can still go on with the changes.
  method ToRemove(s: seq<File>, minAge: nat, max: nat) returns (r: seq<File>)
    ensures forall f :: f in r ==> f in s
    // What stays is enough, even if only a part of the files gets removed.
    ensures forall t: seq<File>, top ::
      Complete(s, top) && (forall f :: f in s ==> f.n <= top) && (forall f :: f in s && f !in r ==> f in t) ==> Complete(t, top)
  {
    var c := NewestWhole(s, minAge);
    r := [];
    for i := 0 to |s|
      invariant forall f :: f in r ==> f in s && (f.n < c || (f.n == c && !f.whole))
    {
      if |r| < max && (s[i].n < c || (s[i].n == c && !s[i].whole)) { r := r + [s[i]]; }
    }
    forall t: seq<File>, top | Complete(s, top) && (forall f :: f in s ==> f.n <= top) && (forall f :: f in s && f !in r ==> f in t)
      ensures Complete(t, top)
    {
      var d: nat :| d <= top && From(s, d, top);
      var e := if c > d then c else d;
      assert e == 0 || HasWhole(t, e) by {
        if e > 0 { var f :| f in s && f.whole && f.n == e; assert f !in r; }
      }
      forall k | e < k <= top ensures HasChange(t, k) {
        assert HasChange(s, k);
        var f :| f in s && !f.whole && f.n == k;
        assert f !in r;
      }
      assert From(t, e, top);
    }
  }
}
