include "Rows.dfy"
include "Cost.dfy"

// The log of changes.
//
// Saving compares the outline with the versions that are known, and writes new
// versions of the bullets that are different, all in one change. An outline is
// read back from the versions in all changes.
module History {
  import opened Base
  import opened Outline
  import opened Versions
  import opened Place
  import opened Rows
  import opened Text
  import Sort
  import Cost

  // The number that an item has while the page is open, and its lasting name.
  datatype Name = Name(id: nat, uid: Uid)

  // What a tab knows: `tab` is its own number, chosen at random, and `next`
  // the count for the next bullet that it names. `rows` is the outline that was
  // saved last, with the names `uids`, if nothing else was added since then.
  datatype Log = Log(tab: num, next: num, table: seq<Ver>, names: seq<Name>, rows: seq<Item>, uids: seq<Uid>)

  ghost predicate Named(s: seq<Name>)
  {
    (forall i, j :: 0 <= i < j < |s| ==> s[i].id < s[j].id) &&
    (forall a, b :: a in s && b in s && a.uid == b.uid ==> a == b)
  }

  ghost predicate Unused(tab: num, next: num, u: Uid) { 0 <= u.k <= Max() && (u.tab == tab ==> u.k < next) }

  ghost predicate Good(l: Log)
  {
    GoodTable(l.table) && Named(l.names) && 0 <= l.next <= Max() + 1 &&
    (forall v :: v in l.table ==> Unused(l.tab, l.next, v.id)) &&
    (forall a :: a in l.names ==> Unused(l.tab, l.next, a.uid)) &&
    (|l.rows| > 0 ==> Shown(l.table, l.rows, l.uids) && forall i :: 0 <= i < |l.rows| ==> Name(l.rows[i].id, l.uids[i]) in l.names)
  }

  ghost predicate Shown(t: seq<Ver>, s: seq<Item>, u: seq<Uid>) { |u| == |s| && exists pos :: Shows(t, s, u, pos) }

  function New(tab: num): (l: Log)
    ensures Good(l)
  {
    Log(tab, 0, [], [], [], [])
  }

  // ----- Names -----

  predicate ById(a: Name, b: Name) { a.id < b.id }

  // Each step halves what is left, so a name is found in a logarithm of steps.
  method FindName(s: seq<Name>, id: nat) returns (r: u32, ghost steps: nat)
    requires Named(s) && |s| < 0x8000_0000
    ensures r as int <= |s|
    ensures r as int < |s| ==> s[r].id == id
    ensures r as int == |s| ==> forall a :: a in s ==> a.id != id
    ensures steps <= Cost.Log2(|s|) + 1
  {
    var n := Len(s);
    var a: u32, b: u32 := 0, n;
    steps := 0;
    while a < b
      invariant a <= b <= n
      invariant steps + (if a < b then Cost.Log2((b - a) as int) + 1 else 0) <= Cost.Log2(|s|) + 1
      invariant forall k :: 0 <= k < a as int ==> s[k].id < id
      invariant forall k :: b as int <= k < |s| ==> s[k].id >= id
      decreases b - a
    {
      var m := (a + b) / 2;
      steps := steps + 1;
      ghost var half := (b - a) as int / 2;
      if s[m].id < id { a := m + 1; } else { b := m; }
      Cost.Log2Grows((b - a) as int, half);
    }
    if a < n && s[a].id == id { return a, steps; }
    return n, steps;
  }

  // Names for the rows of an outline. Items that have none get new ones.
  method NameRows(l: Log, s: seq<Item>) returns (names: seq<Name>, u: seq<Uid>, next: num)
    requires Good(l) && Distinct(s) && |s| < 0x8000_0000 && |l.names| < 0x8000_0000
    ensures |u| == |s| && Named(names) && l.next <= next <= Max() + 1
    ensures forall i, j :: 0 <= i < j < |u| ==> u[i] != u[j]
    ensures forall i :: 0 <= i < |s| ==> Name(s[i].id, u[i]) in names
    ensures forall a :: a in l.names ==> a in names
    ensures forall a :: a in names ==> Unused(l.tab, next, a.uid)
    ensures forall i :: 0 <= i < |s| ==> Unused(l.tab, next, u[i])
  {
    expect l.next as int + |s| <= Max() as int, "too many items";
    var n := Len(s);
    var a := new Uid[n](_ => Uid(0, 0));
    var new_: Stack<Name> := Empty;
    next := l.next;
    var i: u32 := 0;
    while i < n
      invariant i <= n && l.next <= next && next as int <= l.next as int + i as int
      invariant forall k :: 0 <= k < i as int ==>
        (Name(s[k].id, a[k]) in l.names || Name(s[k].id, a[k]) in new_.Seq()) && Unused(l.tab, next, a[k])
      invariant forall x :: x in new_.Seq() ==> x.uid.tab == l.tab && l.next <= x.uid.k < next
      invariant forall x :: x in new_.Seq() ==> forall y :: y in l.names ==> y.id != x.id
      invariant forall x :: x in new_.Seq() ==> exists k :: 0 <= k < i as int && s[k].id == x.id
      invariant forall x, y :: x in new_.Seq() && y in new_.Seq() && (x.uid == y.uid || x.id == y.id) ==> x == y
      invariant Sort.Different(new_.Seq())
    {
      var f, _ := FindName(l.names, s[i].id);
      if f as int < |l.names| {
        a[i] := l.names[f].uid;
        assert Name(s[i].id, a[i]) == l.names[f];
      } else {
        a[i] := Uid(l.tab, next);
        ghost var was := new_.Seq();
        new_ := Push(new_, Name(s[i].id, a[i]));
        assert new_.Seq() == was + [Name(s[i].id, a[i])];
        assert forall x :: x in was ==> x in new_.Seq();
        next := next + 1;
      }
      i := i + 1;
    }
    u := a[..];
    names := l.names;
    if new_.Push? {
      assert Sort.Order(ById);
      var more := Sort.Sort(new_.Seq(), ById);
      names := Sort.Join(l.names, more, ById);
      assert multiset(names) == multiset(l.names) + multiset(new_.Seq());
      forall x ensures x in names <==> x in l.names || x in new_.Seq() {
        assert x in names <==> x in multiset(names);
        assert x in l.names <==> x in multiset(l.names);
        assert x in new_.Seq() <==> x in multiset(new_.Seq());
      }
      Sort.JoinDifferent(l.names, new_.Seq(), names);
      forall x, y | 0 <= x < y < |names| ensures names[x].id < names[y].id {
        assert !ById(names[y], names[x]);
        assert names[x] != names[y];
        assert names[x] in names && names[y] in names;
      }
    } else { assert new_.Seq() == []; }
    forall x, y | 0 <= x < y < |u| ensures u[x] != u[y] {
      assert Name(s[x].id, u[x]) in names && Name(s[y].id, u[y]) in names;
      assert s[x].id != s[y].id;
    }
  }

  // ----- Saving -----

  method SameContent(v: Item, x: Item) returns (r: bool)
    requires v.id == 0 && v.depth == 0
    ensures r <==> v == Content(x)
  {
    return v.done == x.done && v.collapsed == x.collapsed && v.text == x.text && v.note == x.note && v.meta == x.meta;
  }

  // A version that says that a bullet was deleted. It keeps nothing of it.
  function Gone(v: Ver, tab: num): Ver { Ver(v.id, v.n + 1, tab, false, None, 0, Item(0, 0, "", "", false, false, [])) }

  // New versions of the rows that are not in the table as they are now.
  method Written(t: seq<Ver>, tab: num, s: seq<Item>, u: seq<Uid>) returns (c: seq<Ver>, ghost pos: seq<num>)
    requires GoodTable(t) && WF(s) && Clean(s) && |u| == |s| < 0x8000_0000 && |t| < 0x8000_0000
    requires forall i, j :: 0 <= i < j < |u| ==> u[i] != u[j]
    requires forall i :: 0 <= i < |u| ==> 0 <= u[i].k <= Max()
    ensures |pos| == |s| && Siblings(s, u, pos)
    ensures GoodVers(c) && Sort.Different(c)
    ensures forall x, y :: x in c && y in c && x.id == y.id ==> x == y
    ensures forall x, y :: x in t && y in c && x.id == y.id ==> Newer(y, x)
    // Each is a row that changed or a bullet that is gone.
    ensures forall v :: v in c ==> v !in t && if v.live then exists i :: 0 <= i < |s| && Is(v, s, u, pos, i) else v.id !in u && exists x :: x in t && x.id == v.id
    // And nothing is missing.
    ensures forall i :: 0 <= i < |s| ==> Listed(c, s, u, pos, i) || (Listed(t, s, u, pos, i) && forall v :: v in c ==> v.id != u[i])
    ensures forall v :: v in t && v.live && v.id !in u ==> exists w :: w in c && w.id == v.id
  {
    var up, found, slots, kept := Compared(t, s, u);
    var at := Positions(up, slots);
    pos := at;
    assert Siblings(s, u, pos) by {
      forall x, y | 0 <= x < y < |s| && Up(s, x) == Up(s, y) ensures Lt(pos[x], u[x], pos[y], u[y]) { assert up[x] == up[y]; }
    }
    var out := RowVers(t, tab, s, u, up, found, at);
    out := GoneVers(t, tab, s, u, at, found, kept, out);
    c := out.Seq();
  }

  // Where each row is in the table, and which entries of the table are rows.
  ghost predicate Found(t: seq<Ver>, u: seq<Uid>, found: seq<u32>, kept: seq<bool>)
  {
    |found| == |u| && |kept| == |t| &&
    (forall k :: 0 <= k < |u| ==>
      if found[k] as int == |t| then forall v :: v in t ==> v.id != u[k]
      else found[k] as int < |t| && t[found[k]].id == u[k] && kept[found[k]]) &&
    (forall j :: 0 <= j < |t| && kept[j] ==> t[j].id in u)
  }

  method Compared(t: seq<Ver>, s: seq<Item>, u: seq<Uid>) returns (up: seq<u32>, found: seq<u32>, sl: seq<Slot>, kept: seq<bool>)
    requires GoodTable(t) && WF(s) && |u| == |s| < 0x8000_0000 && |t| < 0x8000_0000
    ensures |up| == |s| && forall i :: 0 <= i < |s| ==> up[i] as int == Up(s, i)
    ensures Found(t, u, found, kept)
    ensures |sl| == |s| && forall k :: 0 <= k < |s| ==> sl[k].id == u[k] && (sl[k].pos.Some? ==> InRange(sl[k].pos.value))
  {
    var n := Len(s);
    var m := Len(t);
    up := Parents(s);
    var where_ := new u32[n](_ => 0);
    var slots := new Slot[n](_ => Slot(Uid(0, 0), None));
    var used := new bool[m](_ => false);
    var i: u32 := 0;
    while i < n
      invariant i <= n
      invariant forall k :: 0 <= k < i as int ==>
        where_[k] as int <= |t| && slots[k].id == u[k] && (slots[k].pos.Some? ==> InRange(slots[k].pos.value)) &&
        (if where_[k] as int == |t| then forall v :: v in t ==> v.id != u[k] else t[where_[k]].id == u[k] && used[where_[k]])
      invariant forall j :: 0 <= j < |t| && used[j] ==> t[j].id in u
    {
      var f := FindVer(t, u[i]);
      where_[i] := f;
      var p: Option<num> := None;
      if f < m {
        assert t[f] in t;
        used[f] := true;
        if t[f].live && t[f].parent == (if up[i] == 0 then None else Some(u[up[i] - 1])) { p := Some(t[f].pos); }
      }
      slots[i] := Slot(u[i], p);
      i := i + 1;
    }
    found := where_[..];
    kept := used[..];
    sl := slots[..];
  }

  ghost predicate RowsDone(c: seq<Ver>, t: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>, n: nat)
    requires WF(s) && |u| == |s| == |pos| && n <= |s|
  {
    forall k :: 0 <= k < n ==> Listed(c, s, u, pos, k) || (Listed(t, s, u, pos, k) && forall v :: v in c ==> v.id != u[k])
  }

  // New versions of the rows that changed.
  method RowVers(t: seq<Ver>, tab: num, s: seq<Item>, u: seq<Uid>, up: seq<u32>, found: seq<u32>, at: seq<num>) returns (out: Stack<Ver>)
    requires GoodTable(t) && WF(s) && Clean(s) && |u| == |s| == |at| == |up| == |found| < 0x8000_0000 && |t| < 0x8000_0000
    requires forall i, j :: 0 <= i < j < |u| ==> u[i] != u[j]
    requires forall i :: 0 <= i < |u| ==> 0 <= u[i].k <= Max() && InRange(at[i]) && up[i] as int == Up(s, i)
    requires forall k :: 0 <= k < |u| ==>
      if found[k] as int == |t| then forall v :: v in t ==> v.id != u[k] else found[k] as int < |t| && t[found[k]].id == u[k]
    ensures Fresh(out.Seq(), t) && RowsDone(out.Seq(), t, s, u, at, |s|)
    ensures forall v :: v in out.Seq() ==> exists k :: 0 <= k < |s| && Is(v, s, u, at, k)
  {
    var n := Len(s);
    var m := Len(t);
    var i: u32 := 0;
    out := Empty;
    while i < n
      invariant i <= n && Fresh(out.Seq(), t)
      invariant forall v :: v in out.Seq() ==> exists k :: 0 <= k < i as int && Is(v, s, u, at, k)
      invariant RowsDone(out.Seq(), t, s, u, at, i as nat)
    {
      var f := found[i];
      var parent := if up[i] == 0 then None else Some(u[up[i] - 1]);
      var same := false;
      if f < m && t[f].live && t[f].pos == at[i] && t[f].parent == parent {
        assert t[f] in t;
        same := SameContent(t[f].item, s[i]);
      }
      if same {
        assert Is(t[f], s, u, at, i as nat);
        assert Listed(t, s, u, at, i as nat);
      } else {
        OneEach(t);
        var v := Ver(u[i], if f < m then t[f].n + 1 else 1, tab, true, parent, at[i], Content(s[i]));
        assert Is(v, s, u, at, i as nat);
        Add(out, v, t);
        assert forall k :: 0 <= k < i as int && Listed(out.Seq(), s, u, at, k) ==> Listed(Push(out, v).Seq(), s, u, at, k);
        out := Push(out, v);
        assert Listed(out.Seq(), s, u, at, i as nat);
      }
      i := i + 1;
    }
  }

  lemma AddGone(out: Stack<Ver>, v: Ver, t: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>)
    requires Fresh(out.Seq(), t) && GoodVer(v) && (forall x :: x in out.Seq() ==> x.id != v.id)
    requires forall x :: x in t && x.id == v.id ==> Newer(v, x)
    requires WF(s) && |u| == |s| == |pos| && RowsDone(out.Seq(), t, s, u, pos, |s|) && v.id !in u
    ensures Fresh(Push(out, v).Seq(), t) && RowsDone(Push(out, v).Seq(), t, s, u, pos, |s|)
    ensures forall x :: x in Push(out, v).Seq() <==> x in out.Seq() || x == v
  {
    Add(out, v, t);
    forall k | 0 <= k < |s| && Listed(out.Seq(), s, u, pos, k) ensures Listed(Push(out, v).Seq(), s, u, pos, k) {
      var x :| x in out.Seq() && Is(x, s, u, pos, k);
      assert x in Push(out, v).Seq();
    }
  }

  // Versions for the bullets that are gone.
  method GoneVers(t: seq<Ver>, tab: num, ghost s: seq<Item>, ghost u: seq<Uid>, ghost pos: seq<num>, ghost found: seq<u32>, kept: seq<bool>, rows: Stack<Ver>)
    returns (out: Stack<Ver>)
    requires GoodTable(t) && WF(s) && |u| == |s| == |pos| && |t| < 0x8000_0000 && Found(t, u, found, kept)
    requires Fresh(rows.Seq(), t) && RowsDone(rows.Seq(), t, s, u, pos, |s|)
    requires forall v :: v in rows.Seq() ==> exists k :: 0 <= k < |s| && Is(v, s, u, pos, k)
    ensures Fresh(out.Seq(), t) && RowsDone(out.Seq(), t, s, u, pos, |s|)
    ensures forall v :: v in out.Seq() ==>
      if v.live then exists k :: 0 <= k < |s| && Is(v, s, u, pos, k) else v.id !in u && exists x :: x in t && x.id == v.id
    ensures forall v :: v in t && v.live && v.id !in u ==> exists w :: w in out.Seq() && w.id == v.id
  {
    hide RowsDone, Fresh, WF;
    out := rows;
    var m := Len(t);
    var j: u32 := 0;
    while j < m
      invariant j <= m && Fresh(out.Seq(), t)
      invariant forall v :: v in out.Seq() ==> if v.live then exists k :: 0 <= k < |s| && Is(v, s, u, pos, k) else v.id !in u && exists k :: 0 <= k < j as int && t[k].id == v.id
      invariant RowsDone(out.Seq(), t, s, u, pos, |s|)
      invariant forall k :: 0 <= k < j as int && t[k].live && t[k].id !in u ==> exists w :: w in out.Seq() && w.id == t[k].id
    {
      assert t[j] in t;
      if t[j].live && !kept[j] {
        assert t[j].id !in u by {
          if t[j].id in u { var k :| 0 <= k < |u| && u[k] == t[j].id; assert t[found[k]] in t; OneEach(t); }
        }
        var v := Gone(t[j], tab);
        assert v.id == t[j].id;
        AddGone(out, v, t, s, u, pos);
        out := Push(out, v);
      }
      j := j + 1;
    }
    forall v | v in t && v.live && v.id !in u ensures exists w :: w in out.Seq() && w.id == v.id {
      var k :| 0 <= k < |t| && t[k] == v;
    }
  }

  ghost predicate GoodVers(c: seq<Ver>) { forall v :: v in c ==> GoodVer(v) }

  // Versions of different bullets, each newer than the one in t.
  ghost predicate Fresh(c: seq<Ver>, t: seq<Ver>)
  {
    GoodVers(c) && Sort.Different(c) &&
    (forall x, y :: x in c && y in c && x.id == y.id ==> x == y) &&
    (forall x, y :: x in t && y in c && x.id == y.id ==> Newer(y, x) && x != y)
  }

  lemma Add(out: Stack<Ver>, v: Ver, t: seq<Ver>)
    requires Fresh(out.Seq(), t) && GoodVer(v) && forall x :: x in out.Seq() ==> x.id != v.id
    requires forall x :: x in t && x.id == v.id ==> Newer(v, x)
    ensures Push(out, v).Seq() == out.Seq() + [v] && Fresh(Push(out, v).Seq(), t)
    ensures forall x :: x in Push(out, v).Seq() <==> x in out.Seq() || x == v
  {}

  predicate ByName(a: Ver, b: Ver) { Before(a.id, b.id) }

  // ----- After typing -----

  // Most changes are in the text of one item. Then nothing has to be placed.

  lemma SameUp(s: seq<Item>, q: seq<Item>, i: nat)
    requires WF(s) && |s| == |q| && i < |s| && forall k :: 0 <= k < |s| ==> s[k].depth == q[k].depth
    ensures WF(q) && Up(s, i) == Up(q, i)
  {
    if s[i].depth > 0 { SamePrev(s, q, i, s[i].depth - 1); }
  }

  lemma SamePrev(s: seq<Item>, q: seq<Item>, i: nat, d: nat)
    requires WF(s) && WF(q) && |s| == |q| && i < |s| && d <= s[i].depth && forall k :: 0 <= k < |s| ==> s[k].depth == q[k].depth
    ensures PrevAt(s, i, d) == PrevAt(q, i, d)
    decreases i
  {
    if s[i].depth > d { SamePrev(s, q, i - 1, d); }
  }

  // The rows that are different, or None if any is not where it was.
  method Edited(was: seq<Item>, s: seq<Item>) returns (r: Option<seq<u32>>)
    requires |s| < 0x8000_0000
    ensures r.Some? ==> |was| == |s|
    ensures r.Some? ==>
      (forall k :: 0 <= k < |s| ==> s[k].id == was[k].id && s[k].depth == was[k].depth && (s[k] == was[k] || k as u32 in r.value)) &&
      (forall k :: 0 <= k < |r.value| ==> r.value[k] as int < |s|) && Sort.Different(r.value)
  {
    if |was| != |s| { return None; }
    var n := Len(s);
    var out: seq<u32> := [];
    var i: u32 := 0;
    while i < n
      invariant i <= n && forall k :: 0 <= k < |out| ==> out[k] < i
      invariant Sort.Different(out)
      invariant forall k :: 0 <= k < i as int ==> s[k].id == was[k].id && s[k].depth == was[k].depth && (s[k] == was[k] || k as u32 in out)
    {
      if s[i] != was[i] {
        if s[i].id != was[i].id || s[i].depth != was[i].depth || |out| >= 100 { return None; }
        ghost var o := out;
        out := out + [i];
        assert forall x :: x in o ==> x in out;
        assert i in out;
      }
      i := i + 1;
    }
    r := Some(out);
  }

  // The versions d of the rows that were edited, in the order c.
  lemma EachEdited(l: Log, s: seq<Item>, rows: seq<u32>, pos: seq<num>, d: seq<Ver>, c: seq<Ver>)
    requires WF(s) && WF(l.rows) && |l.rows| == |s| == |l.uids| == |pos| && |s| < 0x8000_0000
    requires forall i, j :: 0 <= i < j < |s| ==> l.uids[i] != l.uids[j]
    requires forall k :: 0 <= k < |rows| ==> rows[k] as int < |s|
    requires forall k :: 0 <= k < |s| ==> s[k].depth == l.rows[k].depth && (s[k] == l.rows[k] || k as u32 in rows)
    requires forall k :: 0 <= k < |s| ==> Listed(l.table, l.rows, l.uids, pos, k)
    requires forall v :: v in d ==> exists x :: 0 <= x < |rows| && Is(v, s, l.uids, pos, rows[x] as nat)
    requires forall x :: 0 <= x < |rows| ==> Listed(d, s, l.uids, pos, rows[x] as nat)
    requires Fresh(d, l.table) && multiset(c) == multiset(d) && Sort.Sorted(c, ByName)
    ensures Table(c) && Fresh(c, l.table)
    ensures forall v :: v in c ==> exists k :: 0 <= k < |s| && Is(v, s, l.uids, pos, k)
    ensures forall k :: 0 <= k < |s| ==> Listed(c, s, l.uids, pos, k) || (Listed(l.table, s, l.uids, pos, k) && forall v :: v in c ==> v.id != l.uids[k])
  {
    var t, u := l.table, l.uids;
    assert same: forall v :: v in c <==> v in d by {
      assert forall v :: v in c <==> v in multiset(c);
      assert forall v :: v in d <==> v in multiset(d);
    }
    assert Table(c) && Fresh(c, t) by {
      reveal same;
      Ordered(d, c);
      forall i, k | 0 <= i < k < |c| ensures c[i] != c[k] { assert Before(c[i].id, c[k].id); }
    }
    forall v | v in c ensures exists k :: 0 <= k < |s| && Is(v, s, u, pos, k) {
      reveal same;
      var x :| 0 <= x < |rows| && Is(v, s, u, pos, rows[x] as nat);
    }
    forall k | 0 <= k < |s| ensures Listed(c, s, u, pos, k) || (Listed(t, s, u, pos, k) && forall v :: v in c ==> v.id != u[k]) {
      reveal same;
      if k as u32 in rows {
        var x :| 0 <= x < |rows| && rows[x] == k as u32;
        assert Listed(d, s, u, pos, rows[x] as nat);
        var v :| v in d && Is(v, s, u, pos, k);
        assert v in c;
      } else {
        SameUp(l.rows, s, k);
        assert Listed(t, l.rows, u, pos, k);
        var w :| w in t && Is(w, l.rows, u, pos, k);
        assert Is(w, s, u, pos, k);
        forall v | v in c ensures v.id != u[k] {
          var x :| 0 <= x < |rows| && Is(v, s, u, pos, rows[x] as nat);
          assert rows[x] as int != k;
        }
      }
    }
  }

  // What is known about the versions `out` of the first j rows that were edited.
  ghost predicate Few(out: seq<Ver>, t: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>, rows: seq<u32>, j: nat)
    requires WF(s) && |s| == |u| == |pos| && j <= |rows| && forall k :: 0 <= k < |rows| ==> rows[k] as int < |s|
  {
    Fresh(out, t) &&
    (forall v :: v in out ==> exists x :: 0 <= x < j && Is(v, s, u, pos, rows[x] as nat)) &&
    (forall x :: 0 <= x < j ==> Listed(out, s, u, pos, rows[x] as nat))
  }

  // The new version of row i.
  method EditOne(l: Log, s: seq<Item>, i: u32, ghost pos: seq<num>) returns (v: Ver)
    requires Good(l) && |l.table| < 0x8000_0000 && Shows(l.table, l.rows, l.uids, pos)
    requires WF(s) && |l.rows| == |s| < 0x8000_0000 && Clean(s) && i as int < |s|
    requires s[i].depth == l.rows[i].depth && Up(s, i as nat) == Up(l.rows, i as nat)
    ensures GoodVer(v) && Is(v, s, l.uids, pos, i as nat)
    ensures forall x :: x in l.table && x.id == v.id ==> Newer(v, x)
  {
    var t, u := l.table, l.uids;
    assert Listed(t, l.rows, u, pos, i as nat);
    var f := FindVer(t, u[i]);
    assert t[f] in t;
    OneEach(t);
    assert Is(t[f], l.rows, u, pos, i as nat);
    v := t[f].(n := t[f].n + 1, tab := l.tab, item := Content(s[i]));
  }

  lemma FewMore(out: Stack<Ver>, v: Ver, t: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>, rows: seq<u32>, j: nat)
    requires WF(s) && |s| == |u| == |pos| && j < |rows| && forall k :: 0 <= k < |rows| ==> rows[k] as int < |s|
    requires Few(out.Seq(), t, s, u, pos, rows, j) && Sort.Different(rows)
    requires forall x, y :: 0 <= x < y < |s| ==> u[x] != u[y]
    requires GoodVer(v) && Is(v, s, u, pos, rows[j] as nat) && forall x :: x in t && x.id == v.id ==> Newer(v, x)
    ensures Few(Push(out, v).Seq(), t, s, u, pos, rows, j + 1)
  {
    var was, now := out.Seq(), Push(out, v).Seq();
    forall x | x in was ensures x.id != v.id {
      var y :| 0 <= y < j && Is(x, s, u, pos, rows[y] as nat);
      assert rows[y] != rows[j];
    }
    Add(out, v, t);
    forall w | w in now ensures exists x :: 0 <= x < j + 1 && Is(w, s, u, pos, rows[x] as nat) {
      if w == v { assert Is(w, s, u, pos, rows[j] as nat); }
      else { var x :| 0 <= x < j && Is(w, s, u, pos, rows[x] as nat); }
    }
    forall x | 0 <= x < j + 1 ensures Listed(now, s, u, pos, rows[x] as nat) {
      if x < j {
        assert Listed(was, s, u, pos, rows[x] as nat);
        var w :| w in was && Is(w, s, u, pos, rows[x] as nat);
        assert w in now;
      } else { assert v in now; }
    }
  }

  method SaveEdited(l: Log, s: seq<Item>, rows: seq<u32>, ghost pos: seq<num>) returns (c: seq<Ver>)
    requires Good(l) && |l.table| < 0x8000_0000 && Shows(l.table, l.rows, l.uids, pos)
    requires |l.rows| == |s| < 0x8000_0000 && Clean(s) && Sort.Different(rows)
    requires forall k :: 0 <= k < |rows| ==> rows[k] as int < |s|
    requires forall k :: 0 <= k < |s| ==> s[k].id == l.rows[k].id && s[k].depth == l.rows[k].depth && (s[k] == l.rows[k] || k as u32 in rows)
    ensures WF(s) && Table(c) && Fresh(c, l.table)
    ensures forall v :: v in c ==> exists k :: 0 <= k < |s| && Is(v, s, l.uids, pos, k)
    ensures forall k :: 0 <= k < |s| ==> Listed(c, s, l.uids, pos, k) || (Listed(l.table, s, l.uids, pos, k) && forall v :: v in c ==> v.id != l.uids[k])
  {
    var t, u := l.table, l.uids;
    if |s| > 0 { SameUp(l.rows, s, 0); }
    forall k | 0 <= k < |s| ensures Up(s, k) == Up(l.rows, k) { SameUp(l.rows, s, k); }
    var out: Stack<Ver> := Empty;
    var m := Len(rows);
    var j: u32 := 0;
    while j < m
      invariant j <= m && Few(out.Seq(), t, s, u, pos, rows, j as nat)
    {
      var v := EditOne(l, s, rows[j], pos);
      FewMore(out, v, t, s, u, pos, rows, j as nat);
      out := Push(out, v);
      j := j + 1;
    }
    var d := out.Seq();
    c := Sort.Sort(d, ByName);
    EachEdited(l, s, rows, pos, d, c);
  }

  // Saves an outline in which only the texts and marks of some rows are new.
  method SaveFew(l: Log, s: seq<Item>, rows: seq<u32>) returns (r: Log, change: seq<Ver>, ghost u: seq<Uid>, ghost pos: seq<num>)
    requires Good(l) && |l.table| < 0x8000_0000 && 0 < |l.rows| == |s| < 0x8000_0000 && Clean(s) && Sort.Different(rows)
    requires forall k :: 0 <= k < |rows| ==> rows[k] as int < |s|
    requires forall k :: 0 <= k < |s| ==> s[k].id == l.rows[k].id && s[k].depth == l.rows[k].depth && (s[k] == l.rows[k] || k as u32 in rows)
    ensures Good(r) && r.tab == l.tab && GoodTable(change)
    ensures r.table == Merge(l.table, change)
    // What the log has now is this outline.
    ensures Shows(r.table, s, u, pos)
    ensures forall i :: 0 <= i < |s| ==> Name(s[i].id, u[i]) in r.names
    ensures forall x, y :: x in l.table && y in change && x.id == y.id ==> Newer(y, x)
    ensures forall v :: v in change ==> v !in l.table && if v.live then exists i :: 0 <= i < |s| && Is(v, s, u, pos, i) else v.id !in u
  {
    hide *;
    reveal Good, Shown, GoodTable, Fresh;
    var t := l.table;
    u := l.uids;
    pos :| Shows(t, l.rows, l.uids, pos);
    change := SaveEdited(l, s, rows, pos);
    ghost var c, p := change, pos;
    assert few: forall v :: v in c ==> exists k :: 0 <= k < |s| && Is(v, s, u, p, k);
    assert newer: forall x, y :: x in t && y in c && x.id == y.id ==> Newer(y, x);
    MergeWins(t, change);
    r := l.(table := Merge(t, change), rows := s);
    assert shows: Shows(r.table, s, u, pos) by { reveal Shows; Now(t, change, r.table, s, u, pos); }
    assert names: forall i :: 0 <= i < |s| ==> Name(s[i].id, u[i]) in r.names;
    forall v | v in change ensures Unused(l.tab, l.next, v.id) && GoodVer(v) && v.live && v !in t {
      reveal few, newer, names;
      var i :| 0 <= i < |s| && Is(v, s, u, p, i);
      assert v.live && v.id == u[i] && GoodVer(v) by { reveal *; }
      assert Name(s[i].id, u[i]) in l.names;
      if v in t { assert Newer(v, v); assert false by { reveal *; } }
    }
    forall v | v in r.table ensures Unused(l.tab, l.next, v.id) && GoodVer(v) { assert v in change || v in t; }
    reveal few, newer, shows, names;
  }

  // Saves an outline: the change is what has to be added to the log. If nothing
  // changed, it is empty.
  method Save(l: Log, s: seq<Item>) returns (r: Log, change: seq<Ver>, ghost u: seq<Uid>, ghost pos: seq<num>)
    requires Good(l) && WF(s) && Clean(s) && Distinct(s)
    ensures Good(r) && r.tab == l.tab && GoodTable(change)
    ensures r.table == Merge(l.table, change)
    // What the log has now is this outline.
    ensures Shows(r.table, s, u, pos)
    ensures forall i :: 0 <= i < |s| ==> Name(s[i].id, u[i]) in r.names
    ensures forall x, y :: x in l.table && y in change && x.id == y.id ==> Newer(y, x)
    ensures forall v :: v in change ==> v !in l.table && if v.live then exists i :: 0 <= i < |s| && Is(v, s, u, pos, i) else v.id !in u
  {
    expect |s| < 0x8000_0000 && |l.table| < 0x8000_0000 && |l.names| < 0x8000_0000, "too many items";
    var t := l.table;
    if |l.rows| > 0 {
      var e := Edited(l.rows, s);
      if e.Some? {
        r, change, u, pos := SaveFew(l, s, e.value);
        return;
      }
    }
    r, change, u, pos := SaveAll(l, s);
  }

  // Compares all items, and not only the one that was typed in.
  method SaveAll(l: Log, s: seq<Item>) returns (r: Log, change: seq<Ver>, ghost u: seq<Uid>, ghost pos: seq<num>)
    requires Good(l) && WF(s) && Clean(s) && Distinct(s)
    ensures Good(r) && r.tab == l.tab && GoodTable(change)
    ensures r.table == Merge(l.table, change)
    // What the log has now is this outline.
    ensures Shows(r.table, s, u, pos)
    ensures forall i :: 0 <= i < |s| ==> Name(s[i].id, u[i]) in r.names
    ensures forall x, y :: x in l.table && y in change && x.id == y.id ==> Newer(y, x)
    ensures forall v :: v in change ==> v !in l.table && if v.live then exists i :: 0 <= i < |s| && Is(v, s, u, pos, i) else v.id !in u
    requires |s| < 0x8000_0000 && |l.table| < 0x8000_0000 && |l.names| < 0x8000_0000
  {
    var t := l.table;
    var names, uids, next := NameRows(l, s);
    u := uids;
    var c;
    c, pos := Written(t, l.tab, s, uids);
    change := Sort.Sort(c, ByName);
    assert forall v :: v in change <==> v in c by {
      assert forall v :: v in change <==> v in multiset(change);
      assert forall v :: v in c <==> v in multiset(c);
    }
    Ordered(c, change);
    MergeWins(t, change);
    r := Log(l.tab, next, Merge(t, change), names, s, uids);
    forall v | v in change ensures Unused(l.tab, next, v.id) {
      if v.live { var i :| 0 <= i < |s| && Is(v, s, u, pos, i); }
    }
    forall i | 0 <= i < |s| ensures Listed(change, s, u, pos, i) || (Listed(t, s, u, pos, i) && forall v :: v in change ==> v.id != u[i]) {
      if Listed(c, s, u, pos, i) { var v :| v in c && Is(v, s, u, pos, i); assert v in change; }
    }
    Now(t, change, r.table, s, u, pos);
  }

  // Once the change is added, the table shows the outline.
  lemma Now(t: seq<Ver>, change: seq<Ver>, r: seq<Ver>, s: seq<Item>, u: seq<Uid>, pos: seq<num>)
    requires Table(t) && WF(s) && |u| == |s| == |pos| && Siblings(s, u, pos)
    requires forall i, j :: 0 <= i < j < |u| ==> u[i] != u[j]
    requires forall v :: v in r <==> v in change || (v in t && forall w :: w in change ==> w.id != v.id)
    requires forall v :: v in change && v.live ==> exists i :: 0 <= i < |s| && Is(v, s, u, pos, i)
    requires forall i :: 0 <= i < |s| ==> Listed(change, s, u, pos, i) || (Listed(t, s, u, pos, i) && forall v :: v in change ==> v.id != u[i])
    requires forall v :: v in t && v.live && v.id !in u ==> exists w :: w in change && w.id == v.id
    ensures Shows(r, s, u, pos)
  {
    forall i | 0 <= i < |s| ensures Listed(r, s, u, pos, i) {
      if Listed(change, s, u, pos, i) { var v :| v in change && Is(v, s, u, pos, i); assert v in r; }
      else { var v :| v in t && Is(v, s, u, pos, i); assert v in r; }
    }
    forall v | v in r && v.live ensures v.id in u {
      if v in change { var i :| 0 <= i < |s| && Is(v, s, u, pos, i); }
    }
  }

  lemma Ordered(c: seq<Ver>, r: seq<Ver>)
    requires Sort.Different(c) && Sort.Sorted(r, ByName) && multiset(r) == multiset(c)
    requires forall v :: v in r <==> v in c
    requires forall x, y :: x in c && y in c && x.id == y.id ==> x == y
    ensures Table(r)
  {
    forall v ensures multiset(r)[v] <= 1 { Sort.DifferentOnce(c, v); }
    Sort.OnceDifferent(r);
    forall i, j | 0 <= i < j < |r| ensures Before(r[i].id, r[j].id) {
      assert !ByName(r[j], r[i]);
      assert r[i] in r && r[j] in r;
      assert r[i] != r[j];
    }
  }

  // ----- Reading -----

  predicate CleanVer(v: Ver)
    ensures CleanVer(v) ==> GoodVer(v)
  {
    0 <= v.id.k <= Max() && InRange(v.pos) && v.item.id == 0 && v.item.depth == 0 &&
    (forall k :: 0 <= k < |v.item.text| ==> TextChar(v.item.text[k])) &&
    (forall k :: 0 <= k < |v.item.note| ==> NoteChar(v.item.note[k])) &&
    (forall k :: 0 <= k < |v.item.meta| ==> Key(v.item.meta[k].key)) &&
    (forall k :: 0 <= k < |v.item.meta| ==>
      forall j :: 0 <= j < |v.item.meta[k].value| ==> NoteChar(v.item.meta[k].value[j]))
  }

  // Checks a change or a checkpoint that comes from storage.
  method Sound(c: seq<Ver>) returns (ok: bool)
    ensures ok ==> GoodTable(c)
  {
    var n := Len(c);
    var i: u32 := 0;
    while i < n
      invariant i <= n
      invariant forall x, y :: 0 <= x < y < i as int ==> Before(c[x].id, c[y].id)
      invariant forall x :: 0 <= x < i as int ==> GoodVer(c[x])
    {
      if !CleanVer(c[i]) || (i > 0 && !Before(c[i - 1].id, c[i].id)) { return false; }
      i := i + 1;
    }
    return true;
  }

  // Adds a change, or a checkpoint, that another tab or device wrote.
  method Receive(l: Log, c: seq<Ver>) returns (r: Log)
    requires Good(l) && GoodTable(c)
    ensures Good(r) && r.tab == l.tab && r.next >= l.next && r.names == l.names && r.table == Merge(l.table, c)
  {
    var n := Len(c);
    var next := l.next;
    var i: u32 := 0;
    while i < n
      invariant i <= n && l.next <= next <= Max() + 1
      invariant forall x :: 0 <= x < i as int ==> Unused(l.tab, next, c[x].id)
    {
      assert c[i] in c;
      if c[i].id.tab == l.tab && c[i].id.k >= next { next := c[i].id.k + 1; }
      i := i + 1;
    }
    MergeSafe(l.table, c);
    r := l.(table := Merge(l.table, c), next := next, rows := [], uids := []);
  }

  // The outline that the log has. Its items are numbered from 0. If the log
  // shows a known outline, the result is that one.
  method Open(l: Log, ghost known: bool, ghost s: seq<Item>, ghost u: seq<Uid>, ghost pos: seq<num>)
    returns (r: Log, items: seq<Item>)
    requires Good(l) && (known ==> Shows(l.table, s, u, pos))
    ensures Good(r) && r.table == l.table && r.tab == l.tab && r.next == l.next
    ensures WF(items) && Clean(items) && |r.names| == |items|
    ensures forall k :: 0 <= k < |items| ==> items[k].id == k && r.names[k].id == k
    ensures forall v :: v in l.table && v.live ==> exists k :: 0 <= k < |items| && r.names[k].uid == v.id
    ensures known ==> |items| == |s| && forall k :: 0 <= k < |s| ==> items[k] == s[k].(id := k) && r.names[k].uid == u[k]
  {
    expect |l.table| < 0x8000_0000, "too many items";
    var names;
    items, names := Outlined(l.table, known, s, u, pos);
    r := l.(names := seq(|names|, k requires 0 <= k < |names| => Name(k, names[k])), rows := [], uids := []);
    assert forall k :: 0 <= k < |names| ==> r.names[k] == Name(k, names[k]);
    forall a | a in r.names ensures Unused(l.tab, l.next, a.uid) {
      var k :| 0 <= k < |names| && r.names[k] == a;
      var v :| v in l.table && v.live && v.id == names[k] && Content(v.item) == Content(items[k]);
    }
    forall v | v in l.table && v.live ensures exists k :: 0 <= k < |items| && r.names[k].uid == v.id {
      assert v.id in names;
      var k :| 0 <= k < |names| && names[k] == v.id;
      assert r.names[k].uid == v.id;
    }
  }

  // An outline that is saved and read again is the same outline: every item
  // with its text, note, state, metadata and place.
  method SaveOpen(l: Log, s: seq<Item>) returns (items: seq<Item>)
    requires Good(l) && WF(s) && Clean(s) && Distinct(s)
    ensures |items| == |s| && forall k :: 0 <= k < |s| ==> items[k] == s[k].(id := k)
  {
    var r, c, u, pos := Save(l, s);
    r, items := Open(r, true, s, u, pos);
  }

  // ----- Two tabs at once -----

  // When others wrote first, their change is added, and this tab's change is
  // numbered again so that it wins for the bullets that both changed.
  method Yield(l: Log, others: seq<Ver>, mine: seq<Ver>) returns (r: Log, change: seq<Ver>)
    requires Good(l) && GoodTable(others) && GoodTable(mine)
    ensures Good(r) && r.tab == l.tab && GoodTable(change)
    ensures |change| == |mine| && forall i :: 0 <= i < |mine| ==> change[i] == mine[i].(n := change[i].n)
    ensures r.table == Merge(Merge(l.table, others), change)
    ensures forall v :: v in r.table <==> v in change || (v in Merge(l.table, others) && forall w :: w in change ==> w.id != v.id)
  {
    var m := Receive(l, others);
    expect |m.table| < 0x8000_0000, "too many items";
    change := Rebase(m.table, mine);
    forall v | v in change ensures GoodVer(v) { var i :| 0 <= i < |change| && change[i] == v; assert mine[i] in mine; }
    MergeWins(m.table, change);
    r := Receive(m, change);
  }

  // ----- Checkpoints -----

  // A checkpoint is worth its cost when many changes have to be read, or when
  // they have about as many versions as the outline.
  predicate CheckpointDue(changes: nat, versions: nat, size: nat) { changes >= 500 || versions >= 1000 + size }

  // A tab that has read up to `head` can go on with the changes from `first`
  // on. Otherwise some are gone, and it has to read the checkpoint.
  predicate Follows(head: nat, first: nat) { first <= head + 1 }

  // Changes up to here are not needed when there are checkpoints at `older`
  // and `newer`. The older one stays, in case the newer one is damaged.
  function PurgeUpTo(older: nat, newer: nat): nat { if older < newer then older else newer }

  // ----- Finding a place again -----

  // The item that has the same lasting name in another numbering.
  method Again(from: Log, to: Log, id: nat) returns (r: Option<nat>)
    requires Good(from) && Good(to)
  {
    expect |from.names| < 0x8000_0000, "too many items";
    var f, _ := FindName(from.names, id);
    if f as int == |from.names| { return None; }
    var n := Len(to.names);
    var i: u32 := 0;
    while i < n
    {
      if to.names[i].uid == from.names[f].uid { return Some(to.names[i].id); }
      i := i + 1;
    }
    return None;
  }
}
