include "Tasks.dfy"
include "Names.dfy"

// Mirrors: rows that show an item which is somewhere else in the outline.
//
// A mirror has the reference of its original in its metadata, and a copy of
// the original's text, note and state, so that searching, copying and other
// outliners find them there. What is nested under the original is stored once,
// under the original. After every command, `Mend` makes the copies agree again.
module Mirror {
  import opened Base
  import opened Text
  import opened Outline
  import opened Edits
  import opened Tasks
  import Format
  import Dates
  import Names

  // ----- Originals and mirrors -----

  predicate IsMirror(x: Item) { |x.meta| > 0 && Value(x, MirrorKey()) != "" }
  predicate HasRef(x: Item) { |x.meta| > 0 && Value(x, RefKey()) != "" && !IsMirror(x) }

  predicate AnyMirror(s: seq<Item>, i: nat, e: nat)
    requires i <= e <= |s|
    ensures !AnyMirror(s, i, e) ==> forall k :: i <= k < e ==> !IsMirror(s[k])
    decreases e - i
  {
    if i == e then false else if IsMirror(s[i]) then true else AnyMirror(s, i + 1, e)
  } by method {
    // Machine numbers, because this runs over the whole outline all the time.
    var all := Len(s);
    var n := e as u32;
    var k := i as u32;
    while k < n
      invariant i <= k as int <= e
      invariant AnyMirror(s, i, e) == AnyMirror(s, k as int, e)
      decreases n - k
    {
      if IsMirror(s[k]) { return true; }
      k := k + 1;
    }
    return false;
  }

  // The rows that a mirror can refer to.
  function Originals(s: seq<Item>, i: nat, acc: seq<nat>): (r: seq<nat>)
    requires i <= |s|
    requires forall k :: 0 <= k < |acc| ==> acc[k] < |s| && HasRef(s[acc[k]])
    ensures forall k :: 0 <= k < |r| ==> r[k] < |s| && HasRef(s[r[k]])
    decreases |s| - i
  {
    if i == |s| then acc else Originals(s, i + 1, if HasRef(s[i]) then acc + [i] else acc)
  } by method {
    var n := Len(s);
    var k := i as u32;
    var out: seq<nat> := acc;
    while k < n
      invariant i <= k as int <= |s|
      invariant forall j :: 0 <= j < |out| ==> 0 <= out[j] < |s| && HasRef(s[out[j]])
      invariant Originals(s, i, acc) == Originals(s, k as int, out)
      decreases n - k
    {
      if HasRef(s[k]) { out := out + [k as nat]; }
      k := k + 1;
    }
    return out;
  }

  ghost predicate Rows(s: seq<Item>, os: seq<nat>) { forall k :: 0 <= k < |os| ==> os[k] < |s| && HasRef(s[os[k]]) }

  function Lookup(s: seq<Item>, os: seq<nat>, ref: string, i: nat): (r: Option<nat>)
    requires i <= |os| && Rows(s, os)
    ensures r.Some? ==> r.value < |s| && HasRef(s[r.value]) && Value(s[r.value], RefKey()) == ref
    decreases |os| - i
  {
    if i == |os| then None else if Value(s[os[i]], RefKey()) == ref then Some(os[i]) else Lookup(s, os, ref, i + 1)
  }

  function Target(s: seq<Item>, os: seq<nat>, k: nat): (r: Option<nat>)
    requires k < |s| && Rows(s, os)
    ensures r.Some? ==> r.value < |s| && r.value != k && IsMirror(s[k]) && !IsMirror(s[r.value])
  {
    if IsMirror(s[k]) then Lookup(s, os, Value(s[k], MirrorKey()), 0) else None
  }

  // ----- Looking for many originals -----

  // `Lookup` goes through all originals. Where that is done for every mirror, a
  // table takes its place. It is made once, and finds the same.
  ghost predicate Agrees(t: Names.Table, s: seq<Item>, os: seq<nat>, i: nat)
    requires i <= |os| && Rows(s, os)
  { forall ref: string :: ref != "" ==> Names.Get(t, ref, 0) == Lookup(s, os, ref, i) }

  method Tabled(s: seq<Item>, os: seq<nat>) returns (t: Names.Table)
    requires Rows(s, os)
    ensures Agrees(t, s, os, 0)
  {
    t := Names.Nil;
    var i: nat := |os|;
    while i > 0
      invariant i <= |os| && Agrees(t, s, os, i)
    {
      i := i - 1;
      var name := Value(s[os[i]], RefKey());
      forall ref: string | ref != "" ensures Names.Get(Names.Put(t, name, 0, os[i]), ref, 0) == Lookup(s, os, ref, i) {
        Names.GetPut(t, name, 0, os[i], ref);
      }
      t := Names.Put(t, name, 0, os[i]);
    }
  }

  function TargetIn(s: seq<Item>, ghost os: seq<nat>, t: Names.Table, k: nat): (r: Option<nat>)
    requires k < |s| && Rows(s, os) && Agrees(t, s, os, 0)
    ensures r == Target(s, os, k)
  { if IsMirror(s[k]) then Names.Get(t, Value(s[k], MirrorKey()), 0) else None }

  // The table stays right while the originals keep their references.
  lemma AgreesStill(t: Names.Table, s: seq<Item>, q: seq<Item>, os: seq<nat>)
    requires Rows(s, os) && Rows(q, os) && Agrees(t, s, os, 0)
    requires forall k :: 0 <= k < |os| ==> Value(q[os[k]], RefKey()) == Value(s[os[k]], RefKey())
    ensures Agrees(t, q, os, 0)
  {
    forall ref: string | ref != "" ensures Lookup(q, os, ref, 0) == Lookup(s, os, ref, 0) { StillFound(s, q, os, ref, 0); }
  }

  lemma StillFound(s: seq<Item>, q: seq<Item>, os: seq<nat>, ref: string, i: nat)
    requires i <= |os| && Rows(s, os) && Rows(q, os)
    requires forall k :: 0 <= k < |os| ==> Value(q[os[k]], RefKey()) == Value(s[os[k]], RefKey())
    ensures Lookup(q, os, ref, i) == Lookup(s, os, ref, i)
    decreases |os| - i
  { if i < |os| { StillFound(s, q, os, ref, i + 1); } }

  // The row of the item that row k shows, if row k is a mirror.
  function TargetOf(s: seq<Item>, k: nat): (r: Option<nat>)
    requires k < |s|
    ensures r.Some? ==> r.value < |s| && r.value != k && IsMirror(s[k]) && !IsMirror(s[r.value])
  {
    if IsMirror(s[k]) then Target(s, Originals(s, 0, []), k) else None
  }

  // The item that an identifier stands for: the original in case of a mirror.
  function OwnId(s: seq<Item>, id: nat): nat
  {
    var i := IndexOf(s, id);
    if i == |s| then id else match TargetOf(s, i) case Some(j) => s[j].id case None => id
  }

  // Whether another row shows row i.
  predicate Mirrored(s: seq<Item>, i: nat)
    requires i < |s|
  {
    HasRef(s[i]) && var ref := Value(s[i], RefKey()); exists k :: 0 <= k < |s| && IsMirror(s[k]) && Value(s[k], MirrorKey()) == ref
  }

  // A new mirror of an item. A mirror of a mirror shows the same original.
  function NewMirror(x: Item, depth: nat): (r: Item)
    requires CleanItem(x)
    ensures CleanItem(r) && r.depth == depth && r.id == x.id
  {
    var ref := if IsMirror(x) then Value(x, MirrorKey()) else Value(x, RefKey());
    var style := Value(x, Format.FormatKey());
    ValueClean(x, RefKey());
    ValueClean(x, MirrorKey());
    ValueClean(x, Format.FormatKey());
    x.(depth := depth, meta := (if ref == "" then [] else [Pair(MirrorKey(), ref)])
                               + (if style == "" then [] else [Pair(Format.FormatKey(), style)]))
  }

  lemma ValueClean(x: Item, k: string)
    requires CleanItem(x)
    ensures CleanNote(Value(x, k))
  {}

  // ----- What a mirror shows -----

  datatype Look = Look(text: string, note: string, done: bool, style: string, session: string)

  ghost predicate CleanLook(l: Look) { CleanText(l.text) && CleanNote(l.note) && CleanNote(l.style) && CleanNote(l.session) }

  function LookOf(x: Item): (r: Look)
    ensures CleanItem(x) ==> CleanLook(r)
  {
    Look(x.text, x.note, x.done, Value(x, Format.FormatKey()), Value(x, SessionKey()))
  }

  function PutOr(m: Meta, k: string, v: string): (r: Meta)
    ensures CleanMeta(m) && Key(k) && CleanNote(v) ==> CleanMeta(r)
    ensures (match Get(r, k) case Some(w) => w case None => "") == v
    ensures forall j :: j != k ==> Get(r, j) == Get(m, j)
  {
    if v == "" then Drop(m, k) else Put(m, k, v)
  }

  function WithLook(x: Item, l: Look): (r: Item)
    requires CleanItem(x) && CleanLook(l)
    ensures CleanItem(r) && r.id == x.id && r.depth == x.depth && r.collapsed == x.collapsed
    ensures LookOf(r) == l
    ensures IsMirror(r) == IsMirror(x) && HasRef(r) == HasRef(x)
    ensures forall k :: k != Format.FormatKey() && k != SessionKey() ==> Value(r, k) == Value(x, k)
  {
    if LookOf(x) == l then x
    else
      var r := x.(text := l.text, note := l.note, done := l.done,
                  meta := PutOr(PutOr(x.meta, Format.FormatKey(), l.style), SessionKey(), l.session));
      KeysDiffer();
      assert forall k :: k != Format.FormatKey() && k != SessionKey() ==> Value(r, k) == Value(x, k);
      EmptyMeta(x);
      EmptyMeta(r);
      r
  }

  lemma EmptyMeta(x: Item)
    ensures |x.meta| == 0 ==> forall k :: Value(x, k) == ""
  {}

  lemma KeysDiffer()
    ensures Format.FormatKey() != SessionKey()
    ensures MirrorKey() != Format.FormatKey() && MirrorKey() != SessionKey() && MirrorKey() != RefKey()
    ensures RefKey() != Format.FormatKey() && RefKey() != SessionKey()
  {
    assert Format.FormatKey()[0] == 'f';
    assert MirrorKey()[0] == 'm';
    assert SessionKey()[4] == 's';
    assert RefKey()[4] == 'r';
    assert SessionKey()[0] == 'o' && RefKey()[0] == 'o';
  }

  // ----- Making copies agree -----

  // Every mirror shows an item that exists, with the same text, note and state.
  ghost predicate Synced(s: seq<Item>)
  {
    forall k :: 0 <= k < |s| && IsMirror(s[k]) ==>
      TargetOf(s, k).Some? && LookOf(s[k]) == LookOf(s[TargetOf(s, k).value])
  }

  // A mirror whose original does not exist is an ordinary item.
  function Unlinked(x: Item): (r: Item)
    requires CleanItem(x)
    ensures CleanItem(r) && r.id == x.id && r.depth == x.depth
    ensures !IsMirror(r) && !HasRef(r)
  {
    x.(meta := Drop(Drop(x.meta, MirrorKey()), RefKey()))
  }

  function Synced1(s: seq<Item>, os: seq<nat>, k: nat): (r: Item)
    requires k < |s| && Rows(s, os) && Clean(s)
    ensures CleanItem(r) && r.id == s[k].id && r.depth == s[k].depth
    ensures !IsMirror(s[k]) ==> r == s[k]
  {
    if !IsMirror(s[k]) then s[k]
    else match Target(s, os, k)
      case None => Unlinked(s[k])
      case Some(j) => WithLook(s[k], LookOf(s[j]))
  }

  function SyncedIn(s: seq<Item>, ghost os: seq<nat>, t: Names.Table, k: nat): (r: Item)
    requires k < |s| && Rows(s, os) && Clean(s) && Agrees(t, s, os, 0)
    ensures r == Synced1(s, os, k)
  {
    if !IsMirror(s[k]) then s[k]
    else match TargetIn(s, os, t, k)
      case None => Unlinked(s[k])
      case Some(j) => WithLook(s[k], LookOf(s[j]))
  }

  // Gives every mirror what its original has. Originals do not change.
  function Sync(d: Doc): (r: Doc)
    requires Valid(d)
    ensures Valid(r) && |r.items| == |d.items| && r.next == d.next
    ensures forall k :: 0 <= k < |d.items| && !IsMirror(d.items[k]) ==> r.items[k] == d.items[k]
    ensures Synced(r.items)
  {
    var s := d.items;
    if !AnyMirror(s, 0, |s|) then d
    else
      var os := Originals(s, 0, []);
      var r := d.(items := seq(|s|, k requires 0 <= k < |s| => Synced1(s, os, k)));
      SyncSpec(d, os, r);
      r
  } by method {
    var s := d.items;
    if !AnyMirror(s, 0, |s|) { return d; }
    var os := Originals(s, 0, []);
    var t := Tabled(s, os);
    var q := seq(|s|, k requires 0 <= k < |s| => SyncedIn(s, os, t, k));
    assert q == seq(|s|, k requires 0 <= k < |s| => Synced1(s, os, k));
    return d.(items := q);
  }

  lemma SyncSpec(d: Doc, os: seq<nat>, r: Doc)
    requires Valid(d) && os == Originals(d.items, 0, []) && r.next == d.next && |r.items| == |d.items|
    requires forall k :: 0 <= k < |d.items| ==> r.items[k] == Synced1(d.items, os, k)
    ensures Valid(r) && Synced(r.items)
  {
    var s, q := d.items, r.items;
    KeysDiffer();
    forall k | 0 <= k < |s| ensures HasRef(q[k]) == HasRef(s[k]) && (HasRef(s[k]) ==> q[k] == s[k]) {}
    SameOriginals(s, q, 0, []);
    forall k | 0 <= k < |q| && IsMirror(q[k])
      ensures TargetOf(q, k).Some? && LookOf(q[k]) == LookOf(q[TargetOf(q, k).value])
    {
      assert IsMirror(s[k]);
      assert Target(s, os, k).Some?;
      SameLookup(s, q, os, Value(s[k], MirrorKey()), 0);
    }
  }

  lemma SameOriginals(s: seq<Item>, q: seq<Item>, i: nat, acc: seq<nat>)
    requires |s| == |q| && i <= |s|
    requires forall k :: 0 <= k < |s| ==> HasRef(q[k]) == HasRef(s[k])
    requires forall k :: 0 <= k < |acc| ==> acc[k] < |s| && HasRef(s[acc[k]])
    ensures Originals(s, i, acc) == Originals(q, i, acc)
    decreases |s| - i
  {
    if i < |s| { SameOriginals(s, q, i + 1, if HasRef(s[i]) then acc + [i] else acc); }
  }

  lemma SameLookup(s: seq<Item>, q: seq<Item>, os: seq<nat>, ref: string, i: nat)
    requires |s| == |q| && i <= |os| && Rows(s, os) && Rows(q, os)
    requires forall k :: 0 <= k < |s| && HasRef(s[k]) ==> q[k] == s[k]
    ensures Lookup(s, os, ref, i) == Lookup(q, os, ref, i)
    decreases |os| - i
  {
    if i < |os| { SameLookup(s, q, os, ref, i + 1); }
  }

  // ----- After a command -----

  // A command that changed a mirror changes its original instead.
  function Push(before: seq<Item>, d: Doc, os: seq<nat>, k: nat): (r: Doc)
    requires Valid(d) && k <= |d.items| && Rows(d.items, os)
    ensures Valid(r)
    decreases |d.items| - k
  {
    var s := d.items;
    if k == |s| then d
    else if !IsMirror(s[k]) then Push(before, d, os, k + 1)
    else match Target(s, os, k)
      case None => Push(before, d, os, k + 1)
      case Some(j) =>
        if LookOf(s[k]) == LookOf(s[j]) then Push(before, d, os, k + 1)
        else
          var o, p := IndexOf(before, s[k].id), IndexOf(before, s[j].id);
          if o < |before| && p < |before| && LookOf(before[o]) != LookOf(s[k]) && LookOf(before[p]) == LookOf(s[j])
          then Push(before, SetItem(d, j, WithLook(s[j], LookOf(s[k]))), os, k + 1)
          else Push(before, d, os, k + 1)
  } by method {
    var t := Tabled(d.items, os);
    var i: nat := k;
    r := d;
    while i < |r.items|
      invariant Valid(r) && i <= |r.items| && Rows(r.items, os) && Agrees(t, r.items, os, 0)
      invariant Push(before, r, os, i) == Push(before, d, os, k)
      decreases |r.items| - i
    {
      var s := r.items;
      var j := TargetIn(s, os, t, i);
      if j.Some? && LookOf(s[i]) != LookOf(s[j.value]) {
        var o, p := IndexOf(before, s[i].id), IndexOf(before, s[j.value].id);
        if o < |before| && p < |before| && LookOf(before[o]) != LookOf(s[i]) && LookOf(before[p]) == LookOf(s[j.value]) {
          r := SetItem(r, j.value, WithLook(s[j.value], LookOf(s[i])));
          KeysDiffer();
          AgreesStill(t, s, r.items, os);
        }
      }
      i := i + 1;
    }
  }

  // Items that were put under a mirror become children of its original. If the
  // original is among them, they become siblings of the mirror.
  function Lift(d: Doc, k: nat): (r: Doc)
    requires Valid(d)
    ensures Valid(r)
    decreases |d.items| - k
  {
    var s := d.items;
    if k >= |s| then d
    else if !IsMirror(s[k]) || End(s, k) == k + 1 then Lift(d, k + 1)
    else match TargetOf(s, k)
      case None => Lift(d, k + 1)
      case Some(j) =>
        var b, e := k + 1, End(s, k);
        assert s[b].depth == s[k].depth + 1;
        assert Block(s, b, e);
        RemoveWF(s, b, e);
        var rest := Remove(s, b, e);
        if b <= j < e then Lift(Move(d, b, e, b, s[k].depth), k + 1)
        else
          var j' := if j < b then j else j - (e - b);
          assert rest[j'] == s[j];
          Lift(Move(d, b, e, End(rest, j'), rest[j'].depth + 1), k + 1)
  }

  // The mirror that an item was put under, by identifier.
  function MirrorOver(s: seq<Item>, id: nat): Option<nat>
    requires WF(s)
  {
    var i := IndexOf(s, id);
    if i == |s| then None else MirrorUp(s, i)
  }

  function MirrorUp(s: seq<Item>, i: nat): Option<nat>
    requires WF(s) && i < |s|
    decreases i
  {
    if s[i].depth == 0 then None
    else
      var p := Parent(s, i);
      match TargetOf(s, p)
      case Some(j) => if p <= j < End(s, p) then None else Some(s[p].id)
      case None => MirrorUp(s, p)
  }

  // The first row of the old outline that is gone while a mirror of it is left.
  function Lost(before: seq<Item>, was: seq<nat>, s: seq<Item>, os: seq<nat>, k: nat, best: Option<(nat, nat)>): (r: Option<(nat, nat)>)
    requires Rows(before, was) && Rows(s, os) && k <= |s|
    requires best.Some? ==> best.value.0 < |before| && best.value.1 < |s|
    ensures r.Some? ==> r.value.0 < |before| && r.value.1 < |s|
    decreases |s| - k
  {
    if k == |s| then best
    else if !IsMirror(s[k]) || Target(s, os, k).Some? then Lost(before, was, s, os, k + 1, best)
    else match Lookup(before, was, Value(s[k], MirrorKey()), 0)
      case None => Lost(before, was, s, os, k + 1, best)
      case Some(j) => Lost(before, was, s, os, k + 1, if best.Some? && best.value.0 <= j then best else Some((j, k)))
  }

  function LostIn(before: seq<Item>, ghost was: seq<nat>, tw: Names.Table, s: seq<Item>, ghost os: seq<nat>, t: Names.Table, k: nat, best: Option<(nat, nat)>): (r: Option<(nat, nat)>)
    requires Rows(before, was) && Rows(s, os) && k <= |s| && Agrees(tw, before, was, 0) && Agrees(t, s, os, 0)
    requires best.Some? ==> best.value.0 < |before| && best.value.1 < |s|
    ensures r == Lost(before, was, s, os, k, best)
    decreases |s| - k
  {
    if k == |s| then best
    else if !IsMirror(s[k]) || TargetIn(s, os, t, k).Some? then LostIn(before, was, tw, s, os, t, k + 1, best)
    else match Names.Get(tw, Value(s[k], MirrorKey()), 0)
      case None => LostIn(before, was, tw, s, os, t, k + 1, best)
      case Some(j) => LostIn(before, was, tw, s, os, t, k + 1, if best.Some? && best.value.0 <= j then best else Some((j, k)))
  }

  // When an original is deleted and a mirror of it is left, that mirror takes
  // its place, with everything that was nested under it.
  function Promote(before: Doc, d: Doc, tries: nat): (r: Doc)
    requires Valid(before) && Valid(d)
    ensures Valid(r)
    decreases tries
  {
    var s := d.items;
    var os := Originals(s, 0, []);
    if tries == 0 then d
    else match Lost(before.items, Originals(before.items, 0, []), s, os, 0, None)
      case None => d
      case Some((j, k)) => Promote(before, TakePlace(before, d, j, k), tries - 1)
  } by method {
    var was := Originals(before.items, 0, []);
    var tw := Tabled(before.items, was);
    var n: nat := tries;
    r := d;
    while n > 0
      invariant Valid(r) && n <= tries && Promote(before, r, n) == Promote(before, d, tries)
    {
      var os := Originals(r.items, 0, []);
      var t := Tabled(r.items, os);
      match LostIn(before.items, was, tw, r.items, os, t, 0, None)
      case None => return r;
      case Some(at) => r := TakePlace(before, r, at.0, at.1);
      n := n - 1;
    }
  }

  function TakePlace(before: Doc, d: Doc, j: nat, k: nat): (r: Doc)
    requires Valid(before) && Valid(d) && j < |before.items| && k < |d.items|
    ensures Valid(r)
  {
    var x := before.items[j].(id := d.items[k].id, depth := d.items[k].depth, collapsed := d.items[k].collapsed);
    var d1 := SetItem(d, k, x);
    var kids := Under(before.items, j, x.depth + 1);
    if |kids| == 0 then d1 else AddRows(d1, k + 1, kids)
  }

  // Everything that is nested under row j, moved to a depth.
  function Under(s: seq<Item>, j: nat, depth: nat): (r: seq<Item>)
    requires WF(s) && Clean(s) && j < |s|
    ensures |r| == End(s, j) - j - 1
    ensures |r| > 0 ==> Loose(r, depth) && Clean(r) && r == Shift(s[j + 1..End(s, j)], depth)
  {
    var e := End(s, j);
    if e == j + 1 then []
    else
      var kids := s[j + 1..e];
      assert Loose(kids, s[j].depth + 1);
      ShiftLoose(kids, depth);
      var r := Shift(kids, depth);
      assert Clean(r) by { forall i | 0 <= i < |r| ensures CleanItem(r[i]) { assert CleanItem(s[j + 1 + i]); } }
      r
  }

  // Items without what depends on their place.
  ghost function Plain(s: seq<Item>): seq<Item> { seq(|s|, i requires 0 <= i < |s| => Bare(s[i]).(id := 0)) }

  // The item is there again, and so is everything that was nested under it.
  lemma TakePlaceKeeps(before: Doc, d: Doc, j: nat, k: nat)
    requires Valid(before) && Valid(d) && j < |before.items| && k < |d.items|
    ensures var r := TakePlace(before, d, j, k).items;
            var e := End(before.items, j);
            |r| == |d.items| + (e - j - 1) &&
            Plain(r[k..k + (e - j)]) == Plain(before.items[j..e])
  {
    var e := End(before.items, j);
    var kids := Under(before.items, j, d.items[k].depth + 1);
    var r := TakePlace(before, d, j, k).items;
    if |kids| > 0 {
      var added := Renumber(kids, d.next);
      assert r[k + 1..k + 1 + |kids|] == added;
      assert Plain(added) == Plain(before.items[j + 1..e]);
      assert r[k..k + (e - j)] == [r[k]] + added;
    }
    assert before.items[j..e] == [before.items[j]] + before.items[j + 1..e];
  }

  // The rows of a run that is cut. An item that is left somewhere else as a
  // mirror goes on there, so the clipboard gets a mirror of it.
  function Taken(s: seq<Item>, b: nat, e: nat, i: nat, acc: seq<Item>): (r: seq<Item>)
    requires Block(s, b, e) && WF(s) && Clean(s) && b <= i <= e
    requires Clean(acc) && (if i == b then acc == [] else Loose(acc, s[b].depth))
    requires i > b && i < e ==> s[i].depth <= acc[|acc| - 1].depth + 1
    ensures Loose(r, s[b].depth) && Clean(r)
    decreases e - i
  {
    if i == e then acc
    else
      var away := HasRef(s[i]) && MirrorOutside(s, b, e, Value(s[i], RefKey()), 0);
      var row := if away then NewMirror(s[i], s[i].depth) else s[i];
      var next := if away then End(s, i) else i + 1;
      if next >= e then acc + [row] else Taken(s, b, e, next, acc + [row])
  }

  predicate MirrorOutside(s: seq<Item>, b: nat, e: nat, ref: string, i: nat)
    decreases |s| - i
  {
    if i >= |s| then false
    else if !(b <= i < e) && IsMirror(s[i]) && Value(s[i], MirrorKey()) == ref then true
    else MirrorOutside(s, b, e, ref, i + 1)
  }

  // Makes the outline whole again after a command changed `old` to `d`.
  function Mend(before: Doc, d: Doc): (r: Doc)
    requires Valid(before) && Valid(d)
    ensures Valid(r)
    ensures Synced(r.items)
  {
    if !AnyMirror(d.items, 0, |d.items|) then d
    else
      var lifted := Lift(Promote(before, d, |d.items|), 0);
      Sync(Push(before.items, lifted, Originals(lifted.items, 0, []), 0))
  }

  // ----- Timed lists -----

  // A mirror in a timed list is one task: the item that it shows. Its time is
  // on that item. If the list has the item itself, or an earlier mirror of it,
  // the mirror does not count.
  predicate Counts(s: seq<Item>, os: seq<nat>, l: nat, e: nat, k: nat)
    requires l < k < e <= |s| && Rows(s, os)
  {
    match Target(s, os, k)
    case None => false
    case Some(j) => !(l <= j < e) && !Shows(s, os, l + 1, k, j)
  }

  predicate Shows(s: seq<Item>, os: seq<nat>, i: nat, k: nat, j: nat)
    requires i <= k <= |s| && Rows(s, os)
    ensures Shows(s, os, i, k, j) <==> exists n :: i <= n < k && Target(s, os, n) == Some(j)
    decreases k - i
  {
    if i == k then false else if Target(s, os, i) == Some(j) then true else Shows(s, os, i + 1, k, j)
  }

  function StandIn(s: seq<Item>, os: seq<nat>, l: nat, e: nat, k: nat): (r: Item)
    requires l < k < e <= |s| && Rows(s, os)
    ensures r.depth == s[k].depth
  {
    if !IsMirror(s[k]) then s[k]
    else if !Counts(s, os, l, e, k) then s[k].(text := "", meta := [])
    else
      var j := Target(s, os, k).value;
      s[j].(depth := s[k].depth,
            meta := Put(Put(Put(s[j].meta, SingleKey(), "yes"), MsKey(), Dates.NatText(Total(s, MsKey(), j))),
                        BreaksKey(), Dates.NatText(Total(s, BreaksKey(), j))))
  }

  // The outline as the timed list at row l sees it.
  function Stand(s: seq<Item>, l: nat): (r: seq<Item>)
    requires l < |s|
    ensures |r| == |s|
    ensures forall k :: 0 <= k < |s| ==> r[k].depth == s[k].depth
    ensures WF(s) ==> WF(r)
    ensures forall k :: 0 <= k <= l ==> r[k] == s[k]
  {
    var e := End(s, l);
    if !AnyMirror(s, l + 1, e) then s
    else
      var os := Originals(s, 0, []);
      seq(|s|, k requires 0 <= k < |s| => if l < k < e then StandIn(s, os, l, e, k) else s[k])
  }

  // No item counts twice in a timed list, however many mirrors it has there.
  lemma CountedOnce(s: seq<Item>, l: nat, a: nat, b: nat)
    requires l < |s| && Distinct(s)
    requires l < a < b < End(s, l)
    requires Named(Stand(s, l)[a]) && Named(Stand(s, l)[b])
    ensures Stand(s, l)[a].id != Stand(s, l)[b].id
  {
    var e := End(s, l);
    var os := Originals(s, 0, []);
    if AnyMirror(s, l + 1, e) {
      assert Stand(s, l)[a] == StandIn(s, os, l, e, a);
      assert Stand(s, l)[b] == StandIn(s, os, l, e, b);
      if IsMirror(s[a]) && IsMirror(s[b]) {
        var i, j := Target(s, os, a).value, Target(s, os, b).value;
        assert i != j;
      }
    }
  }
}
