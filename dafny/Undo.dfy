include "Rows.dfy"
include "Format.dfy"

// Undo on the log.
//
// A step is what one command of this tab changed: for each item, the version
// before and the one after. Taking a step back writes new versions, like any
// other change. What someone else changed since then stays: only the parts of
// an item that are still as the step left them go back.
module Undo {
  import opened Base
  import opened Outline
  import opened Versions
  import opened Rows
  import opened Text
  import Format

  // `was` is not live for an item that the step made.
  datatype Edit = Edit(was: Ver, now: Ver)

  ghost predicate GoodEdit(e: Edit) { GoodVer(e.was) && GoodVer(e.now) && e.was.id == e.now.id }
  ghost predicate GoodStep(s: seq<Edit>)
  {
    (forall e :: e in s ==> GoodEdit(e)) && forall i, j :: 0 <= i < j < |s| ==> Before(s[i].now.id, s[j].now.id)
  }

  function Turned(e: Edit): Edit { Edit(e.now, e.was) }

  // ----- One item -----

  // Whether two versions say the same.
  predicate Alike(a: Ver, b: Ver)
  {
    a.live == b.live && (a.live ==> a.parent == b.parent && a.pos == b.pos && a.item == b.item)
  }

  // A part goes back if the step changed it, and nobody did since.
  predicate Goes<T(==)>(was: T, now: T, cur: T) { was != now && cur == now }
  function Part<T(==)>(was: T, now: T, cur: T): T { if Goes(was, now, cur) then was else cur }

  function Keys(m: Meta): (r: seq<string>)
    ensures forall p :: p in m ==> p.key in r
    ensures forall k :: k in r ==> exists p :: p in m && p.key == k
  {
    if |m| == 0 then [] else [m[0].key] + Keys(m[1..])
  }

  function SetKey(m: Meta, k: string, v: Option<string>): Meta
  {
    match v case Some(w) => Put(m, k, w) case None => Drop(m, k)
  }

  // Each key on its own, except for the styles, which belong to the text.
  function MetaBack(was: Meta, now: Meta, cur: Meta, keys: seq<string>): (r: Meta)
    requires CleanMeta(was) && CleanMeta(cur) && forall k :: k in keys ==> Key(k)
    ensures CleanMeta(r)
    ensures forall k :: Get(r, k) == if k in keys && k != Format.FormatKey() then Part(Get(was, k), Get(now, k), Get(cur, k)) else Get(cur, k)
  {
    if |keys| == 0 then cur
    else
      var rest := MetaBack(was, now, cur, keys[1..]);
      var k := keys[0];
      if k != Format.FormatKey() && Goes(Get(was, k), Get(now, k), Get(cur, k)) then
        assert Get(was, k).Some? ==> CleanNote(Get(was, k).value);
        assert CleanMeta(SetKey(rest, k, Get(was, k)));
        SetKey(rest, k, Get(was, k))
      else rest
  }

  // The text with its styles.
  function Styled(x: Item): (string, Option<string>) { (x.text, Get(x.meta, Format.FormatKey())) }

  function ItemBack(was: Item, now: Item, cur: Item): (r: Item)
    requires CleanItem(was) && CleanItem(now) && CleanItem(cur)
    ensures CleanItem(r) && r.id == cur.id && r.depth == cur.depth
    ensures Styled(r) == Part(Styled(was), Styled(now), Styled(cur))
    ensures r.note == Part(was.note, now.note, cur.note) && r.done == Part(was.done, now.done, cur.done)
    ensures r.collapsed == Part(was.collapsed, now.collapsed, cur.collapsed)
    ensures forall k :: k != Format.FormatKey() ==> Get(r.meta, k) == Part(Get(was.meta, k), Get(now.meta, k), Get(cur.meta, k))
  {
    var keys := Keys(was.meta) + Keys(now.meta);
    var m := MetaBack(was.meta, now.meta, cur.meta, keys);
    NoKey(was.meta); NoKey(now.meta);
    var t := Part(Styled(was), Styled(now), Styled(cur));
    var m' := if Goes(Styled(was), Styled(now), Styled(cur)) then SetKey(m, Format.FormatKey(), t.1) else m;
    assert Key(Format.FormatKey());
    Item(cur.id, cur.depth, t.0, Part(was.note, now.note, cur.note), Part(was.done, now.done, cur.done),
         Part(was.collapsed, now.collapsed, cur.collapsed), m')
  }

  lemma NoKey(m: Meta)
    ensures forall k :: k !in Keys(m) ==> Get(m, k) == None
  {}

  // What becomes of an item when a step is taken back. `cur` is how it is now.
  function Back(e: Edit, cur: Ver): (r: Ver)
    requires GoodEdit(e) && GoodVer(cur) && cur.id == e.now.id
    ensures GoodVer(r) && r.id == cur.id
    // Without other changes it is exactly as before the step.
    ensures Alike(cur, e.now) ==> Alike(r, e.was)
  {
    if Alike(cur, e.now) then e.was.(n := cur.n, tab := cur.tab)
    else if e.was.live && e.now.live && cur.live then
      var place := Part((e.was.parent, e.was.pos), (e.now.parent, e.now.pos), (cur.parent, cur.pos));
      cur.(parent := place.0, pos := place.1, item := ItemBack(e.was.item, e.now.item, cur.item))
    // The step made the item. It goes, unless someone wrote in it.
    else if !e.was.live && e.now.live && cur.live && Styled(cur.item) == Styled(e.now.item) && cur.item.note == e.now.item.note then
      e.was.(n := cur.n, tab := cur.tab)
    else cur
  }

  // What someone else wrote stays.
  lemma OthersStay(e: Edit, cur: Ver)
    requires GoodEdit(e) && GoodVer(cur) && cur.id == e.now.id
    ensures var r := Back(e, cur);
      && (cur.live && Styled(cur.item) != Styled(e.now.item) ==> r.live && Styled(r.item) == Styled(cur.item))
      && (cur.live && cur.item.note != e.now.item.note ==> r.live && r.item.note == cur.item.note)
      && (cur.live && r.live && (cur.parent, cur.pos) != (e.now.parent, e.now.pos) ==> r.parent == cur.parent && r.pos == cur.pos)
      // Neither does an item come back that someone else deleted.
      && (!cur.live && e.now.live ==> !r.live)
  {}

  // Redo is taking the turned step back. It gives what undo took away.
  lemma RedoUndo(e: Edit, cur: Ver)
    requires GoodEdit(e) && GoodVer(cur) && cur.id == e.now.id && Alike(cur, e.now)
    ensures Alike(Back(Turned(e), Back(e, cur)), cur)
  {}

  // ----- Steps -----

  function Gone(id: Uid): Ver { Ver(id, 0, id.tab, false, None, 0 as num, Item(0, 0, "", "", false, false, [])) }

  // The step that a change is, for a table without it.
  method StepOf(t: seq<Ver>, c: seq<Ver>) returns (s: seq<Edit>)
    requires GoodTable(t) && GoodTable(c) && |t| < 0x8000_0000
    ensures GoodStep(s) && |s| == |c|
    ensures forall i :: 0 <= i < |c| ==> s[i].now == c[i] && (s[i].was in t || (!s[i].was.live && forall v :: v in t ==> v.id != c[i].id))
  {
    var out := new Edit[|c|](i requires 0 <= i < |c| => Edit(c[i], c[i]));
    var n := Len(c);
    var i: u32 := 0;
    while i < n
      invariant i <= n
      invariant forall k :: 0 <= k < |c| ==> out[k].now == c[k] && GoodEdit(out[k])
      invariant forall k :: 0 <= k < i as int ==> (out[k].was in t || (!out[k].was.live && forall v :: v in t ==> v.id != c[k].id))
    {
      var f := FindVer(t, c[i].id);
      assert c[i] in c;
      if f as int < |t| { assert t[f] in t; out[i] := Edit(t[f], c[i]); }
      else { out[i] := Edit(Gone(c[i].id), c[i]); }
      i := i + 1;
    }
    s := out[..];
  }

  // Two steps that count as one, such as a run of typing.
  method Both(a: seq<Edit>, b: seq<Edit>) returns (r: seq<Edit>)
    requires GoodStep(a) && GoodStep(b)
    ensures GoodStep(r)
    ensures forall e :: e in r ==> e in a || e in b || exists x, y :: x in a && y in b && x.now.id == y.now.id && e == Edit(x.was, y.now)
    ensures forall e :: e in a || e in b ==> exists x :: x in r && x.now.id == e.now.id
  {
    var i, j := 0, 0;
    var out: Stack<Edit> := Empty;
    while i < |a| || j < |b|
      invariant 0 <= i <= |a| && 0 <= j <= |b|
      invariant GoodStep(out.Seq())
      invariant forall e :: e in out.Seq() ==> e in a || e in b || exists x, y :: x in a && y in b && x.now.id == y.now.id && e == Edit(x.was, y.now)
      invariant forall k :: 0 <= k < i ==> exists x :: x in out.Seq() && x.now.id == a[k].now.id
      invariant forall k :: 0 <= k < j ==> exists x :: x in out.Seq() && x.now.id == b[k].now.id
      invariant forall e, k :: e in out.Seq() && i <= k < |a| ==> Before(e.now.id, a[k].now.id)
      invariant forall e, k :: e in out.Seq() && j <= k < |b| ==> Before(e.now.id, b[k].now.id)
      decreases |a| - i + |b| - j
    {
      ghost var was := out.Seq();
      var e;
      if j == |b| || (i < |a| && Before(a[i].now.id, b[j].now.id)) { e := a[i]; assert e in a; i := i + 1; }
      else if i == |a| || Before(b[j].now.id, a[i].now.id) { e := b[j]; assert e in b; j := j + 1; }
      else {
        assert a[i] in a && b[j] in b && a[i].now.id == b[j].now.id;
        e := Edit(a[i].was, b[j].now);
        i, j := i + 1, j + 1;
      }
      out := Push(out, e);
      assert out.Seq() == was + [e];
      assert forall x :: x in was ==> x in out.Seq();
      assert e in out.Seq();
    }
    r := out.Seq();
  }

  // The version that takes an edit back, where x is the one in the table.
  function Next(e: Edit, x: Ver, tab: num): (r: Ver)
    requires GoodEdit(e) && GoodVer(x) && x.id == e.now.id
    ensures GoodVer(r) && r.id == x.id && Newer(r, x)
  {
    Back(e, x).(n := x.n + 1, tab := tab)
  }

  // v takes back one of the first n edits.
  ghost predicate Comes(v: Ver, t: seq<Ver>, s: seq<Edit>, n: nat, tab: num)
    requires GoodTable(t) && GoodStep(s) && n <= |s|
  {
    exists k, x :: 0 <= k < n && x in t && x.id == s[k].now.id && v == Next(s[k], x, tab)
  }

  // Takes a step back: the versions to add to the log.
  method TakeBack(t: seq<Ver>, s: seq<Edit>, tab: num) returns (c: seq<Ver>)
    requires GoodTable(t) && GoodStep(s) && |t| < 0x8000_0000
    ensures GoodTable(c)
    ensures forall x, y :: x in t && y in c && x.id == y.id ==> Newer(y, x)
    // Only items of the step change, each as described above.
    ensures forall v :: v in c ==> Comes(v, t, s, |s|, tab)
    ensures forall k, x :: 0 <= k < |s| && x in t && x.id == s[k].now.id && !Alike(Back(s[k], x), x) ==> Next(s[k], x, tab) in c
  {
    hide Back, Alike, GoodVer;
    OneEach(t);
    var i := 0;
    var out: Stack<Ver> := Empty;
    while i < |s|
      invariant 0 <= i <= |s|
      invariant GoodTable(out.Seq())
      invariant forall v :: v in out.Seq() ==> Comes(v, t, s, i, tab)
      invariant forall k, x :: 0 <= k < i && x in t && x.id == s[k].now.id && !Alike(Back(s[k], x), x) ==> Next(s[k], x, tab) in out.Seq()
    {
      assert s[i] in s;
      var f := FindVer(t, s[i].now.id);
      ghost var was := out.Seq();
      forall v | v in was ensures Comes(v, t, s, i + 1, tab) && Before(v.id, s[i].now.id) {
        var k, x :| 0 <= k < i && x in t && x.id == s[k].now.id && v == Next(s[k], x, tab);
      }
      if f as int < |t| {
        assert t[f] in t;
        if !Alike(Back(s[i], t[f]), t[f]) {
          var v := Next(s[i], t[f], tab);
          out := Push(out, v);
          assert out.Seq() == was + [v];
          assert v in out.Seq();
          assert forall w :: w in was ==> w in out.Seq();
          assert Comes(v, t, s, i + 1, tab);
        }
      }
      i := i + 1;
    }
    c := out.Seq();
    forall x, y | x in t && y in c && x.id == y.id ensures Newer(y, x) {
      var k, z :| 0 <= k < |s| && z in t && z.id == s[k].now.id && y == Next(s[k], z, tab);
      assert z == x;
    }
  }
}
