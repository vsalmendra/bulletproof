include "Format.dfy"
include "Mirror.dfy"

// Links from one item to another. The address of an item is the address of the
// app with "#item=" and the item's reference, so a link to it is an ordinary
// link: it also works from other programs, and older versions keep it.
module Links {
  import opened Base
  import opened Text
  import opened Outline
  import Format
  import Mirror
  import opened Tasks

  function Sign(): string { "#item=" }

  // The reference in an address, if it is one of an item.
  function RefIn(a: string): (r: Option<string>)
    ensures r.Some? ==> |r.value| > 0
  {
    var i := FindStr(a, 0, Sign());
    if i + |Sign()| < |a| then Some(a[i + |Sign()|..]) else None
  }

  lemma AddressRound(app: string, ref: string)
    requires |ref| > 0 && forall i :: 0 <= i < |app| ==> app[i] != '#'
    ensures RefIn(app + Sign() + ref) == Some(ref)
  {
    var a := app + Sign() + ref;
    assert StartsAt(a, |app|, Sign()) by { assert a[|app|..|app| + |Sign()|] == Sign(); }
    FindHere(a, 0, |app|);
    assert a[|app| + |Sign()|..] == ref;
  }

  lemma FindHere(a: string, i: nat, n: nat)
    requires i <= n < |a| && StartsAt(a, n, Sign())
    requires forall k :: i <= k < n ==> a[k] != '#'
    ensures FindStr(a, i, Sign()) == n
    decreases n - i
  {
    if i < n {
      assert !StartsAt(a, i, Sign()) by { if StartsAt(a, i, Sign()) { assert a[i..i + |Sign()|][0] == a[i]; assert Sign()[0] == '#'; } }
      FindHere(a, i + 1, n);
    }
  }

  // Whether an item links to the one with a reference: with a text that has a
  // link, or with the address itself.
  ghost predicate Links(x: Item, ref: string)
  {
    (exists j :: 0 <= j < |Format.MarksOf(x)| && MarkTo(Format.MarksOf(x)[j], ref))
    || (exists j :: 0 <= j < |Segments(x.text)| && SegmentTo(Segments(x.text)[j], ref))
  }
  predicate MarkTo(m: Format.Mark, ref: string) { |m.kind| > 2 && m.kind[..2] == "a:" && RefIn(m.kind) == Some(ref) }
  predicate SegmentTo(g: Segment, ref: string) { g.kind == Link && RefIn(g.text) == Some(ref) }

  function AnyMark(m: seq<Format.Mark>, ref: string, i: nat): (r: bool)
    requires i <= |m|
    ensures r <==> exists j :: i <= j < |m| && MarkTo(m[j], ref)
    decreases |m| - i
  { i < |m| && (MarkTo(m[i], ref) || AnyMark(m, ref, i + 1)) }

  function AnySegment(g: seq<Segment>, ref: string, i: nat): (r: bool)
    requires i <= |g|
    ensures r <==> exists j :: i <= j < |g| && SegmentTo(g[j], ref)
    decreases |g| - i
  { i < |g| && (SegmentTo(g[i], ref) || AnySegment(g, ref, i + 1)) }

  function Check(x: Item, ref: string): (r: bool)
    ensures r <==> Links(x, ref)
  {
    AnyMark(Format.MarksOf(x), ref, 0) || AnySegment(Segments(x.text), ref, 0)
  }

  // The items that link to one, from item i on: all of them and no others.
  // Mirrors are left out, because their originals are there.
  function Back(s: seq<Item>, ref: string, i: nat, acc: seq<nat>): (r: seq<nat>)
    requires i <= |s|
    ensures forall id :: id in r <==> id in acc || exists k :: i <= k < |s| && s[k].id == id && !Mirror.IsMirror(s[k]) && Links(s[k], ref)
    decreases |s| - i
  {
    if i == |s| then acc
    else Back(s, ref, i + 1, if !Mirror.IsMirror(s[i]) && Check(s[i], ref) then acc + [s[i].id] else acc)
  }

  function Backlinks(s: seq<Item>, ref: string): (r: seq<nat>)
    ensures forall id :: id in r <==> exists k :: 0 <= k < |s| && s[k].id == id && !Mirror.IsMirror(s[k]) && Links(s[k], ref)
  { Back(s, ref, 0, []) }

  // The item with a reference.
  function Find(s: seq<Item>, ref: string, i: nat): (r: Option<nat>)
    requires i <= |s|
    ensures r.Some? ==> exists k :: i <= k < |s| && s[k].id == r.value && Mirror.HasRef(s[k]) && Value(s[k], RefKey()) == ref
    ensures r.None? ==> forall k :: i <= k < |s| ==> !(Mirror.HasRef(s[k]) && Value(s[k], RefKey()) == ref)
    decreases |s| - i
  {
    if i == |s| then None
    else if Mirror.HasRef(s[i]) && Value(s[i], RefKey()) == ref then Some(s[i].id)
    else Find(s, ref, i + 1)
  }
}
