include "Base.dfy"

// Which folder on Google Drive an outline belongs to.
//
// Each outline has a folder of its own, in one Google account. A browser has a
// list of the outlines that it knows, of any number of accounts. This decides
// how the list changes when an account is connected or looked at again. The
// contents of outlines are never mixed here: an outline only gets the folder
// of another one if there is nothing in it.
module Outlines {
  import opened Base

  // A folder in an account. The folder of the outline from before there could be
  // more than one is `main`. Older versions of the page only know that one.
  datatype Folder = Folder(id: string, main: bool)

  // An outline in this browser. `id` names its storage here. An outline without
  // a folder is not on Google Drive yet.
  datatype Entry = Entry(id: string, account: string, folder: string, main: bool)
  {
    predicate Linked() { folder != "" }
    predicate At(account: string, folder: string) { this.folder != "" && this.account == account && this.folder == folder }
  }

  ghost predicate Clash(a: Entry, b: Entry) { a.id == b.id || (a.Linked() && b.At(a.account, a.folder)) }
  // No two outlines share their storage or their folder.
  ghost predicate Apart(es: seq<Entry>) { forall i, j :: 0 <= i < j < |es| ==> !Clash(es[i], es[j]) }

  ghost predicate Held(es: seq<Entry>, account: string, folder: string) { exists e :: e in es && e.At(account, folder) }

  method IsHeld(es: seq<Entry>, account: string, folder: string) returns (b: bool)
    ensures b <==> Held(es, account, folder)
  {
    for i := 0 to |es|
      invariant forall k :: 0 <= k < i ==> !es[k].At(account, folder)
    {
      if es[i].At(account, folder) { return true; }
    }
    return false;
  }

  // Two devices can make a main folder at the same moment. Then all of them use
  // the older one, which is the first here.
  ghost predicate Main(fs: seq<Folder>, i: nat) { i < |fs| && fs[i].main && forall k :: 0 <= k < i ==> !fs[k].main }
  ghost predicate Counts(fs: seq<Folder>, f: Folder) { exists i: nat :: i < |fs| && fs[i] == f && (f.main ==> Main(fs, i)) }

  // The folders that are outlines.
  method Useful(fs: seq<Folder>) returns (r: seq<Folder>)
    ensures forall f :: f in r <==> Counts(fs, f)
    ensures (exists f :: f in fs && f.main) <==> exists f :: f in r && f.main
  {
    r := [];
    var main := false;
    for i := 0 to |fs|
      invariant forall f :: f in r <==> exists k: nat :: k < i && fs[k] == f && (f.main ==> Main(fs, k))
      invariant main <==> exists k :: 0 <= k < i && fs[k].main
      invariant main <==> exists f :: f in r && f.main
    {
      if !fs[i].main || !main {
        ghost var was := r;
        r := r + [fs[i]];
        assert fs[i] in r;
        assert forall f :: f in was ==> f in r;
      }
      main := main || fs[i].main;
    }
  }

  function Pad(n: nat): string { if n == 0 then "" else "+" + Pad(n - 1) }
  lemma PadLength(n: nat) ensures |Pad(n)| == n {}

  // The name of the storage for a folder: the id of the folder, unless that is
  // taken.
  method Name(es: seq<Entry>, folder: string) returns (id: string)
    ensures forall e :: e in es ==> e.id != id
    ensures (forall e :: e in es ==> e.id != folder) ==> id == folder
  {
    var longest := 0;
    var taken := false;
    for i := 0 to |es|
      invariant forall k :: 0 <= k < i ==> |es[k].id| <= longest
      invariant taken <==> exists k :: 0 <= k < i && es[k].id == folder
    {
      if |es[i].id| > longest { longest := |es[i].id|; }
      taken := taken || es[i].id == folder;
    }
    if !taken { return folder; }
    PadLength(longest + 1);
    id := folder + Pad(longest + 1);
  }

  // The list with all outlines of an account. `fs` has the folders that are
  // there now, the oldest first.
  method Adopt(es: seq<Entry>, account: string, fs: seq<Folder>) returns (r: seq<Entry>)
    requires Apart(es)
    ensures Apart(r)
    // What was there stays as it is. That includes outlines whose folder is
    // gone, because there may be changes in them that are nowhere else.
    ensures es <= r
    ensures forall f :: Counts(fs, f) && f.id != "" ==> Held(r, account, f.id)
    ensures forall i :: |es| <= i < |r| ==> r[i].account == account && Counts(fs, Folder(r[i].folder, r[i].main))
  {
    var all := Useful(fs);
    r := es;
    for i := 0 to |all|
      invariant Apart(r)
      invariant es <= r
      invariant forall k :: 0 <= k < i && all[k].id != "" ==> Held(r, account, all[k].id)
      invariant forall k :: |es| <= k < |r| ==> r[k].account == account && Counts(fs, Folder(r[k].folder, r[k].main))
    {
      var f := all[i];
      var held := IsHeld(r, account, f.id);
      if !held && f.id != "" {
        var id := Name(r, f.id);
        var e := Entry(id, account, f.id, f.main);
        ghost var was := r;
        r := r + [e];
        assert f in all;
        assert Folder(e.folder, e.main) == f;
        assert forall x :: x in was ==> x in r;
        assert e in r && e.At(account, f.id);
        assert forall k :: 0 <= k < |was| ==> !Clash(was[k], e) by {
          forall k | 0 <= k < |was| ensures !Clash(was[k], e) { assert was[k] in was; }
        }
      }
    }
  }

  // The outline of a folder is in another one now, because it was encrypted, or
  // the reverse.
  datatype Move = Move(from: string, to: string)

  // The folders that no outline has left. One that was left can still be there
  // for a while, and is not another outline.
  method Current(fs: seq<Folder>, left: seq<string>) returns (r: seq<Folder>)
    ensures forall f :: f in r <==> f in fs && f.id !in left
  {
    r := [];
    for i := 0 to |fs|
      invariant forall f :: f in r <==> f in fs[..i] && f.id !in left
    {
      if fs[i].id !in left { r := r + [fs[i]]; }
    }
    assert fs[..|fs|] == fs;
  }

  ghost predicate Followed(e: Entry, x: Entry, account: string, ms: seq<Move>)
  {
    x == e || (e.At(account, e.folder) && x.folder != "" && Move(e.folder, x.folder) in ms && x == e.(folder := x.folder, main := false))
  }

  // The list after the outlines that moved were followed. Each stays the same
  // outline, with the same storage in this browser.
  method Follow(es: seq<Entry>, account: string, ms: seq<Move>) returns (r: seq<Entry>)
    requires Apart(es)
    ensures Apart(r) && |r| == |es|
    ensures forall i :: 0 <= i < |es| ==> Followed(es[i], r[i], account, ms)
  {
    r := es;
    for i := 0 to |es|
      invariant Apart(r) && |r| == |es|
      invariant forall k :: 0 <= k < i ==> Followed(es[k], r[k], account, ms)
      invariant forall k :: i <= k < |es| ==> r[k] == es[k]
    {
      for j := 0 to |ms|
        invariant Apart(r) && |r| == |es|
        invariant forall k :: 0 <= k <= i ==> Followed(es[k], r[k], account, ms)
        invariant forall k :: i < k < |es| ==> r[k] == es[k]
      {
        var m := ms[j];
        if m.to == "" || !es[i].At(account, m.from) { continue; }
        var held := IsHeld(r, account, m.to);
        if held { continue; }
        assert m in ms && m == Move(es[i].folder, m.to);
        var x := es[i].(folder := m.to, main := false);
        forall k | 0 <= k < |r| && k != i ensures !Clash(r[k], x) && !Clash(x, r[k]) {
          assert r[k] in r;
          assert r[k].id != r[i].id by { if k < i { assert !Clash(r[k], r[i]); } else { assert !Clash(r[i], r[k]); } }
        }
        r := r[i := x];
      }
    }
  }

  datatype Choice = Existing(folder: Folder) | New(main: bool)

  // The folder for an outline that has none, when it is connected to an
  // account. `was` is the folder that it had before, if any. `blank` tells that
  // nothing was written in it.
  method Choose(es: seq<Entry>, account: string, fs: seq<Folder>, was: string, blank: bool) returns (c: Choice)
    ensures c.Existing? ==> Counts(fs, c.folder) && c.folder.id != "" && !Held(es, account, c.folder.id)
    // Two outlines are never put together.
    ensures c.Existing? ==> blank || c.folder.id == was
    // Someone who starts on another device gets what is there.
    ensures c.New? && blank ==> forall f :: Counts(fs, f) && f.id != "" ==> Held(es, account, f.id)
    // There is one main folder.
    ensures c.New? && c.main ==> forall f :: f in fs ==> !f.main
  {
    var all := Useful(fs);
    var main := false;
    var first: Option<Folder> := None;
    for i := 0 to |all|
      invariant main <==> exists k :: 0 <= k < i && all[k].main
      invariant first.Some? ==> first.value in all && first.value.id != "" && !Held(es, account, first.value.id)
      invariant first.None? ==> forall k :: 0 <= k < i && all[k].id != "" ==> Held(es, account, all[k].id)
    {
      var f := all[i];
      assert f in all;
      main := main || f.main;
      if f.id == "" { continue; }
      var held := IsHeld(es, account, f.id);
      if held { continue; }
      if f.id == was { return Existing(f); }
      if first.None? || (f.main && !first.value.main) { first := Some(f); }
    }
    if blank && first.Some? { return Existing(first.value); }
    return New(!main);
  }

  // Where a main outline has to go when it had to do with two main folders.
  // Only for an outline whose folder is still there: one whose folder was
  // deleted has to ask.
  method Older(fs: seq<Folder>, folder: string) returns (r: string)
    ensures r == folder || (Counts(fs, Folder(r, true)) && Folder(folder, true) in fs)
    ensures Folder(folder, true) in fs ==> Counts(fs, Folder(r, true))
  {
    var here := false;
    var main: Option<string> := None;
    for i := 0 to |fs|
      invariant here <==> exists k :: 0 <= k < i && fs[k] == Folder(folder, true)
      invariant main.None? ==> forall k :: 0 <= k < i ==> !fs[k].main
      invariant main.Some? ==> exists k: nat :: k < i && fs[k] == Folder(main.value, true) && Main(fs, k)
    {
      here := here || fs[i] == Folder(folder, true);
      if main.None? && fs[i].main { main := Some(fs[i].id); assert Main(fs, i); }
    }
    return if here && main.Some? then main.value else folder;
  }

  // Whether changes may be sent. `token` is the account that gave access, and
  // `there` whether the folder is in it and not in the trash.
  predicate MayWrite(e: Entry, token: string, there: bool)
    ensures MayWrite(e, token, there) ==> e.At(token, e.folder) && there
  {
    e.Linked() && e.account == token && there
  }
}
