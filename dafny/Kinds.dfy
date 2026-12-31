include "Outline.dfy"

// What an item is: an ordinary bullet, or a heading, a to-do and so on. It is
// kept with the item under a key of its own.
module Kinds {
  import opened Base
  import opened Text
  import opened Outline

  function KindKey(): string { "type" }

  // What an item can be. Anything else, such as what a newer version stored,
  // looks like an ordinary item, and stays as it is.
  predicate IsKind(k: string) { k in ["h1", "h2", "h3", "todo", "number", "quote", "code", "divider"] }

  function KindOf(x: Item): (r: string)
    ensures r == "" || IsKind(r)
  {
    match Get(x.meta, KindKey()) case Some(k) => (if IsKind(k) then k else "") case None => ""
  }

  // An empty `k` makes it an ordinary item.
  function WithKind(x: Item, k: string): (r: Item)
    requires CleanItem(x) && (k == "" || IsKind(k))
    ensures CleanItem(r) && KindOf(r) == k
    ensures r == x.(meta := r.meta) && forall j :: j != KindKey() ==> Get(r.meta, j) == Get(x.meta, j)
  {
    assert Key(KindKey());
    if k == "" then x.(meta := Drop(x.meta, KindKey())) else x.(meta := Put(x.meta, KindKey(), k))
  }

  // Enter after one of these makes another one.
  function Next(k: string): (r: string)
    requires k == "" || IsKind(k)
    ensures r == "" || IsKind(r)
  {
    if k == "todo" || k == "number" then k else ""
  }

  // Whether Enter in an empty item, or Backspace at its start, makes it an
  // ordinary one first.
  predicate Leaves(k: string) { k != "" && k != "divider" }
}
