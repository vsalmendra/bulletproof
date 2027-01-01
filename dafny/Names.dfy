include "Base.dfy"

// A table that finds a number by its name, in as many steps as the name is long.
// Names that begin the same share that part.
module Names {
  import opened Base

  // One character of a name. `next` has what can follow it, and `other` the
  // other characters that there can be in its place.
  datatype Table = Nil | Node(c: char, value: Option<nat>, next: Table, other: Table)

  function Get(t: Table, name: string, i: nat): Option<nat>
    requires i < |name|
    decreases |name| - i, t
  {
    if t.Nil? then None
    else if t.c != name[i] then Get(t.other, name, i)
    else if i + 1 == |name| then t.value
    else Get(t.next, name, i + 1)
  }

  function Put(t: Table, name: string, i: nat, v: nat): Table
    requires i < |name|
    decreases |name| - i, t
  {
    if t.Nil? then
      (if i + 1 == |name| then Node(name[i], Some(v), Nil, Nil) else Node(name[i], None, Put(Nil, name, i + 1, v), Nil))
    else if t.c != name[i] then t.(other := Put(t.other, name, i, v))
    else if i + 1 == |name| then t.(value := Some(v))
    else t.(next := Put(t.next, name, i + 1, v))
  }

  // What was put there is found, and every other name has what it had.
  lemma GetPut(t: Table, name: string, i: nat, v: nat, q: string)
    requires i < |name| && i < |q| && q[..i] == name[..i]
    ensures Get(Put(t, name, i, v), q, i) == if q == name then Some(v) else Get(t, q, i)
    decreases |name| - i, t
  {
    if q[i] == name[i] {
      assert q[..i + 1] == q[..i] + [q[i]] && name[..i + 1] == name[..i] + [name[i]];
      if i + 1 == |name| && i + 1 == |q| {
        assert q == q[..i + 1] && name == name[..i + 1];
      } else if i + 1 < |name| && i + 1 < |q| {
        GetPut(if t.Nil? || t.c != name[i] then Nil else t.next, name, i + 1, v, q);
      }
    }
    if t.Node? && t.c != name[i] { GetPut(t.other, name, i, v, q); }
  }
}
