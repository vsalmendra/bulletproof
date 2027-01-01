include "Outline.dfy"
include "View.dfy"
include "Paste.dfy"

// How many rows are looked at, at worst. Not part of the app.
//
// Dafny has no notion of time. So each function here counts the steps of one
// that the app uses: it makes the same choices and adds one for each row that it
// looks at. The README says what this covers, and test/cost.test.mjs counts what
// every command of the generated code really does.
module Cost {
  import opened Base
  import opened Outline
  import Paste

  // ----- Finding an item by its identifier: one step for each row before it -----

  ghost function FindSteps(s: seq<Item>, id: nat, i: nat): nat
    requires i <= |s|
    decreases |s| - i
  { if i == |s| || s[i].id == id then 1 else 1 + FindSteps(s, id, i + 1) }

  lemma FindCost(s: seq<Item>, id: nat, i: nat)
    requires i <= |s|
    ensures FindSteps(s, id, i) == IndexFrom(s, id, i) - i + 1 <= |s| - i + 1
    decreases |s| - i
  { if i < |s| && s[i].id != id { FindCost(s, id, i + 1); } }

  // No better bound holds: an item can be at the end. So no command that finds
  // an item in this way takes less than a number of steps that grows with the
  // outline, and a bound by a constant or a logarithm is out of reach for it.
  lemma FindIsLinear(s: seq<Item>, id: nat)
    requires forall k :: 0 <= k < |s| ==> s[k].id != id
    ensures FindSteps(s, id, 0) == |s| + 1
  { FindCost(s, id, 0); }

  // ----- The end of what is nested under an item -----

  ghost function NextSteps(s: seq<Item>, i: nat, d: nat): nat
    requires i <= |s|
    decreases |s| - i
  { if i == |s| || s[i].depth <= d then 1 else 1 + NextSteps(s, i + 1, d) }

  lemma NextCost(s: seq<Item>, i: nat, d: nat)
    requires i <= |s|
    ensures NextSteps(s, i, d) == NextAt(s, i, d) - i + 1
    decreases |s| - i
  { if i < |s| && s[i].depth > d { NextCost(s, i + 1, d); } }

  // It depends on what is nested there, and not on the rest of the outline.
  lemma EndCost(s: seq<Item>, i: nat)
    requires i < |s|
    ensures NextSteps(s, i + 1, s[i].depth) == End(s, i) - i
  { NextCost(s, i + 1, s[i].depth); }

  // ----- The items around an item -----

  ghost function PrevSteps(s: seq<Item>, i: nat, d: nat): nat
    requires WF(s) && i < |s| && d <= s[i].depth
    decreases i
  { if s[i].depth <= d then 1 else 1 + PrevSteps(s, i - 1, d) }

  lemma PrevCost(s: seq<Item>, i: nat, d: nat)
    requires WF(s) && i < |s| && d <= s[i].depth
    ensures PrevSteps(s, i, d) == i - PrevAt(s, i, d) + 1
    decreases i
  { if s[i].depth > d { PrevCost(s, i - 1, d); } }

  ghost function PathSteps(s: seq<Item>, i: nat): nat
    requires WF(s) && i < |s|
    decreases i
  {
    if s[i].depth == 0 then 1
    else PrevSteps(s, i, s[i].depth - 1) + PathSteps(s, Parent(s, i))
  }

  // The whole path is found in one way up, however deep the item is. It is
  // not that many steps for each level.
  lemma PathCost(s: seq<Item>, i: nat)
    requires WF(s) && i < |s|
    ensures PathSteps(s, i) <= 2 * i + 1
    decreases i
  {
    if s[i].depth > 0 {
      PrevCost(s, i, s[i].depth - 1);
      PathCost(s, Parent(s, i));
    }
  }

  // ----- Nesting of pasted lines -----

  // Each line closes some of the lines that are open and opens itself.
  ghost function LevelSteps(raw: seq<Item>, n: nat): nat
    requires n <= |raw|
  {
    if n == 0 then 0
    else if n == 1 then 1
    else LevelSteps(raw, n - 1) + 1 + |Paste.Chain(raw, n - 2)| - |Paste.Pop(raw, Paste.Chain(raw, n - 2), raw[n - 1].depth)|
  }

  // A line is closed once, so all lines together take two steps each at most,
  // although one line can close all of those before it.
  lemma LevelCost(raw: seq<Item>, n: nat)
    requires 0 < n <= |raw|
    ensures LevelSteps(raw, n) + |Paste.Chain(raw, n - 1)| <= 2 * n
  {
    reveal Paste.Chain();
    if n > 1 { LevelCost(raw, n - 1); }
  }

  // ----- Halving -----

  // How often a number can be halved.
  ghost function Log2(n: nat): nat { if n <= 1 then 0 else 1 + Log2(n / 2) }

  lemma Log2Grows(a: nat, b: nat)
    requires a <= b
    ensures Log2(a) <= Log2(b)
  { if a > 1 { Log2Grows(a / 2, b / 2); } }
}
