include "Edits.dfy"
include "Dates.dfy"

// What the rows under a timed list mean: which are tasks, which one receives
// time, and what is left to do. Everything is read from the outline and the
// metadata of its items.
module Tasks {
  import opened Base
  import opened Text
  import opened Outline
  import opened Dates

  // ----- Metadata keys -----

  // Keys that start with "own-" are not copied along with an item.

  function TimedKey(): string { "timed" }      // "yes" on a timed list
  function MsKey(): string { "own-ms" }            // milliseconds spent on this item itself
  function BreaksKey(): string { "own-breaks" }    // interruptions of this item itself
  function SingleKey(): string { "single" }    // "yes" on a task whose children are only steps
  function UntimedKey(): string { "untimed" }  // "yes" on an item that is only there to be read, with all that is under it
  function AllottedKey(): string { "allotted" }  // minutes for a task, if not the usual ones
  function SessionKey(): string { "own-session" }  // the reference of the session it was completed in
  function RefKey(): string { "own-ref" }          // a permanent name for an item, for others to refer to

  function MirrorKey(): string { "mirror" }     // on a mirror: the reference of the item it shows

  function Value(x: Item, k: string): string { match Get(x.meta, k) case Some(v) => v case None => "" }
  predicate Flag(x: Item, k: string) { Value(x, k) == "yes" }
  function Amount(x: Item, k: string): nat { match Digits(Value(x, k)) case Some(n) => n case None => 0 }

  predicate Named(x: Item) { !AllBlank(x.text) }

  // ----- Tasks and steps -----

  // The rows of a timed list are the rows from lo up to hi.

  // Whether nothing under an item is a task: it is a single task itself, or
  // none at all.
  predicate Closed(x: Item) { Flag(x, SingleKey()) || Flag(x, UntimedKey()) }

  // A step is nested under an item that is marked as a single task, or as one
  // that has no time.
  ghost predicate Step(s: seq<Item>, lo: nat, j: int)
  {
    exists i :: lo <= i < j && Within(s, i, j) && Closed(s[i])
  }

  // The first position at or after i that is not a step, given that i is not.
  // Steps are skipped as whole runs.
  function AfterSteps(s: seq<Item>, i: nat): (r: nat)
    requires i < |s|
    ensures i < r <= |s|
  {
    if Closed(s[i]) then End(s, i) else i + 1
  }

  predicate Open(x: Item) { !x.done && Named(x) && !Flag(x, UntimedKey()) }

  // The order of a list in which children come before their parent.
  ghost predicate Earlier(s: seq<Item>, i: int, j: int)
  {
    Within(s, j, i) || (i < j && !Within(s, i, j))
  }

  // The task to work on next: the first open one, children before parents.
  // `best` is the first among the rows before j.
  function NextTask(s: seq<Item>, j: nat, hi: nat, best: Option<nat>): (r: Option<nat>)
    requires j <= |s| && hi <= |s|
    requires best.Some? ==> best.value < j
    ensures r.Some? ==> r.value < |s|
    decreases |s| - j
  {
    if j >= hi then best
    else if best.Some? && s[j].depth <= s[best.value].depth then best
    else NextTask(s, AfterSteps(s, j), hi, if Open(s[j]) then Some(j) else best)
  }

  // Nothing before j other than `best` comes earlier, and `best` leads to j.
  ghost predicate Progress(s: seq<Item>, lo: nat, j: nat, best: Option<nat>)
    requires j <= |s|
  {
    (best.None? ==> forall k :: lo <= k < j && !Step(s, lo, k) ==> !Open(s[k])) &&
    (best.Some? ==>
      lo <= best.value < j && Open(s[best.value]) && !Step(s, lo, best.value) &&
      Within(s, best.value, j - 1) &&
      forall k :: lo <= k < j && k != best.value && !Step(s, lo, k) && Open(s[k]) ==> Earlier(s, best.value, k))
  }

  // r is the first open task of the list, or there is none.
  ghost predicate FirstOpen(s: seq<Item>, lo: nat, hi: nat, r: Option<nat>)
    requires hi <= |s|
  {
    match r
    case None => forall k :: lo <= k < hi && !Step(s, lo, k) ==> !Open(s[k])
    case Some(t) =>
      lo <= t < hi && Open(s[t]) && !Step(s, lo, t) &&
      forall k :: lo <= k < hi && k != t && !Step(s, lo, k) && Open(s[k]) ==> Earlier(s, t, k)
  }

  lemma StepsSkipped(s: seq<Item>, lo: nat, j: nat)
    requires lo <= j < |s| && !Step(s, lo, j)
    ensures forall k :: j < k < AfterSteps(s, j) ==> Step(s, lo, k)
    ensures AfterSteps(s, j) < |s| ==> !Step(s, lo, AfterSteps(s, j))
  {
    var n := AfterSteps(s, j);
    if Closed(s[j]) {
      forall k | j < k < n ensures Step(s, lo, k) { assert Within(s, j, k); }
    }
    if n < |s| && Step(s, lo, n) {
      var i :| lo <= i < n && Within(s, i, n) && Closed(s[i]);
      if i < j { assert Within(s, i, j); assert Step(s, lo, j); }
      else if i > j { assert Within(s, j, i) && Within(s, j, n); }
    }
  }

  lemma NextTaskSpec(s: seq<Item>, lo: nat, j: nat, hi: nat, best: Option<nat>)
    requires lo <= j <= hi <= |s|
    requires j < |s| ==> !Step(s, lo, j)
    requires Progress(s, lo, j, best)
    ensures FirstOpen(s, lo, hi, NextTask(s, j, hi, best))
    decreases |s| - j
  {
    if j >= hi {}
    else if best.Some? && s[j].depth <= s[best.value].depth {
      forall k | j <= k < hi ensures Earlier(s, best.value, k) {
        assert !Within(s, best.value, k);
      }
    } else {
      StepsSkipped(s, lo, j);
      var n := AfterSteps(s, j);
      var next := if Open(s[j]) then Some(j) else best;
      if n > hi {
        // The steps of the last task reach past the end of the list.
        assert NextTask(s, n, hi, next) == next;
        LastOne(s, lo, j, hi, best);
      } else {
        Advance(s, lo, j, best);
        NextTaskSpec(s, lo, n, hi, next);
      }
    }
  }

  lemma Advance(s: seq<Item>, lo: nat, j: nat, best: Option<nat>)
    requires lo <= j < |s| && !Step(s, lo, j) && Progress(s, lo, j, best)
    requires best.Some? ==> s[j].depth > s[best.value].depth
    ensures Progress(s, lo, AfterSteps(s, j), if Open(s[j]) then Some(j) else best)
  {
    StepsSkipped(s, lo, j);
    var n := AfterSteps(s, j);
    assert Within(s, j, n - 1);
    if best.Some? {
      var b := best.value;
      assert Within(s, b, j);
      assert Within(s, b, n - 1);
      if Open(s[j]) {
        forall k | lo <= k < n && k != j && !Step(s, lo, k) && Open(s[k]) ensures Earlier(s, j, k) {
          assert k < j;
          if k != b {
            assert Earlier(s, b, k);
            if Within(s, k, b) { assert Within(s, k, j); }
          }
        }
      }
    }
  }

  lemma LastOne(s: seq<Item>, lo: nat, j: nat, hi: nat, best: Option<nat>)
    requires lo <= j < hi <= |s| && !Step(s, lo, j) && Progress(s, lo, j, best)
    requires best.Some? ==> s[j].depth > s[best.value].depth
    requires AfterSteps(s, j) > hi
    ensures FirstOpen(s, lo, hi, if Open(s[j]) then Some(j) else best)
  {
    Advance(s, lo, j, best);
  }

  // The rows of a list, given the row of the list itself.
  function ActiveTask(s: seq<Item>, list: nat): (r: Option<nat>)
    requires list < |s|
    ensures r.Some? ==> r.value < |s|
  {
    NextTask(s, list + 1, End(s, list), None)
  }

  // Time goes to an open task that is not a step, and every other such task
  // comes later in the order. If there is no such task, there is none at all.
  lemma ActiveTaskSpec(s: seq<Item>, list: nat)
    requires list < |s|
    ensures FirstOpen(s, list + 1, End(s, list), ActiveTask(s, list))
  {
    NextTaskSpec(s, list + 1, list + 1, End(s, list), None);
  }

  // ----- Totals -----

  // The amounts stored on the rows from i up to j.
  function Sum(s: seq<Item>, k: string, i: nat, j: nat): nat
    requires i <= j <= |s|
    decreases j - i
  {
    if i == j then 0 else Amount(s[i], k) + Sum(s, k, i + 1, j)
  }

  // An item's total includes everything nested under it.
  function Total(s: seq<Item>, k: string, i: nat): nat
    requires i < |s|
  {
    Sum(s, k, i, End(s, i))
  }

  lemma SumSplit(s: seq<Item>, k: string, i: nat, m: nat, j: nat)
    requires i <= m <= j <= |s|
    ensures Sum(s, k, i, j) == Sum(s, k, i, m) + Sum(s, k, m, j)
    decreases m - i
  {
    if i < m { SumSplit(s, k, i + 1, m, j); }
  }

  // The totals of the direct children of a row, starting at the child c.
  ghost function ChildTotals(s: seq<Item>, k: string, c: nat, e: nat): nat
    requires c <= e <= |s|
    decreases e - c
  {
    if c == e then 0
    else if End(s, c) >= e then Sum(s, k, c, e)
    else Total(s, k, c) + ChildTotals(s, k, End(s, c), e)
  }

  // A total is the item's own amount plus the totals of its children.
  lemma TotalIsOwnPlusChildren(s: seq<Item>, k: string, i: nat)
    requires i < |s|
    ensures Total(s, k, i) == Amount(s[i], k) + ChildTotals(s, k, i + 1, End(s, i))
  {
    ChildTotalsSum(s, k, i + 1, End(s, i));
  }

  lemma ChildTotalsSum(s: seq<Item>, k: string, c: nat, e: nat)
    requires c <= e <= |s|
    ensures ChildTotals(s, k, c, e) == Sum(s, k, c, e)
    decreases e - c
  {
    if c < e && End(s, c) < e {
      SumSplit(s, k, c, End(s, c), e);
      ChildTotalsSum(s, k, End(s, c), e);
    }
  }

  // ----- Estimates -----

  // Whether any row from i up to j has a text.
  predicate AnyNamed(s: seq<Item>, i: nat, j: nat)
    requires i <= j <= |s|
    decreases j - i
  {
    i < j && (Named(s[i]) || AnyNamed(s, i + 1, j))
  }

  // The same, without items that have no time and what is under them.
  predicate AnyTask(s: seq<Item>, i: nat, j: nat)
    requires i <= |s| && j <= |s|
    decreases |s| - i
  {
    i < j && if Flag(s[i], UntimedKey()) then AnyTask(s, End(s, i), j) else Named(s[i]) || AnyTask(s, i + 1, j)
  }

  // A leaf is a task without tasks under it, or one that counts as single.
  predicate Leaf(s: seq<Item>, i: nat)
    requires i < |s|
  {
    Named(s[i]) && !Flag(s[i], UntimedKey()) && (Flag(s[i], SingleKey()) || !AnyTask(s, i + 1, End(s, i)))
  }

  // An item that has no time is never the next task, nor one that is left to do.
  lemma UntimedIsNoTask(s: seq<Item>, list: nat, i: nat)
    requires list < i < |s| && i < End(s, list)
    requires exists k :: list < k <= i && Within(s, k, i) && Flag(s[k], UntimedKey())
    ensures ActiveTask(s, list) != Some(i)
  {
    ActiveTaskSpec(s, list);
    var k :| list < k <= i && Within(s, k, i) && Flag(s[k], UntimedKey());
    if k < i { assert Closed(s[k]) && Step(s, list + 1, i); }
  }

  // How many leaves from i up to j are still open, without steps.
  function OpenLeaves(s: seq<Item>, i: nat, j: nat): nat
    requires i <= |s| && j <= |s|
    decreases |s| - i
  {
    if i >= j then 0
    else (if !s[i].done && Leaf(s, i) then 1 else 0) + OpenLeaves(s, AfterSteps(s, i), j)
  }

  function MinutesPerTask(): nat { 10 }

  // The minutes that a task is meant to take.
  function Allotted(x: Item): (r: nat)
    ensures r > 0
  {
    var n := Amount(x, AllottedKey()); if n > 0 then n else MinutesPerTask()
  }

  // The minutes of the leaves from i up to j that are still open.
  function OpenMinutes(s: seq<Item>, i: nat, j: nat): nat
    requires i <= |s| && j <= |s|
    decreases |s| - i
  {
    if i >= j then 0
    else (if !s[i].done && Leaf(s, i) then Allotted(s[i]) else 0) + OpenMinutes(s, AfterSteps(s, i), j)
  }

  // The estimated time left for an item, in minutes.
  function Estimate(s: seq<Item>, i: nat): nat
    requires i < |s|
  {
    if s[i].done then 0 else OpenMinutes(s, i, End(s, i))
  }

  lemma UsualMinutes(s: seq<Item>, i: nat, j: nat)
    requires i <= |s| && j <= |s|
    requires forall k :: 0 <= k < |s| ==> Allotted(s[k]) == MinutesPerTask()
    ensures OpenMinutes(s, i, j) == MinutesPerTask() * OpenLeaves(s, i, j)
    decreases |s| - i
  {
    if i < j { UsualMinutes(s, AfterSteps(s, i), j); }
  }

  // How many leaves from i up to j were completed in a session.
  function DoneLeaves(s: seq<Item>, i: nat, j: nat, session: string): nat
    requires i <= |s| && j <= |s|
    decreases |s| - i
  {
    if i >= j then 0
    else (if s[i].done && Value(s[i], SessionKey()) == session && Leaf(s, i) then 1 else 0)
         + DoneLeaves(s, AfterSteps(s, i), j, session)
  }

  // ----- Which session an item shows -----

  // All children (with a text) of a row were completed in the session. c is
  // the child to start at.
  predicate ChildrenIn(s: seq<Item>, c: nat, e: nat, session: string)
    requires c <= |s| && e <= |s|
    decreases |s| - c
  {
    c >= e || ((!Named(s[c]) || Flag(s[c], UntimedKey()) || (s[c].done && Value(s[c], SessionKey()) == session)) && ChildrenIn(s, End(s, c), e, session))
  }

  // The session to show at a row. It is left out if the parent shows the same
  // one for all its children.
  function Mention(s: seq<Item>, lo: nat, j: nat): string
    requires WF(s) && j < |s|
  {
    var session := Value(s[j], SessionKey());
    if !s[j].done || session == "" then ""
    else if s[j].depth == 0 then session
    else
      var p := Parent(s, j);
      if p >= lo && s[p].done && Value(s[p], SessionKey()) == session && ChildrenIn(s, p + 1, End(s, p), session)
      then "" else session
  }

  // ----- The timed list a row belongs to -----

  // The innermost timed list that contains row i or is row i.
  function ListOf(s: seq<Item>, i: nat): (r: Option<nat>)
    requires WF(s) && i < |s|
    ensures r.Some? ==> r.value <= i && Flag(s[r.value], TimedKey()) && Within(s, r.value, i)
    decreases i
  {
    if Flag(s[i], TimedKey()) then Some(i)
    else if s[i].depth == 0 then None
    else ListOf(s, Parent(s, i))
  }

  // The project of a row is the item at the top level that contains it.
  function ProjectOf(s: seq<Item>, i: nat): (r: nat)
    requires WF(s) && i < |s|
    ensures r <= i && s[r].depth == 0 && Within(s, r, i)
  {
    PrevAt(s, i, 0)
  }

  // Whether row j is a step, looking upwards from it.
  function IsStep(s: seq<Item>, lo: nat, j: nat): (r: bool)
    requires WF(s) && j < |s|
    ensures r <==> Step(s, lo, j)
    decreases j
  {
    if s[j].depth == 0 then false
    else
      var p := Parent(s, j);
      assert forall i :: 0 <= i < j && Within(s, i, j) ==> i <= p;
      assert forall i :: 0 <= i < p ==> (Within(s, i, j) <==> Within(s, i, p));
      p >= lo && (Closed(s[p]) || IsStep(s, lo, p))
  }

  // Whether row j has no time, because of itself or of an item around it.
  function IsUntimed(s: seq<Item>, lo: nat, j: nat): bool
    requires WF(s) && j < |s|
    decreases j
  {
    Flag(s[j], UntimedKey()) || (s[j].depth > 0 && Parent(s, j) >= lo && IsUntimed(s, lo, Parent(s, j)))
  }
}
