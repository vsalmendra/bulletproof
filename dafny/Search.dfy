include "Kinds.dfy"

// What a search asks for, and which items it finds.
module Search {
  import opened Base
  import opened Text
  import opened Outline
  import opened Kinds

  // Words are in lower case. A phrase was typed in quotes.
  datatype Term = Word(word: string) | Phrase(phrase: string) | IsDone | IsTodo | HasNote
  datatype Ask = Ask(term: Term, not: bool)

  // Every choice needs one of its asks to be true. `a b OR c` is a, and b or c.
  type Choice = seq<Ask>
  type Part = seq<Choice>

  // `a > b` has two parts: b, somewhere under a. An empty query asks nothing.
  type Query = seq<Part>

  // ----- Reading what was typed -----

  function Low(s: string): string { seq(|s|, k requires 0 <= k < |s| => Lower(s[k])) }

  datatype Token = Token(raw: string, quoted: bool, not: bool, end: nat)

  // The token that starts at i.
  function TokenAt(q: string, i: nat): (r: Token)
    requires i < |q| && !IsBlank(q[i])
    ensures i < r.end <= |q|
  {
    var not := q[i] == '-' && i + 1 < |q| && !IsBlank(q[i + 1]);
    var a := if not then i + 1 else i;
    if q[a] == '\"' then
      var b := QuoteEnd(q, a + 1);
      Token(q[a + 1..b], true, not, if b < |q| then b + 1 else b)
    else
      var b := WordEnd(q, a);
      Token(q[a..b], false, not, b)
  }

  function QuoteEnd(q: string, i: nat): (r: nat)
    requires i <= |q|
    ensures i <= r <= |q|
    decreases |q| - i
  {
    if i == |q| || q[i] == '\"' then i else QuoteEnd(q, i + 1)
  }

  function TermOf(t: Token): Term
  {
    var w := Low(t.raw);
    if t.quoted then Phrase(w) else if w == "is:complete" then IsDone else if w == "is:todo" then IsTodo else if w == "has:note" then HasNote else Word(w)
  }

  // Reads the tokens from i on. `done` are the parts before the last ">", `part`
  // is the one that is being read, and `join` says that OR came just before.
  function ParseFrom(q: string, i: nat, done: Query, part: Part, join: bool): Query
    requires i <= |q|
    decreases |q| - i
  {
    var a := SkipBlank(q, i);
    if a == |q| then (if |done| == 0 && |part| == 0 then [] else done + [part])
    else
      var t := TokenAt(q, a);
      if !t.quoted && !t.not && t.raw == ">" then ParseFrom(q, t.end, done + [part], [], false)
      else if !t.quoted && !t.not && t.raw == "OR" && |part| > 0 then ParseFrom(q, t.end, done, part, true)
      else if |t.raw| == 0 || (!t.quoted && !t.not && t.raw == "-") then ParseFrom(q, t.end, done, part, join) // not typed yet
      else
        var x := Ask(TermOf(t), t.not);
        if join && |part| > 0 then ParseFrom(q, t.end, done, part[..|part| - 1] + [part[|part| - 1] + [x]], false)
        else ParseFrom(q, t.end, done, part + [[x]], false)
  }

  function Parse(q: string): Query { ParseFrom(q, 0, [], [], false) }

  // A search for completed items shows them, also while they are hidden.
  predicate WantsDone(q: Query)
  {
    exists i, j, k :: 0 <= i < |q| && 0 <= j < |q[i]| && 0 <= k < |q[i][j]| && q[i][j][k] == Ask(IsDone, false)
  }

  // ----- Which items it finds -----

  predicate Holds(x: Item, a: Ask)
  {
    a.not != match a.term
      case Word(w) => Finds(x.text, w) || Finds(x.note, w)
      case Phrase(w) => Contains(x.text, w) || Contains(x.note, w)
      case IsDone => x.done
      case IsTodo => KindOf(x) == "todo"
      case HasNote => |x.note| > 0
  }

  predicate Fulfils(x: Item, p: Part)
  {
    forall i :: 0 <= i < |p| ==> exists j :: 0 <= j < |p[i]| && Holds(x, p[i][j])
  }

  // Row m is under an item that fulfils part n - 1, which is itself under one
  // that fulfils the part before, and so on.
  ghost predicate Nested(s: seq<Item>, m: int, q: Query, n: nat)
    requires n <= |q|
    decreases n
  {
    n == 0 || exists i :: i < m && Within(s, i, m) && Fulfils(s[i], q[n - 1]) && Nested(s, i, q, n - 1)
  }

  // The same, by looking once at the rows above. Those from i on have been
  // looked at, and the least depth among them is d.
  predicate Above(s: seq<Item>, i: nat, d: nat, q: Query, n: nat)
    requires i <= |s| && n <= |q|
    decreases i
  {
    if n == 0 then true
    else if i == 0 || d == 0 then false
    else if s[i - 1].depth >= d then Above(s, i - 1, d, q, n)
    else Above(s, i - 1, s[i - 1].depth, q, if Fulfils(s[i - 1], q[n - 1]) then n - 1 else n)
  }

  // What is under something is also under everything that this is under.
  lemma NestedBelow(s: seq<Item>, i: nat, j: nat, q: Query, n: nat)
    requires n <= |q| && Within(s, i, j) && Nested(s, i, q, n)
    ensures Nested(s, j, q, n)
  {
    if n > 0 {
      var k :| k < i && Within(s, k, i) && Fulfils(s[k], q[n - 1]) && Nested(s, k, q, n - 1);
      assert Within(s, k, j);
    }
  }

  lemma AboveSpec(s: seq<Item>, i: nat, d: nat, q: Query, n: nat, m: nat)
    requires n <= |q| && i <= m < |s|
    requires forall k :: i <= k <= m ==> s[k].depth >= d
    requires exists k :: i <= k <= m && s[k].depth == d
    requires n > 0 ==> forall k :: i <= k < m && Within(s, k, m) ==> !Fulfils(s[k], q[n - 1])
    ensures Above(s, i, d, q, n) <==> Nested(s, m, q, n)
    decreases i
  {
    if n == 0 { return; }
    var w :| i <= w <= m && s[w].depth == d;
    if i == 0 || d == 0 {
      forall k | k < m && Within(s, k, m) && Fulfils(s[k], q[n - 1]) ensures false {
        assert k < i;
        assert s[w].depth > s[k].depth;
      }
    } else if s[i - 1].depth >= d {
      assert !Within(s, i - 1, m);
      AboveSpec(s, i - 1, d, q, n, m);
    } else {
      assert Within(s, i - 1, m);
      if Fulfils(s[i - 1], q[n - 1]) {
        AboveSpec(s, i - 1, s[i - 1].depth, q, n - 1, i - 1) by {
        }
        if Nested(s, m, q, n) {
          var k :| k < m && Within(s, k, m) && Fulfils(s[k], q[n - 1]) && Nested(s, k, q, n - 1);
          assert k <= i - 1;
          assert Within(s, k, i - 1);
          NestedBelow(s, k, i - 1, q, n - 1);
        }
      } else {
        AboveSpec(s, i - 1, s[i - 1].depth, q, n, m);
      }
    }
  }

  // Whether row m is what the query asks for.
  opaque predicate Matches(s: seq<Item>, m: nat, q: Query)
    requires m < |s| && |q| > 0
    ensures Matches(s, m, q) <==> Fulfils(s[m], q[|q| - 1]) && Nested(s, m, q, |q| - 1)
  {
    AboveSpec(s, m, s[m].depth, q, |q| - 1, m);
    Fulfils(s[m], q[|q| - 1]) && Above(s, m, s[m].depth, q, |q| - 1)
  }
}
