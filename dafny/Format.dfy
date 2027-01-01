include "Outline.dfy"
include "Markup.dfy"
include "Dates.dfy"

// Formatting. The text of an item stays plain, so that searching, dates and
// time entries work as before. Which characters are bold, highlighted and so
// on is kept beside it, as marks in the item's metadata.
module Format {
  import opened Base
  import opened Text
  import opened Outline
  import Markup
  import Dates

  // The characters from `from` up to `to` have a style:
  //   b, i, u, s, c     bold, italic, underline, strikethrough, code
  //   bg-yellow         a highlight
  //   fg-red            a text colour
  //   a:https://...     a link
  datatype Mark = Mark(from: nat, to: nat, kind: string)

  function FormatKey(): string { "format" }

  function Colours(): seq<string> { ["red", "orange", "yellow", "green", "blue", "purple", "gray"] }

  predicate SafeLink(s: string)
  {
    StartsAt(s, 0, "https://") || StartsAt(s, 0, "http://") || StartsAt(s, 0, "mailto:")
  }

  // Only these styles are ever kept, whatever a file or a web page says.
  predicate GoodKind(k: string)
  {
    k in ["b", "i", "u", "s", "c"]
    || (|k| > 3 && (k[..3] == "bg-" || k[..3] == "fg-") && k[3..] in Colours())
    || (|k| > 2 && k[..2] == "a:" && SafeLink(k[2..]) && forall i :: 0 <= i < |k| ==> TextChar(k[i]) && !IsBlank(k[i]))
  }

  // Styles that replace each other: an item has one highlight at a place, one
  // text colour and one link.
  function Group(k: string): string
  {
    if |k| >= 3 && (k[..3] == "bg-" || k[..3] == "fg-") then k[..3]
    else if |k| >= 2 && k[..2] == "a:" then "a:" else k
  }

  ghost predicate Good(m: seq<Mark>) { forall j :: 0 <= j < |m| ==> GoodKind(m[j].kind) }

  // Whether character i has a style.
  predicate Styled(m: seq<Mark>, i: int, k: string)
  {
    exists j :: 0 <= j < |m| && m[j].kind == k && m[j].from <= i < m[j].to
  }

  lemma StyledConcat(a: seq<Mark>, b: seq<Mark>, i: int, k: string)
    ensures Styled(a + b, i, k) <==> Styled(a, i, k) || Styled(b, i, k)
  {
    var c := a + b;
    if Styled(a, i, k) { var j :| 0 <= j < |a| && a[j].kind == k && a[j].from <= i < a[j].to; assert c[j] == a[j]; }
    if Styled(b, i, k) { var j :| 0 <= j < |b| && b[j].kind == k && b[j].from <= i < b[j].to; assert c[|a| + j] == b[j]; }
  }

  lemma StyledCons(x: Mark, b: seq<Mark>, i: int, k: string)
    ensures Styled([x] + b, i, k) <==> (x.kind == k && x.from <= i < x.to) || Styled(b, i, k)
  {
    StyledConcat([x], b, i, k);
    assert [x][0] == x;
  }

  // ----- Cutting and moving marks along with their text -----

  // The marks of the characters from a up to b, counted from a.
  function Cut(m: seq<Mark>, a: nat, b: nat): (r: seq<Mark>)
    ensures Good(m) ==> Good(r)
  {
    if |m| == 0 then []
    else
      var from := if m[0].from < a then a else m[0].from;
      var to := if m[0].to > b then b else m[0].to;
      (if from < to then [Mark(from - a, to - a, m[0].kind)] else []) + Cut(m[1..], a, b)
  }

  lemma CutStyles(m: seq<Mark>, a: nat, b: nat, i: nat, k: string)
    ensures Styled(Cut(m, a, b), i, k) <==> a + i < b && Styled(m, a + i, k)
  {
    if |m| > 0 {
      CutStyles(m[1..], a, b, i, k);
      assert m == [m[0]] + m[1..];
      StyledCons(m[0], m[1..], a + i, k);
      var from := if m[0].from < a then a else m[0].from;
      var to := if m[0].to > b then b else m[0].to;
      if from < to { StyledCons(Mark(from - a, to - a, m[0].kind), Cut(m[1..], a, b), i, k); }
      else { assert Cut(m, a, b) == Cut(m[1..], a, b); }
    }
  }

  function Later(m: seq<Mark>, n: nat): (r: seq<Mark>)
    ensures |r| == |m|
    ensures forall j :: 0 <= j < |m| ==> r[j] == Mark(m[j].from + n, m[j].to + n, m[j].kind)
    ensures Good(m) ==> Good(r)
  {
    seq(|m|, j requires 0 <= j < |m| => Mark(m[j].from + n, m[j].to + n, m[j].kind))
  }

  lemma LaterStyles(m: seq<Mark>, n: nat, i: int, k: string)
    ensures Styled(Later(m, n), i, k) <==> Styled(m, i - n, k)
  {
    var r := Later(m, n);
    if Styled(m, i - n, k) { var j :| 0 <= j < |m| && m[j].kind == k && m[j].from <= i - n < m[j].to; assert r[j].from <= i < r[j].to; }
    if Styled(r, i, k) { var j :| 0 <= j < |r| && r[j].kind == k && r[j].from <= i < r[j].to; assert m[j].from <= i - n < m[j].to; }
  }

  // Adds a mark, united with those of the same style that it touches.
  function Add(m: seq<Mark>, x: Mark): (r: seq<Mark>)
    ensures Good(m) && GoodKind(x.kind) ==> Good(r)
  {
    if x.from >= x.to then m
    else if |m| == 0 then [x]
    else if m[0].kind == x.kind && m[0].from <= x.to && x.from <= m[0].to && m[0].from < m[0].to then
      Add(m[1..], Mark(if m[0].from < x.from then m[0].from else x.from, if m[0].to > x.to then m[0].to else x.to, x.kind))
    else [m[0]] + Add(m[1..], x)
  }

  lemma AddStyles(m: seq<Mark>, x: Mark, i: int, k: string)
    ensures Styled(Add(m, x), i, k) <==> Styled(m, i, k) || (x.kind == k && x.from <= i < x.to)
    decreases |m|
  {
    if x.from >= x.to { return; }
    if |m| == 0 { assert Add(m, x) == [x]; assert [x][0] == x; return; }
    assert m == [m[0]] + m[1..];
    StyledCons(m[0], m[1..], i, k);
    if m[0].kind == x.kind && m[0].from <= x.to && x.from <= m[0].to && m[0].from < m[0].to {
      AddStyles(m[1..], Mark(if m[0].from < x.from then m[0].from else x.from, if m[0].to > x.to then m[0].to else x.to, x.kind), i, k);
    } else {
      AddStyles(m[1..], x, i, k);
      StyledCons(m[0], Add(m[1..], x), i, k);
    }
  }

  function AddAll(m: seq<Mark>, more: seq<Mark>): (r: seq<Mark>)
    ensures Good(m) && Good(more) ==> Good(r)
    decreases |more|
  {
    if |more| == 0 then m else AddAll(Add(m, more[0]), more[1..])
  }

  lemma AddAllStyles(m: seq<Mark>, more: seq<Mark>, i: int, k: string)
    ensures Styled(AddAll(m, more), i, k) <==> Styled(m, i, k) || Styled(more, i, k)
    decreases |more|
  {
    if |more| > 0 {
      AddAllStyles(Add(m, more[0]), more[1..], i, k);
      AddStyles(m, more[0], i, k);
      assert more == [more[0]] + more[1..];
      StyledCons(more[0], more[1..], i, k);
    }
  }

  // Marks for two texts, one after the other. The first one has n characters.
  function Joined(a: seq<Mark>, n: nat, b: seq<Mark>): (r: seq<Mark>)
    ensures Good(a) && Good(b) ==> Good(r)
  {
    AddAll(a, Later(b, n))
  }

  // ----- Applying and removing a style -----

  // Takes the styles of a group away from the characters from a up to b.
  function Clear(m: seq<Mark>, a: nat, b: nat, group: string): (r: seq<Mark>)
    ensures Good(m) ==> Good(r)
  {
    if |m| == 0 then []
    else
      var x := m[0];
      (if (group != "" && Group(x.kind) != group) || x.to <= a || b <= x.from || a >= b then [x]
       else (if x.from < a then [x.(to := a)] else []) + (if b < x.to then [x.(from := b)] else []))
      + Clear(m[1..], a, b, group)
  }

  // Nothing else changes: other characters keep every style, and these keep
  // the styles of other groups. An empty group stands for all of them.
  lemma ClearStyles(m: seq<Mark>, a: nat, b: nat, group: string, i: int, k: string)
    ensures Styled(Clear(m, a, b, group), i, k) <==>
            Styled(m, i, k) && !(a <= i < b && (group == "" || Group(k) == group))
  {
    if |m| > 0 {
      ClearStyles(m[1..], a, b, group, i, k);
      var x := m[0];
      assert m == [x] + m[1..];
      StyledCons(x, m[1..], i, k);
      var rest := Clear(m[1..], a, b, group);
      if (group != "" && Group(x.kind) != group) || x.to <= a || b <= x.from || a >= b { StyledCons(x, rest, i, k); }
      else {
        var one := if x.from < a then [x.(to := a)] else [];
        var two := if b < x.to then [x.(from := b)] else [];
        StyledConcat(one + two, rest, i, k);
        StyledConcat(one, two, i, k);
        assert Clear(m, a, b, group) == one + two + rest;
        assert Styled(one, i, k) <==> x.kind == k && x.from <= i < x.to && i < a by { if x.from < a { assert one[0] == x.(to := a); } }
        assert Styled(two, i, k) <==> x.kind == k && x.from <= i < x.to && b <= i by { if b < x.to { assert two[0] == x.(from := b); } }
      }
    }
  }

  predicate AllStyled(m: seq<Mark>, a: nat, b: nat, k: string)
  {
    forall i :: a <= i < b ==> Styled(m, i, k)
  }

  function Apply(m: seq<Mark>, a: nat, b: nat, k: string): (r: seq<Mark>)
    ensures Good(m) ==> Good(r)
  {
    var c := Clear(m, a, b, Group(k));
    if GoodKind(k) then Add(c, Mark(a, b, k)) else c
  }

  lemma ApplyStyles(m: seq<Mark>, a: nat, b: nat, k: string, i: int, j: string)
    requires GoodKind(k)
    ensures a <= i < b && Group(j) == Group(k) ==> (Styled(Apply(m, a, b, k), i, j) <==> j == k)
    ensures !(a <= i < b && Group(j) == Group(k)) ==> (Styled(Apply(m, a, b, k), i, j) <==> Styled(m, i, j))
  {
    ClearStyles(m, a, b, Group(k), i, j);
    AddStyles(Clear(m, a, b, Group(k)), Mark(a, b, k), i, j);
    assert Group(k) != "";
  }

  // A style button: removes the style if all of the characters have it, and
  // applies it otherwise.
  function Toggle(m: seq<Mark>, a: nat, b: nat, k: string): (r: seq<Mark>)
    ensures Good(m) ==> Good(r)
  {
    if GoodKind(k) && AllStyled(m, a, b, k) then Clear(m, a, b, Group(k)) else Apply(m, a, b, k)
  }

  function ToggleAll(m: seq<Mark>, a: nat, b: nat, kinds: seq<string>): (r: seq<Mark>)
    ensures Good(m) ==> Good(r)
    decreases |kinds|
  {
    if |kinds| == 0 then m else ToggleAll(Toggle(m, a, b, kinds[0]), a, b, kinds[1..])
  }

  // ----- Typing -----

  // The styles that typing at p gives to new characters: those of the
  // character before, except that a link does not grow, or, when characters
  // are replaced, those of the first one.
  function Continued(m: seq<Mark>, at: nat, links: bool, n: nat): (r: seq<Mark>)
    ensures Good(m) ==> Good(r)
  {
    if |m| == 0 then []
    else (if m[0].from <= at < m[0].to && (links || Group(m[0].kind) != "a:") then [Mark(0, n, m[0].kind)] else [])
         + Continued(m[1..], at, links, n)
  }

  // Characters p up to q of a text with `len` characters give way to n new ones.
  function Splice(m: seq<Mark>, len: nat, p: nat, q: nat, n: nat): (r: seq<Mark>)
    requires p <= q <= len
    ensures Good(m) ==> Good(r)
  {
    var inside := p > 0 && q == p;
    var links := q > p || (p > 0 && p < len && LinkAt(m, p - 1) != "" && LinkAt(m, p - 1) == LinkAt(m, p));
    var fresh_ := if q > p then Continued(m, p, true, n) else if inside then Continued(m, p - 1, links, n) else [];
    Joined(Joined(Cut(m, 0, p), p, fresh_), p + n, Cut(m, q, len))
  }

  function LinkAt(m: seq<Mark>, i: nat): string
  {
    if |m| == 0 then "" else if m[0].from <= i < m[0].to && Group(m[0].kind) == "a:" then m[0].kind else LinkAt(m[1..], i)
  }

  lemma ContinuedInside(m: seq<Mark>, at: nat, links: bool, n: nat, i: int, k: string)
    ensures Styled(Continued(m, at, links, n), i, k) ==> 0 <= i < n
  {
    if |m| > 0 {
      ContinuedInside(m[1..], at, links, n, i, k);
      if m[0].from <= at < m[0].to && (links || Group(m[0].kind) != "a:") {
        StyledCons(Mark(0, n, m[0].kind), Continued(m[1..], at, links, n), i, k);
      } else { assert Continued(m, at, links, n) == Continued(m[1..], at, links, n); }
    }
  }

  // Typing does not change how the characters before and after it look.
  lemma SpliceStyles(m: seq<Mark>, len: nat, p: nat, q: nat, n: nat, i: nat, k: string)
    requires p <= q <= len
    ensures i < p ==> (Styled(Splice(m, len, p, q, n), i, k) <==> Styled(m, i, k))
    ensures q <= i < len ==> (Styled(Splice(m, len, p, q, n), i - q + p + n, k) <==> Styled(m, i, k))
  {
    var inside := p > 0 && q == p;
    var links := q > p || (p > 0 && p < len && LinkAt(m, p - 1) != "" && LinkAt(m, p - 1) == LinkAt(m, p));
    var fresh_ := if q > p then Continued(m, p, true, n) else if inside then Continued(m, p - 1, links, n) else [];
    var head := Cut(m, 0, p);
    var tail := Cut(m, q, len);
    var both := Joined(head, p, fresh_);
    forall t: nat | true
      ensures Styled(Splice(m, len, p, q, n), t, k) <==>
              Styled(head, t, k) || Styled(fresh_, t - p, k) || Styled(tail, t - p - n, k)
    {
      AddAllStyles(both, Later(tail, p + n), t, k);
      LaterStyles(tail, p + n, t, k);
      AddAllStyles(head, Later(fresh_, p), t, k);
      LaterStyles(fresh_, p, t, k);
    }
    if i < p {
      CutStyles(m, 0, p, i, k);
      ContinuedInside(m, p, true, n, i - p, k);
      if p > 0 { ContinuedInside(m, p - 1, links, n, i - p, k); }
      assert !Styled(fresh_, i - p, k);
      assert !Styled(tail, i - p - n, k);
    }
    if q <= i < len {
      var t := i - q + p + n;
      CutStyles(m, 0, p, t, k);
      CutStyles(m, q, len, i - q, k);
      ContinuedInside(m, p, true, n, t - p, k);
      if p > 0 { ContinuedInside(m, p - 1, links, n, t - p, k); }
      assert !Styled(fresh_, t - p, k);
    }
  }

  // Where an edit happened: how many characters at the start and at the end
  // are the same. The new characters end at the cursor.
  function SameStart(a: string, b: string, i: nat, most: nat): (r: nat)
    requires i <= most <= |a| && most <= |b|
    ensures i <= r <= most
    ensures forall k :: i <= k < r ==> a[k] == b[k]
    decreases most - i
  {
    if i < most && a[i] == b[i] then SameStart(a, b, i + 1, most) else i
  }

  function SameEnd(a: string, b: string, i: nat, most: nat): (r: nat)
    requires i <= most <= |a| && most <= |b|
    requires a[|a| - i..] == b[|b| - i..]
    ensures i <= r <= most
    ensures a[|a| - r..] == b[|b| - r..]
    decreases most - i
  {
    assert i < most && a[|a| - 1 - i] == b[|b| - 1 - i] ==> a[|a| - (i + 1)..] == b[|b| - (i + 1)..] by {
      if i < most && a[|a| - 1 - i] == b[|b| - 1 - i] {
        assert a[|a| - (i + 1)..] == [a[|a| - 1 - i]] + a[|a| - i..];
        assert b[|b| - (i + 1)..] == [b[|b| - 1 - i]] + b[|b| - i..];
      }
    }
    if i < most && a[|a| - 1 - i] == b[|b| - 1 - i] then SameEnd(a, b, i + 1, most) else i
  }

  // The marks after a text was edited, and where the new characters are.
  function Edited(m: seq<Mark>, a: string, b: string, cursor: nat): (r: (seq<Mark>, nat, nat))
    ensures Good(m) ==> Good(r.0)
  {
    var least := if |a| < |b| then |a| else |b|;
    var after := if cursor > |b| then 0 else |b| - cursor;
    var e := SameEnd(a, b, 0, if after < least then after else least);
    var p := SameStart(a, b, 0, least - e);
    (Splice(m, |a|, p, |a| - e, |b| - e - p), p, |b| - e)
  }

  // ----- Marks as text -----

  // Each mark is written as "0 5 b ".
  function MarksText(m: seq<Mark>): string
  {
    if |m| == 0 then "" else MarkText(m[0]) + MarksText(m[1..])
  }

  function MarkText(x: Mark): string { Dates.NatText(x.from) + " " + Dates.NatText(x.to) + " " + x.kind + " " }

  function BlankAt(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    ensures forall k :: i <= k < r ==> s[k] != ' '
    ensures r < |s| ==> s[r] == ' '
    decreases |s| - i
  {
    if i == |s| || s[i] == ' ' then i else BlankAt(s, i + 1)
  }

  // Reads marks, and leaves out what is not one.
  function ReadMarks(s: string, i: nat): (r: seq<Mark>)
    requires i <= |s|
    ensures Good(r)
    decreases |s| - i
  {
    var a := BlankAt(s, i);
    if a == |s| then [] else
    var b := BlankAt(s, a + 1);
    if b == |s| then [] else
    var c := BlankAt(s, b + 1);
    var rest := if c < |s| then ReadMarks(s, c + 1) else [];
    match (Dates.Digits(s[i..a]), Dates.Digits(s[a + 1..b]))
    case (Some(from), Some(to)) => if GoodKind(s[b + 1..c]) then [Mark(from, to, s[b + 1..c])] + rest else rest
    case _ => rest
  }

  lemma BlankAfter(s: string, i: nat, w: string, rest: string)
    requires i <= |s| && s[i..] == w + " " + rest
    requires forall k :: 0 <= k < |w| ==> w[k] != ' '
    ensures i + |w| < |s| && BlankAt(s, i) == i + |w| && s[i..i + |w|] == w && s[i + |w| + 1..] == rest
  {
    assert s[i..] == w + (" " + rest);
    Markup.Suffix(s, i, w, " " + rest);
    Markup.Suffix(s, i + |w|, " ", rest);
    var r := BlankAt(s, i);
    assert s[i + |w|] == " "[0];
    if r < i + |w| { assert s[r] == w[r - i]; }
  }

  lemma KindHasNoBlank(k: string)
    requires GoodKind(k)
    ensures forall i :: 0 <= i < |k| ==> k[i] != ' '
  {
    if |k| > 3 && (k[..3] == "bg-" || k[..3] == "fg-") && k[3..] in Colours() {
      assert k == k[..3] + k[3..];
    }
  }

  // Marks that are written are read back unchanged.
  lemma MarksRoundTrip(m: seq<Mark>, s: string, i: nat)
    requires Good(m) && i <= |s| && s[i..] == MarksText(m)
    ensures ReadMarks(s, i) == m
    decreases |m|
  {
    if |m| == 0 { assert i == |s|; return; }
    var x := m[0];
    var f, t := Dates.NatText(x.from), Dates.NatText(x.to);
    var more := MarksText(m[1..]);
    assert s[i..] == f + " " + (t + " " + x.kind + " " + more);
    BlankAfter(s, i, f, t + " " + x.kind + " " + more);
    var a := i + |f|;
    assert s[a + 1..] == t + " " + (x.kind + " " + more);
    BlankAfter(s, a + 1, t, x.kind + " " + more);
    var b := a + 1 + |t|;
    KindHasNoBlank(x.kind);
    BlankAfter(s, b + 1, x.kind, more);
    Dates.NatRoundTrip(x.from);
    Dates.NatRoundTrip(x.to);
    MarksRoundTrip(m[1..], s, b + 1 + |x.kind| + 1);
    assert m == [x] + m[1..];
  }

  // ----- Marks of an item -----

  function MarksOf(x: Item): (r: seq<Mark>)
    ensures Good(r)
  {
    match Get(x.meta, FormatKey())
    case None => []
    case Some(v) => Cut(ReadMarks(v, 0), 0, |x.text|)
  }

  function WithMarks(x: Item, m: seq<Mark>): (r: Item)
    ensures CleanItem(x) ==> CleanItem(r)
    ensures r == x.(meta := r.meta)
  {
    if |m| > 0 then x.(meta := Put(x.meta, FormatKey(), ToNote(MarksText(m))))
    else if Get(x.meta, FormatKey()).Some? then x.(meta := Drop(x.meta, FormatKey())) else x
  }

  // ----- What to draw -----

  // The styles of character i.
  function KindsAt(m: seq<Mark>, i: nat): (r: seq<string>)
    ensures forall k :: k in r <==> Styled(m, i, k)
  {
    if |m| == 0 then []
    else
      assert m == [m[0]] + m[1..];
      assert forall k :: Styled(m, i, k) <==> (m[0].kind == k && m[0].from <= i < m[0].to) || Styled(m[1..], i, k) by {
        forall k ensures Styled(m, i, k) <==> (m[0].kind == k && m[0].from <= i < m[0].to) || Styled(m[1..], i, k) {
          StyledCons(m[0], m[1..], i, k);
        }
      }
      (if m[0].from <= i < m[0].to then [m[0].kind] else []) + KindsAt(m[1..], i)
  } by method {
    r := [];
    var k := |m|;
    while k > 0
      invariant 0 <= k <= |m| && r == KindsAt(m[k..], i)
    {
      k := k - 1;
      assert m[k..][0] == m[k] && m[k..][1..] == m[k + 1..];
      if m[k].from <= i < m[k].to { r := [m[k].kind] + r; }
    }
    assert m[0..] == m;
  }

  // The first place after i where a mark begins or ends, if it is before e.
  function NextEdge(m: seq<Mark>, i: nat, k: nat, e: nat): (r: nat)
    requires k <= |m| && i < e
    ensures i < r <= e
    decreases |m| - k
  {
    if k == |m| then e
    else NextEdge(m, i, k + 1, if i < m[k].from < e then m[k].from else if i < m[k].to < e then m[k].to else e)
  }

  datatype Piece = Piece(kind: Kind, text: string, kinds: seq<string>)

  function JoinPieces(r: seq<Piece>): string
  {
    if |r| == 0 then "" else r[0].text + JoinPieces(r[1..])
  }

  lemma JoinPiecesConcat(a: seq<Piece>, b: seq<Piece>)
    ensures JoinPieces(a + b) == JoinPieces(a) + JoinPieces(b)
  {
    if |a| == 0 { assert a + b == b; } else { assert (a + b)[1..] == a[1..] + b; JoinPiecesConcat(a[1..], b); }
  }

  lemma JoinPiecesSnoc(r: seq<Piece>, x: Piece)
    ensures JoinPieces(r + [x]) == JoinPieces(r) + x.text
  {
    JoinPiecesConcat(r, [x]);
    assert [x][1..] == [];
  }

  // Splits a segment that starts at character `at` where the styles change.
  function Split(t: string, kind: Kind, m: seq<Mark>, at: nat, a: nat, acc: Stack<Piece>): (r: Stack<Piece>)
    requires a <= |t|
    ensures JoinPieces(r.Seq()) == JoinPieces(acc.Seq()) + t[a..]
    decreases |t| - a
  {
    if a == |t| then acc
    else
      var i := NextEdge(m, at + a, 0, at + |t|) - at;
      var one := Piece(kind, t[a..i], KindsAt(m, at + a));
      JoinPiecesSnoc(acc.Seq(), one);
      assert t[a..] == t[a..i] + t[i..];
      Split(t, kind, m, at, i, Push(acc, one))
  }

  function PiecesFrom(g: seq<Segment>, k: nat, m: seq<Mark>, at: nat, acc: Stack<Piece>): (r: seq<Piece>)
    requires k <= |g|
    ensures JoinPieces(r) == JoinPieces(acc.Seq()) + JoinSegments(g[k..])
    decreases |g| - k
  {
    if k == |g| then acc.Seq()
    else
      JoinPiecesSnoc(acc.Seq(), Piece(g[k].kind, g[k].text, []));
      assert g[k..][0] == g[k] && g[k..][1..] == g[k + 1..];
      PiecesFrom(g, k + 1, m, at + |g[k].text|, if |m| == 0 then Push(acc, Piece(g[k].kind, g[k].text, [])) else Split(g[k].text, g[k].kind, m, at, 0, acc))
  }

  // Drawing a text never changes, drops or reorders any of it.
  function Pieces(x: Item): (r: seq<Piece>)
    ensures JoinPieces(r) == x.text
  {
    PiecesFrom(Segments(x.text), 0, MarksOf(x), 0, Empty)
  }

  // ----- Reading and writing HTML -----

  // A text that is read together with its tags. `open` has the tags that are
  // open, the styles they stand for, and where they began.
  datatype Open = Open(tag: string, kinds: seq<string>, from: nat)
  datatype Rich = Rich(parts: Stack<string>, size: nat, open: seq<Open>, marks: seq<Mark>)

  function NoText(): Rich { Rich(Empty, 0, [], []) }

  function Write(r: Rich, t: string): Rich { r.(parts := Push(r.parts, t), size := r.size + |t|) }

  function KindMarks(kinds: seq<string>, from: nat, to: nat): (r: seq<Mark>)
    ensures Good(r)
  {
    if |kinds| == 0 || from >= to then []
    else (if GoodKind(kinds[0]) then [Mark(from, to, kinds[0])] else []) + KindMarks(kinds[1..], from, to)
  }

  function Lowered(s: string): string { seq(|s|, i requires 0 <= i < |s| => if 'A' <= s[i] <= 'Z' then Lower(s[i]) else s[i]) }

  predicate Mentions(s: string, p: string) { FindStr(s, 0, p) < |s| }

  function ColourIn(class_: string, prefix: string, group: string, i: nat): seq<string>
    requires i <= |Colours()|
    decreases |Colours()| - i
  {
    if i == |Colours()| then
      (if Mentions(class_, prefix + "teal") then [group + "green"] else if Mentions(class_, prefix + "sky") then [group + "blue"]
       else if Mentions(class_, prefix + "pink") then [group + "red"] else [])
    else if Mentions(class_, prefix + Colours()[i]) then [group + Colours()[i]]
    else ColourIn(class_, prefix, group, i + 1)
  }

  function AttrOf(a: seq<Pair>, k: string): string { match Get(a, k) case Some(v) => v case None => "" }

  // The styles that a tag stands for. This knows plain HTML, the spans of
  // Google Docs, and the classes that Workflowy uses for colours.
  function KindsOf(name: string, attrs: seq<Pair>): seq<string>
  {
    var style := Lowered(AttrOf(attrs, "style"));
    var class_ := " " + AttrOf(attrs, "class");
    if (name == "b" || name == "strong") && !Mentions(style, "font-weight:normal") then ["b"]
    else if name == "i" || name == "em" then ["i"]
    else if name == "u" || name == "ins" then ["u"]
    else if name == "s" || name == "strike" || name == "del" then ["s"]
    else if name == "code" then ["c"]
    else if name == "a" then
      (if SafeLink(AttrOf(attrs, "href")) then ["a:" + AttrOf(attrs, "href")] else [])
    else if name == "mark" || name == "span" || name == "font" then
      var bg := ColourIn(class_, " bc-", "bg-", 0);
      bg + (if name == "mark" && |bg| == 0 then ["bg-yellow"] else [])
      + ColourIn(class_, " c-", "fg-", 0)
      + (if Mentions(style, "font-weight:700") || Mentions(style, "font-weight:bold") then ["b"] else [])
      + (if Mentions(style, "font-style:italic") then ["i"] else [])
      + (if Mentions(style, "line-through") then ["s"] else [])
      + (if Mentions(style, "text-decoration:underline") then ["u"] else [])
    else []
  }

  predicate StyleTag(name: string)
  {
    name in ["b", "strong", "i", "em", "u", "ins", "s", "strike", "del", "code", "a", "mark", "span", "font"]
  }

  function OpenTag(r: Rich, name: string, attrs: seq<Pair>): Rich
  {
    r.(open := r.open + [Open(name, KindsOf(name, attrs), r.size)])
  }

  function LastOpen(open: seq<Open>, name: string): (r: Option<nat>)
    ensures r.Some? ==> r.value < |open|
  {
    if |open| == 0 then None
    else if open[|open| - 1].tag == name then Some(|open| - 1) else LastOpen(open[..|open| - 1], name)
  }

  function CloseTag(r: Rich, name: string): Rich
  {
    match LastOpen(r.open, name)
    case None => r
    case Some(j) => r.(open := r.open[..j] + r.open[j + 1..], marks := AddAll(r.marks, KindMarks(r.open[j].kinds, r.open[j].from, r.size)))
  }

  function OpenMarks(open: seq<Open>, size: nat): seq<Mark>
  {
    if |open| == 0 then [] else KindMarks(open[0].kinds, open[0].from, size) + OpenMarks(open[1..], size)
  }

  // The text without extra white space, and its marks.
  function Finish(r: Rich): (t: (string, seq<Mark>))
    ensures CleanText(t.0)
  {
    var s := ToText(Concat(r.parts.Seq()));
    var m := AddAll(r.marks, OpenMarks(r.open, r.size));
    var a := SkipBlank(s, 0);
    var b := SkipBlankBack(s, a, |s|);
    var core := s[a..b];
    (Narrow(core, 0, Empty), if |m| == 0 then [] else Moved(Cut(m, a, b), core))
  }

  predicate Kept(s: string, i: nat)
    requires i < |s|
  {
    !IsBlank(s[i]) || (i > 0 && !IsBlank(s[i - 1]))
  }

  // Every run of white space becomes one space.
  function Narrow(s: string, i: nat, acc: Stack<char>): (r: string)
    requires i <= |s| && CleanText(acc.Seq()) && CleanText(s)
    ensures CleanText(r)
    decreases |s| - i
  {
    if i == |s| then acc.Seq()
    else Narrow(s, i + 1, if Kept(s, i) then Push(acc, if IsBlank(s[i]) then ' ' else s[i]) else acc)
  }

  function KeptBefore(s: string, i: nat, to: nat, n: nat): nat
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| || i >= to then n else KeptBefore(s, i + 1, to, if Kept(s, i) then n + 1 else n)
  }

  function Moved(m: seq<Mark>, s: string): seq<Mark>
  {
    if |m| == 0 then [] else
      var a, b := KeptBefore(s, 0, m[0].from, 0), KeptBefore(s, 0, m[0].to, 0);
      (if a < b then [Mark(a, b, m[0].kind)] else []) + Moved(m[1..], s)
  }

  // The next text of the same document. What is open stays open.
  function Next(r: Rich): Rich
  {
    Rich(Empty, 0, seq(|r.open|, j requires 0 <= j < |r.open| => r.open[j].(from := 0)), [])
  }

  // A text with formatting as HTML inside it, as Workflowy writes it.
  function FromHtml(s: string, i: nat, r: Rich): Rich
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then r
    else
      var (t, j) := Markup.Next(s, i);
      FromHtml(s, j, match t
        case Start(name, attrs, closed) =>
          if StyleTag(name) then (if closed then r else OpenTag(r, name, attrs))
          else if name in ["mention", "time"] then r else Write(r, s[i..j])
        case Stop(name) => if StyleTag(name) then CloseTag(r, name) else if name in ["mention", "time"] then r else Write(r, s[i..j])
        case Chars(raw) => Write(r, Markup.Unescape(raw))
        case Other(raw) => Write(r, raw))
  }

  function TagsFor(kinds: seq<string>): (string, string)
  {
    if |kinds| == 0 then ("", "")
    else
      var (a, b) := TagsFor(kinds[1..]);
      var k := kinds[0];
      if k in ["b", "i", "u", "s"] then ("<" + k + ">" + a, b + "</" + k + ">")
      else if k == "c" then ("<code>" + a, b + "</code>")
      else if |k| > 2 && k[..2] == "a:" then ("<a href=\"" + Markup.Escape(k[2..]) + "\">" + a, b + "</a>")
      else if |k| > 3 && k[..3] == "bg-" then ("<span class=\"colored bc-" + Markup.Escape(k[3..]) + "\" style=\"background-color:" + Shade(k[3..]) + "\">" + a, b + "</span>")
      else if |k| > 3 && k[..3] == "fg-" then ("<span class=\"colored c-" + Markup.Escape(k[3..]) + "\" style=\"color:" + Markup.Escape(k[3..]) + "\">" + a, b + "</span>")
      else (a, b)
  }

  function Shade(colour: string): string
  {
    if colour == "red" then "#fbd3d0" else if colour == "orange" then "#fde0c2" else if colour == "yellow" then "#fff3a3"
    else if colour == "green" then "#cdeed3" else if colour == "blue" then "#cfe4fb" else if colour == "purple" then "#e5d8fa" else "#e3e6e8"
  }

  function PieceHtml(p: Piece): string
  {
    var (a, b) := TagsFor(p.kinds);
    a + Markup.Escape(p.text) + b
  }

  function ToHtml(x: Item): string
  {
    var p := Pieces(x);
    if Get(x.meta, FormatKey()).None? then Markup.Escape(x.text)
    else Concat(seq(|p|, i requires 0 <= i < |p| => PieceHtml(p[i])))
  }
}
