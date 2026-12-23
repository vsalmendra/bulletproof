include "Edits.dfy"
include "Markup.dfy"

// The backup format. It is OPML, the format outliners use to exchange
// outlines, so a backup can also be opened in other applications.
module Opml {
  import opened Base
  import opened Text
  import opened Outline
  import opened Edits
  import opened Markup

  datatype Result = Bad(why: string) | Good(items: seq<Item>)

  // ----- Writing -----

  function MetaPrefix(): string { "_meta-" }

  function MetaAttrs(m: Meta): (r: seq<Pair>)
    ensures |r| == |m|
    ensures forall k :: 0 <= k < |m| ==> r[k] == Pair(MetaPrefix() + m[k].key, m[k].value)
  {
    seq(|m|, k requires 0 <= k < |m| => Pair(MetaPrefix() + m[k].key, m[k].value))
  }

  function ItemAttrs(x: Item): seq<Pair>
  {
    [Pair("text", x.text)]
    + (if x.note == "" then [] else [Pair("_note", x.note)])
    + (if x.done then [Pair("_complete", "true")] else [])
    + (if x.collapsed then [Pair("_collapsed", "true")] else [])
    + MetaAttrs(x.meta)
  }

  function Closers(n: nat): string
  {
    if n == 0 then "" else StopText("outline") + Closers(n - 1)
  }

  function Footer(): string { "\n</body></opml>" }

  // The rows from k on, when `open` items are still open.
  function RowsText(s: seq<Item>, k: nat, open: nat): string
    requires k <= |s| && WF(s)
    requires open == if k == 0 then 0 else s[k - 1].depth + 1
    decreases |s| - k
  {
    if k == |s| then Closers(open) + Footer()
    else Closers(open - s[k].depth) + "\n" + StartText("outline", ItemAttrs(s[k])) + RowsText(s, k + 1, s[k].depth + 1)
  } by method {
    var parts: Stack<string> := Empty;
    var j, o := k, open;
    while j < |s|
      invariant k <= j <= |s|
      invariant o == if j == 0 then 0 else s[j - 1].depth + 1
      invariant Concat(parts.Seq()) + RowsText(s, j, o) == RowsText(s, k, open)
    {
      var t := Closers(o - s[j].depth) + "\n" + StartText("outline", ItemAttrs(s[j]));
      ConcatSnoc(parts.Seq(), t);
      parts := Push(parts, t);
      o := s[j].depth + 1;
      j := j + 1;
    }
    ConcatSnoc(parts.Seq(), Closers(o) + Footer());
    return Concat(Push(parts, Closers(o) + Footer()).Seq());
  }

  function OpmlAttrs(): seq<Pair> { [Pair("version", "2.0"), Pair("bulletproof", "1")] }

  function Write(s: seq<Item>): string
    requires WF(s)
  {
    "<?xml version='1.0' encoding='UTF-8'?>"
    + StartText("opml", OpmlAttrs())
    + StartText("head", [])
    + StopText("head")
    + StartText("body", [])
    + RowsText(s, 0, 0)
  }

  // ----- Reading -----

  function MetaOf(a: seq<Pair>): (r: Meta)
    ensures CleanMeta(r)
  {
    if |a| == 0 then []
    else if StartsAt(a[0].key, 0, MetaPrefix()) && Key(a[0].key[|MetaPrefix()|..]) then
      [Pair(a[0].key[|MetaPrefix()|..], ToNote(a[0].value))] + MetaOf(a[1..])
    else MetaOf(a[1..])
  }

  function Attr(a: seq<Pair>, k: string): string
  {
    match Get(a, k) case Some(v) => v case None => ""
  }

  predicate Yes(a: seq<Pair>, k: string) { Attr(a, k) == "true" }

  // Workflowy writes formatting as HTML inside the text. This keeps the words
  // and leaves out the formatting.
  function WithoutTags(s: string, i: nat): string
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then ""
    else
      var (t, j) := Next(s, i);
      (match t
       case Start(name, attrs, closed) =>
         if name in ["b", "i", "u", "s", "a", "code", "span", "strong", "em", "mention", "time"] then "" else s[i..j]
       case Stop(name) =>
         if name in ["b", "i", "u", "s", "a", "code", "span", "strong", "em", "mention", "time"] then "" else s[i..j]
       case Chars(raw) => Unescape(raw)
       case Other(raw) => raw)
      + WithoutTags(s, j)
  }

  // `own` is true for files this application wrote.
  function ItemOf(a: seq<Pair>, own: bool, id: nat, depth: nat): (r: Item)
    ensures CleanItem(r) && r.id == id && r.depth == depth
  {
    var text := Attr(a, "text");
    var note := if Get(a, "_note").Some? then Attr(a, "_note") else Attr(a, "note");
    Item(id, depth,
         ToText(if own then text else WithoutTags(text, 0)),
         ToNote(if own then note else WithoutTags(note, 0)),
         Yes(a, "_complete") || Yes(a, "complete"),
         Yes(a, "_collapsed") || Yes(a, "collapsed"),
         MetaOf(a))
  }

  // Rows numbered from zero, as the reader gives them.
  ghost predicate Numbered(s: seq<Item>) { forall k :: 0 <= k < |s| ==> s[k].id == k }

  // Reads from position i. `open` counts the items that are still open, and
  // `seen` says whether the start of the document has been read. The file has
  // to be complete: a truncated one is refused instead of partly restored.
  function ReadRows(s: string, i: nat, own: bool, seen: bool, open: nat, acc: Stack<Item>, n: nat): (r: Result)
    requires i <= |s| && n == acc.Size()
    requires WF(acc.Seq()) && Clean(acc.Seq()) && Numbered(acc.Seq())
    requires open <= if n == 0 then 0 else acc.Seq()[n - 1].depth + 1
    ensures r.Good? ==> WF(r.items) && Clean(r.items) && Numbered(r.items)
    decreases |s| - i
  {
    if i == |s| then Bad(if seen then "The file is incomplete." else "This is not an outline file.")
    else
      var (t, j) := Next(s, i);
      match t
      case Start(name, attrs, closed) =>
        if name == "opml" then ReadRows(s, j, Get(attrs, "bulletproof").Some?, true, open, acc, n)
        else if name == "outline" then
          var x := ItemOf(attrs, own, n, open);
          var acc' := Push(acc, x);
          assert acc'.Seq() == acc.Seq() + [x];
          ReadRows(s, j, own, seen, if closed then open else open + 1, acc', n + 1)
        else ReadRows(s, j, own, seen, open, acc, n)
      case Stop(name) =>
        if name == "outline" then
          if open == 0 then Bad("The file is damaged.") else ReadRows(s, j, own, seen, open - 1, acc, n)
        else if name == "opml" then
          if open == 0 && seen then Good(acc.Seq()) else Bad("The file is damaged.")
        else ReadRows(s, j, own, seen, open, acc, n)
      case Chars(_) => ReadRows(s, j, own, seen, open, acc, n)
      case Other(_) => ReadRows(s, j, own, seen, open, acc, n)
  }

  function Read(s: string): (r: Result)
    ensures r.Good? ==> Valid(Doc(r.items, |r.items|))
  {
    ReadRows(s, 0, false, false, 0, Empty, 0)
  }

  // ----- A backup restores exactly what was saved -----

  lemma GetSkip(a: seq<Pair>, b: seq<Pair>, k: string)
    requires forall i :: 0 <= i < |a| ==> a[i].key != k
    ensures Get(a + b, k) == Get(b, k)
  {
    if |a| == 0 { assert a + b == b; }
    else { assert (a + b)[1..] == a[1..] + b; GetSkip(a[1..], b, k); }
  }

  lemma GetNone(a: seq<Pair>, k: string)
    requires forall i :: 0 <= i < |a| ==> a[i].key != k
    ensures Get(a, k) == None
  {}

  lemma MetaOfConcat(a: seq<Pair>, b: seq<Pair>)
    ensures MetaOf(a + b) == MetaOf(a) + MetaOf(b)
  {
    if |a| == 0 { assert a + b == b; }
    else { assert (a + b)[1..] == a[1..] + b; MetaOfConcat(a[1..], b); }
  }

  lemma MetaOfAttrs(m: Meta)
    requires CleanMeta(m)
    ensures MetaOf(MetaAttrs(m)) == m
  {
    if |m| > 0 {
      var a := MetaAttrs(m);
      assert a[1..] == MetaAttrs(m[1..]);
      assert a[0].key[..|MetaPrefix()|] == MetaPrefix();
      assert a[0].key[|MetaPrefix()|..] == m[0].key;
      MetaOfAttrs(m[1..]);
      assert m == [m[0]] + m[1..];
    }
  }

  lemma MetaOfPlain(k: string, v: string)
    requires |k| > 1 && (k[0] != '_' || k[1] != 'm')
    ensures MetaOf([Pair(k, v)]) == []
  {
    if StartsAt(k, 0, MetaPrefix()) { assert k[0..|MetaPrefix()|][0] == k[0]; assert k[0..|MetaPrefix()|][1] == k[1]; }
  }

  lemma MetaKeysDiffer(m: Meta, k: string)
    requires |k| > 1 && (k[0] != '_' || k[1] != 'm')
    ensures forall i :: 0 <= i < |m| ==> MetaAttrs(m)[i].key != k
  {
    forall i | 0 <= i < |m| ensures MetaAttrs(m)[i].key != k {
      var q := MetaAttrs(m)[i].key;
      assert q[0] == '_' && q[1] == 'm';
    }
  }

  lemma ReadItem(x: Item, id: nat, depth: nat)
    requires CleanItem(x)
    ensures ItemOf(ItemAttrs(x), true, id, depth) == x.(id := id, depth := depth)
  {
    var a0 := [Pair("text", x.text)];
    var a1 := if x.note == "" then [] else [Pair("_note", x.note)];
    var a2 := if x.done then [Pair("_complete", "true")] else [];
    var a3 := if x.collapsed then [Pair("_collapsed", "true")] else [];
    var m := MetaAttrs(x.meta);
    var a := ItemAttrs(x);
    assert a == a0 + (a1 + (a2 + (a3 + m)));
    assert "text"[0] == 't' && "note"[0] == 'n' && "complete"[0] == 'c' && "collapsed"[0] == 'c';
    assert "_note"[1] == 'n' && "_complete"[1] == 'c' && "_collapsed"[1] == 'c';
    assert |"_complete"| == 9 && |"_collapsed"| == 10 && |"complete"| == 8 && |"collapsed"| == 9;
    forall k | k in ["_note", "note", "_complete", "complete", "_collapsed", "collapsed"]
      ensures Get(m, k) == None && Get(a, k) == Get(a1 + (a2 + (a3 + m)), k)
    {
      MetaKeysDiffer(x.meta, k);
      GetNone(m, k);
      GetSkip(a0, a1 + (a2 + (a3 + m)), k);
    }
    assert Get(a, "text") == Some(x.text);
    assert (a1 + (a2 + (a3 + m)))[|a1|..] == a2 + (a3 + m);
    GetSkip(a2, a3 + m, "_note"); GetSkip(a3, m, "_note");
    if x.note == "" { assert a1 + (a2 + (a3 + m)) == a2 + (a3 + m); }
    GetSkip(a1, a2 + (a3 + m), "note"); GetSkip(a2, a3 + m, "note"); GetSkip(a3, m, "note");
    GetSkip(a1, a2 + (a3 + m), "complete"); GetSkip(a2, a3 + m, "complete"); GetSkip(a3, m, "complete");
    GetSkip(a1, a2 + (a3 + m), "collapsed"); GetSkip(a2, a3 + m, "collapsed"); GetSkip(a3, m, "collapsed");
    GetSkip(a1, a2 + (a3 + m), "_complete"); GetSkip(a3, m, "_complete");
    if !x.done { assert a2 + (a3 + m) == a3 + m; }
    GetSkip(a1, a2 + (a3 + m), "_collapsed"); GetSkip(a2, a3 + m, "_collapsed");
    if !x.collapsed { assert a3 + m == m; }
    MetaOfPlain("text", x.text); MetaOfPlain("_note", x.note);
    MetaOfPlain("_complete", "true"); MetaOfPlain("_collapsed", "true");
    MetaOfConcat(a0, a1 + (a2 + (a3 + m)));
    MetaOfConcat(a1, a2 + (a3 + m));
    MetaOfConcat(a2, a3 + m);
    MetaOfConcat(a3, m);
    MetaOfAttrs(x.meta);
  }

  lemma AttrNames(x: Item)
    requires CleanItem(x)
    ensures forall k :: 0 <= k < |ItemAttrs(x)| ==> Name(ItemAttrs(x)[k].key)
  {
    var m := MetaAttrs(x.meta);
    assert forall k :: 0 <= k < |m| ==> Name(m[k].key) by {
      forall k | 0 <= k < |m| ensures Name(m[k].key) {
        var q := m[k].key;
        assert forall i :: |MetaPrefix()| <= i < |q| ==> q[i] == x.meta[k].key[i - |MetaPrefix()|];
      }
    }
    assert Name("text") && Name("_note") && Name("_complete") && Name("_collapsed");
  }

  // What the reader does with a single token.
  lemma StepSkip(t: string, i: nat, own: bool, seen: bool, open: nat, acc: Stack<Item>, n: nat, tok: Token, j: nat)
    requires i < |t| && n == acc.Size()
    requires WF(acc.Seq()) && Clean(acc.Seq()) && Numbered(acc.Seq())
    requires open <= if n == 0 then 0 else acc.Seq()[n - 1].depth + 1
    requires Next(t, i) == (tok, j)
    requires tok.Chars? || tok.Other? || (tok.Start? && tok.name in ["head", "body"]) || (tok.Stop? && tok.name in ["head", "body"])
    ensures ReadRows(t, i, own, seen, open, acc, n) == ReadRows(t, j, own, seen, open, acc, n)
  {
    assert "head"[0] == 'h' && "body"[0] == 'b' && "opml"[0] == 'o' && "outline"[0] == 'o';
  }

  lemma StepStart(t: string, i: nat, own: bool, seen: bool, open: nat, acc: Stack<Item>, n: nat, attrs: seq<Pair>, j: nat)
    requires i < |t| && n == acc.Size()
    requires WF(acc.Seq()) && Clean(acc.Seq()) && Numbered(acc.Seq())
    requires open <= if n == 0 then 0 else acc.Seq()[n - 1].depth + 1
    requires Next(t, i) == (Start("outline", attrs, false), j)
    ensures var acc' := Push(acc, ItemOf(attrs, own, n, open));
            acc'.Size() == n + 1 && acc'.Seq() == acc.Seq() + [ItemOf(attrs, own, n, open)]
            && WF(acc'.Seq()) && Clean(acc'.Seq()) && Numbered(acc'.Seq())
            && ReadRows(t, i, own, seen, open, acc, n) == ReadRows(t, j, own, seen, open + 1, acc', n + 1)
  {
    assert "opml"[1] == 'p' && "outline"[1] == 'u';
    hide ItemOf;
    var acc' := Push(acc, ItemOf(attrs, own, n, open));
    assert acc'.Seq() == acc.Seq() + [ItemOf(attrs, own, n, open)];
  }

  lemma StepStop(t: string, i: nat, own: bool, seen: bool, open: nat, acc: Stack<Item>, n: nat, j: nat)
    requires i < |t| && n == acc.Size()
    requires WF(acc.Seq()) && Clean(acc.Seq()) && Numbered(acc.Seq())
    requires open <= if n == 0 then 0 else acc.Seq()[n - 1].depth + 1
    requires Next(t, i) == (Stop("outline"), j) && open > 0
    ensures ReadRows(t, i, own, seen, open, acc, n) == ReadRows(t, j, own, seen, open - 1, acc, n)
  {}

  lemma ReadClosers(s: string, i: nat, c: nat, rest: string, seen: bool, open: nat, acc: Stack<Item>, n: nat)
    requires i <= |s| && s[i..] == Closers(c) + rest && c <= open
    requires n == acc.Size()
    requires WF(acc.Seq()) && Clean(acc.Seq()) && Numbered(acc.Seq())
    requires open <= if n == 0 then 0 else acc.Seq()[n - 1].depth + 1
    ensures |rest| <= |s| && s[|s| - |rest|..] == rest
    ensures ReadRows(s, i, true, seen, open, acc, n) == ReadRows(s, |s| - |rest|, true, seen, open - c, acc, n)
    decreases c
  {
    if c == 0 { assert s[i..] == rest; }
    else {
      assert s[i..] == StopText("outline") + (Closers(c - 1) + rest);
      ReadStop(s, i, "outline", Closers(c - 1) + rest);
      StepStop(s, i, true, seen, open, acc, n, i + 10);
      ReadClosers(s, i + 10, c - 1, rest, seen, open - 1, acc, n);
    }
  }

  lemma ReadEnd(t: string, i: nat, open: nat, acc: Stack<Item>, n: nat)
    requires i <= |t| && t[i..] == Closers(open) + Footer()
    requires n == acc.Size()
    requires WF(acc.Seq()) && Clean(acc.Seq()) && Numbered(acc.Seq())
    requires open <= if n == 0 then 0 else acc.Seq()[n - 1].depth + 1
    ensures ReadRows(t, i, true, true, open, acc, n) == Good(acc.Seq())
  {
    hide Next, Closers;
    ReadClosers(t, i, open, Footer(), true, open, acc, n);
    var j := |t| - |Footer()|;
    var last := StopText("opml");
    var end := StopText("body") + last;
    assert Footer() == "\n" + end;
    ReadNewline(t, j, end);
    StepSkip(t, j, true, true, 0, acc, n, Chars("\n"), j + 1);
    ReadStop(t, j + 1, "body", last);
    StepSkip(t, j + 1, true, true, 0, acc, n, Stop("body"), j + 8);
    assert t[j + 8..] == last + "";
    ReadStop(t, j + 8, "opml", "");
    assert "opml"[1] == 'p' && "outline"[1] == 'u';
  }

  lemma ReadRow(t: string, i: nat, x: Item, open: nat, acc: Stack<Item>, n: nat, more: string)
    requires CleanItem(x) && x.depth <= open
    requires i <= |t| && t[i..] == Closers(open - x.depth) + "\n" + StartText("outline", ItemAttrs(x)) + more
    requires n == acc.Size()
    requires WF(acc.Seq()) && Clean(acc.Seq()) && Numbered(acc.Seq())
    requires open <= if n == 0 then 0 else acc.Seq()[n - 1].depth + 1
    ensures |more| <= |t| && t[|t| - |more|..] == more
    ensures var acc' := Push(acc, x.(id := n));
            acc'.Size() == n + 1 && acc'.Seq() == acc.Seq() + [x.(id := n)]
            && WF(acc'.Seq()) && Clean(acc'.Seq()) && Numbered(acc'.Seq())
            && ReadRows(t, i, true, true, open, acc, n) == ReadRows(t, |t| - |more|, true, true, x.depth + 1, acc', n + 1)
  {
    hide ReadRows, Next, ItemOf, ItemAttrs, Closers, WF, Clean, AttrText;
    var tag := StartText("outline", ItemAttrs(x));
    var rest := tag + more;
    assert t[i..] == Closers(open - x.depth) + ("\n" + rest);
    ReadClosers(t, i, open - x.depth, "\n" + rest, true, open, acc, n);
    var j := |t| - |"\n" + rest|;
    assert rest[0] == '<';
    ReadNewline(t, j, rest);
    StepSkip(t, j, true, true, x.depth, acc, n, Chars("\n"), j + 1);
    AttrNames(x);
    assert "outline"[0] == 'o';
    assert Name("outline") && Letter("outline"[0]);
    ReadStart(t, j + 1, "outline", ItemAttrs(x), more);
    StepStart(t, j + 1, true, true, x.depth, acc, n, ItemAttrs(x), |t| - |more|);
    ReadItem(x, n, x.depth);
    assert x.(id := n, depth := x.depth) == x.(id := n);
  }

  lemma ReadWritten(t: string, i: nat, s: seq<Item>, k: nat, open: nat, acc: Stack<Item>)
    requires WF(s) && Clean(s) && k <= |s|
    requires open == if k == 0 then 0 else s[k - 1].depth + 1
    requires i <= |t| && t[i..] == RowsText(s, k, open)
    requires acc.Seq() == Renumber(s[..k], 0)
    ensures acc.Size() == k && WF(acc.Seq()) && Clean(acc.Seq())
    ensures ReadRows(t, i, true, true, open, acc, k) == Good(Renumber(s, 0))
    decreases |s| - k
  {
    assert acc.Size() == |acc.Seq()|;
    assert forall j :: 0 <= j < k ==> acc.Seq()[j] == s[j].(id := j);
    if k == |s| {
      assert s[..k] == s;
      ReadEnd(t, i, open, acc, k);
    } else {
      var x := s[k];
      var more := RowsText(s, k + 1, x.depth + 1);
      ReadRow(t, i, x, open, acc, k, more);
      assert s[..k + 1] == s[..k] + [x];
      ReadWritten(t, |t| - |more|, s, k + 1, x.depth + 1, Push(acc, x.(id := k)));
    }
  }

  // Reading back a written outline gives every item with its text, note, state,
  // metadata and place. Only the internal identifiers are numbered anew.
  lemma RoundTrip(s: seq<Item>)
    requires WF(s) && Clean(s)
    ensures Read(Write(s)) == Good(Renumber(s, 0))
  {
    hide ReadRows, Next, RowsText;
    var t := Write(s);
    var xml := "<?xml version='1.0' encoding='UTF-8'?>";
    var rows := RowsText(s, 0, 0);
    var t3 := StartText("body", []) + rows;
    var t2 := StopText("head") + t3;
    var t1 := StartText("head", []) + t2;
    var t0 := StartText("opml", OpmlAttrs()) + t1;
    assert t == xml + t0;
    var none: Stack<Item> := Empty;
    assert t[0..] == t;
    Suffix(t, 0, xml, t0);
    ReadXml(t, t0);
    StepSkip(t, 0, false, false, 0, none, 0, Next(t, 0).0, |xml|);
    assert "head"[0] == 'h' && "body"[0] == 'b' && "opml"[0] == 'o';
    assert Name("version") && Name("bulletproof");
    ReadStart(t, |xml|, "opml", OpmlAttrs(), t1);
    StepOpml(t, |xml|, none, |t| - |t1|);
    ReadStart(t, |t| - |t1|, "head", [], t2);
    StepSkip(t, |t| - |t1|, true, true, 0, none, 0, Start("head", [], false), |t| - |t2|);
    ReadStop(t, |t| - |t2|, "head", t3);
    StepSkip(t, |t| - |t2|, true, true, 0, none, 0, Stop("head"), |t| - |t3|);
    ReadStart(t, |t| - |t3|, "body", [], rows);
    StepSkip(t, |t| - |t3|, true, true, 0, none, 0, Start("body", [], false), |t| - |rows|);
    assert none.Seq() == Renumber(s[..0], 0);
    ReadWritten(t, |t| - |rows|, s, 0, 0, none);
  }

  lemma StepOpml(t: string, i: nat, acc: Stack<Item>, j: nat)
    requires i < |t| && acc.Empty? && Next(t, i) == (Start("opml", OpmlAttrs(), false), j)
    ensures ReadRows(t, i, false, false, 0, acc, 0) == ReadRows(t, j, true, true, 0, acc, 0)
  {
    assert "version"[0] != "bulletproof"[0];
    assert OpmlAttrs()[1..][0].key == "bulletproof";
  }

  lemma ReadXml(t: string, rest: string)
    requires t == "<?xml version='1.0' encoding='UTF-8'?>" + rest
    ensures Next(t, 0).0.Other?
    ensures Next(t, 0).1 == |"<?xml version='1.0' encoding='UTF-8'?>"|
  {
    var xml := "<?xml version='1.0' encoding='UTF-8'?>";
    assert t[0] == '<' && t[1] == '?';
    assert forall k :: 0 <= k < |xml| ==> t[k] == xml[k];
    var f := Find(t, 0, '>');
    assert xml[|xml| - 1] == '>';
    assert forall k :: 0 <= k < |xml| - 1 ==> xml[k] != '>';
  }
}
