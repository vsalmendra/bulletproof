include "Opml.dfy"

// Turning what is on the clipboard into items, and items into what goes on
// the clipboard.
module Paste {
  import opened Base
  import opened Text
  import opened Outline
  import opened Markup
  import Opml
  import Format

  // ----- From indentation to nesting -----

  // The raw rows of a paste carry the indentation of each line in `depth`.
  // Indentation can be any number of columns and need not be consistent.

  // The rows that a row with indentation d is nested under, given the ones that
  // were open just before it.
  ghost function Pop(raw: seq<Item>, st: seq<nat>, d: nat): (r: seq<nat>)
    ensures |r| <= |st| && r == st[..|r|]
    decreases |st|
  {
    if |st| == 0 || (st[|st| - 1] < |raw| && raw[st[|st| - 1]].depth < d) then st
    else Pop(raw, st[..|st| - 1], d)
  }

  // The chain of rows from the outermost ancestor of row j to row j itself.
  opaque ghost function Chain(raw: seq<Item>, j: nat): (r: seq<nat>)
    requires j < |raw|
    ensures |r| > 0
  {
    if j == 0 then [0] else Pop(raw, Chain(raw, j - 1), raw[j].depth) + [j]
  }

  ghost predicate Increasing(raw: seq<Item>, st: seq<nat>)
  {
    (forall k :: 0 <= k < |st| ==> st[k] < |raw|) &&
    (forall a, b :: 0 <= a < b < |st| ==> st[a] < st[b] && raw[st[a]].depth < raw[st[b]].depth)
  }

  lemma PopSpec(raw: seq<Item>, st: seq<nat>, d: nat)
    requires Increasing(raw, st)
    ensures var r := Pop(raw, st, d);
            forall k :: 0 <= k < |st| ==> (k < |r| <==> raw[st[k]].depth < d)
    decreases |st|
  {
    if |st| > 0 && raw[st[|st| - 1]].depth >= d {
      PopSpec(raw, st[..|st| - 1], d);
      assert forall k :: 0 <= k < |st| - 1 ==> st[..|st| - 1][k] == st[k];
    }
  }

  lemma ChainShape(raw: seq<Item>, j: nat)
    requires j < |raw|
    ensures var c := Chain(raw, j);
            Increasing(raw, c) && c[|c| - 1] == j && forall k :: 0 <= k < |c| ==> c[k] <= j
  {
    reveal Chain();
    if j > 0 {
      ChainShape(raw, j - 1);
      var c := Chain(raw, j - 1);
      PopSpec(raw, c, raw[j].depth);
      var p := Pop(raw, c, raw[j].depth);
      assert forall k :: 0 <= k < |p| ==> p[k] == c[k];
    }
  }

  // How many rows row j is nested under.
  ghost function Rank(raw: seq<Item>, j: nat): nat
    requires j < |raw|
  {
    |Chain(raw, j)| - 1
  }

  ghost function LevelTo(raw: seq<Item>, n: nat): (r: seq<Item>)
    requires n <= |raw|
    ensures |r| == n
    ensures forall j :: 0 <= j < n ==> r[j] == raw[j].(depth := Rank(raw, j))
  {
    if n == 0 then [] else LevelTo(raw, n - 1) + [raw[n - 1].(depth := Rank(raw, n - 1))]
  }

  method PopOpen(raw: seq<Item>, open: Stack<nat>, d: nat) returns (r: Stack<nat>)
    requires Increasing(raw, open.Seq())
    ensures r.Seq() == Pop(raw, open.Seq(), d)
  {
    r := open;
    while r.Push? && raw[r.top].depth >= d
      invariant forall k :: 0 <= k < |r.Seq()| ==> r.Seq()[k] < |raw|
      invariant Pop(raw, r.Seq(), d) == Pop(raw, open.Seq(), d)
      decreases r
    {
      ghost var q := r.Seq();
      assert q[|q| - 1] == r.top && q[..|q| - 1] == r.rest.Seq();
      r := r.rest;
      assert forall k :: 0 <= k < |r.Seq()| ==> r.Seq()[k] == q[k];
    }
    if r.Push? { assert r.Seq()[|r.Seq()| - 1] == r.top; }
  }

  // Gives every row the smallest depth that fits its indentation.
  function Level(raw: seq<Item>): (r: seq<Item>)
    ensures |r| == |raw|
    ensures forall j :: 0 <= j < |raw| ==> r[j] == raw[j].(depth := Rank(raw, j))
  {
    LevelTo(raw, |raw|)
  } by method {
    hide Pop, Increasing;
    if |raw| == 0 { return []; }
    assert Chain(raw, 0) == [0] by { reveal Chain(); }
    var out: Stack<Item> := Push(Empty, raw[0].(depth := 0));
    var open: Stack<nat> := Push(Empty, 0);
    assert open.Seq() == [0];
    assert LevelTo(raw, 1) == [raw[0].(depth := 0)];
    var last: nat := 0;
    var j := 1;
    while j < |raw|
      invariant 1 <= j <= |raw|
      invariant open.Seq() == Chain(raw, j - 1)
      invariant last == Rank(raw, j - 1)
      invariant out.Seq() == LevelTo(raw, j)
    {
      ChainShape(raw, j - 1);
      var under := PopOpen(raw, open, raw[j].depth);
      open := Push(under, j);
      last := Count(under);
      assert Chain(raw, j) == Pop(raw, Chain(raw, j - 1), raw[j].depth) + [j] by { reveal Chain(); }
      assert open.Seq() == under.Seq() + [j];
      assert last == Rank(raw, j);
      assert LevelTo(raw, j + 1) == LevelTo(raw, j) + [raw[j].(depth := last)];
      out := Push(out, raw[j].(depth := last));
      j := j + 1;
    }
    return out.Seq();
  }

  method Count<T>(st: Stack<T>) returns (n: nat)
    ensures n == |st.Seq()|
  {
    n := 0;
    var r := st;
    while r.Push?
      invariant n + r.Size() == st.Size()
      decreases r
    {
      r := r.rest;
      n := n + 1;
    }
    assert |st.Seq()| == st.Size();
  }

  lemma ChainIsWithin(raw: seq<Item>, i: nat, j: nat)
    requires i < |raw| && j < |raw|
    ensures i in Chain(raw, j) <==> Within(raw, i, j)
    decreases j
  {
    ChainShape(raw, j);
    var c' := Chain(raw, j);
    if i == j { assert c'[|c'| - 1] == j; }
    else if i < j {
      ChainIsWithin(raw, i, j - 1);
      ChainShape(raw, j - 1);
      var c := Chain(raw, j - 1);
      PopSpec(raw, c, raw[j].depth);
      var p := Pop(raw, c, raw[j].depth);
      assert c' == p + [j] by { reveal Chain(); }
      assert Within(raw, i, j) <==> Within(raw, i, j - 1) && raw[j].depth > raw[i].depth;
      if i in c' {
        var k :| 0 <= k < |c'| && c'[k] == i;
        assert k < |p| && p[k] == c[k];
      }
      if i in c && raw[i].depth < raw[j].depth {
        var k :| 0 <= k < |c| && c[k] == i;
        assert p[k] == c[k] == c'[k];
      }
    }
  }

  // The position of a row in the chain is its depth.
  lemma ChainPlace(raw: seq<Item>, j: nat, k: nat)
    requires j < |raw| && k < |Chain(raw, j)|
    ensures Chain(raw, j)[k] < |raw| && |Chain(raw, Chain(raw, j)[k])| == k + 1
    decreases j
  {
    ChainShape(raw, j);
    reveal Chain();
    var c := Chain(raw, j);
    if k < |c| - 1 {
      assert j > 0;
      assert c[k] == Chain(raw, j - 1)[k];
      ChainPlace(raw, j - 1, k);
    }
  }

  // The nesting that results is exactly the nesting that the indentation
  // shows: a row is under an earlier one if and only if it, and every row
  // between them, is indented further.
  lemma LevelNesting(raw: seq<Item>, i: nat, j: nat)
    requires i < |raw| && j < |raw|
    ensures Within(Level(raw), i, j) <==> Within(raw, i, j)
    decreases j
  {
    if i >= j { return; }
    LevelNesting(raw, i, j - 1);
    var r := Level(raw);
    assert Within(raw, i, j) <==> Within(raw, i, j - 1) && raw[j].depth > raw[i].depth;
    assert Within(r, i, j) <==> Within(r, i, j - 1) && r[j].depth > r[i].depth;
    if Within(raw, i, j - 1) {
      ChainIsWithin(raw, i, j - 1);
      RankGrows(raw, i, j);
    }
  }

  lemma RankGrows(raw: seq<Item>, i: nat, j: nat)
    requires i < j < |raw| && i in Chain(raw, j - 1)
    ensures Rank(raw, j) > Rank(raw, i) <==> raw[j].depth > raw[i].depth
  {
    var c := Chain(raw, j - 1);
    var k :| 0 <= k < |c| && c[k] == i;
    ChainPlace(raw, j - 1, k);
    ChainShape(raw, j - 1);
    PopSpec(raw, c, raw[j].depth);
    var p := Pop(raw, c, raw[j].depth);
    assert Rank(raw, i) == k && Rank(raw, j) == |p| by { reveal Chain(); }
  }

  lemma LevelValid(raw: seq<Item>)
    ensures |Level(raw)| == |raw|
    ensures |raw| > 0 ==> Loose(Level(raw), 0)
    ensures Clean(raw) ==> Clean(Level(raw))
  {
    var r := Level(raw);
    assert forall j :: 0 <= j < |raw| ==> r[j] == raw[j].(depth := Rank(raw, j));
    reveal Chain();
    if Clean(raw) { forall j | 0 <= j < |r| ensures CleanItem(r[j]) { assert CleanItem(raw[j]); } }
  }

  // ----- Plain text -----

  function LineEnd(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    ensures forall k :: i <= k < r ==> s[k] != '\n' && s[k] != '\r'
    ensures r < |s| ==> s[r] == '\n' || s[r] == '\r'
    decreases |s| - i
  {
    if i == |s| || s[i] == '\n' || s[i] == '\r' then i else LineEnd(s, i + 1)
  }

  // The column of position `to` when column `col` is at position i. A tab
  // goes to the next multiple of four.
  function Column(s: string, i: nat, to: nat, col: nat): nat
    requires i <= to <= |s|
    decreases |s| - i
  {
    if i == to then col
    else Column(s, i + 1, to, if s[i] == '\t' then (col / 4 + 1) * 4 else col + 1)
  }

  function DigitsEnd(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    decreases |s| - i
  {
    if i < |s| && '0' <= s[i] <= '9' then DigitsEnd(s, i + 1) else i
  }

  // The position after a bullet or a list number at i, or i if there is none.
  function AfterMarker(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
  {
    if i == |s| then i
    else
      var d := DigitsEnd(s, i);
      var e := if s[i] in "-*+•◦▪‣○●■·–" then i + 1
               else if i < d <= i + 3 && d < |s| && (s[d] == '.' || s[d] == ')') then d + 1
               else i;
      if e == i || (e < |s| && !IsBlank(s[e])) then i else SkipBlank(s, e)
  }

  // One line becomes one item. Blank lines are left out.
  function LineItem(line: string): (r: Option<Item>)
    ensures r.Some? ==> CleanItem(r.value)
    ensures r.None? <==> AllBlank(line)
  {
    var a := SkipBlank(line, 0);
    if a == |line| then None
    else
      var m := AfterMarker(line, a);
      var box := StartsAt(line, m, "[ ]") || StartsAt(line, m, "[x]") || StartsAt(line, m, "[X]");
      var word := StartsAt(line, m, "[COMPLETE]");
      var b := if box then m + 3 else if word then m + 10 else m;
      Some(Item(0, Column(line, 0, a, 0), Trim(ToText(line[b..])), "",
                word || (box && line[m + 1] != ' '), false, []))
  }

  function PlainRows(s: string, i: nat, acc: Stack<Item>): (r: Stack<Item>)
    requires i <= |s| && Clean(acc.Seq())
    ensures Clean(r.Seq())
    decreases |s| - i
  {
    var j := LineEnd(s, i);
    var acc' := match LineItem(s[i..j]) case None => acc case Some(x) => Push(acc, x);
    if j == |s| then acc' else PlainRows(s, j + 1, acc')
  }

  // ----- HTML -----

  // What has been read so far. `cur` tells whether an item is being read.
  datatype Html = Html(
    rows: Stack<Item>, cur: bool, indent: nat, text: Format.Rich, note: Stack<string>,
    done: bool, inItem: bool, inNote: bool, lists: nat, skip: string, listed: bool)

  function LowerName(s: string): string { seq(|s|, i requires 0 <= i < |s| => if 'A' <= s[i] <= 'Z' then Lower(s[i]) else s[i]) }

  // Every run of white space becomes one space.
  function Collapse(s: string): string { CollapseFrom(s, 0, false, Empty) }

  function CollapseFrom(s: string, i: nat, blank: bool, acc: Stack<char>): string
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then acc.Seq()
    else if IsBlank(s[i]) then CollapseFrom(s, i + 1, true, if blank then acc else Push(acc, ' '))
    else CollapseFrom(s, i + 1, false, Push(acc, s[i]))
  }

  function Flush(h: Html): (r: Html)
    requires Clean(h.rows.Seq())
    ensures Clean(r.rows.Seq()) && !r.cur
  {
    var (text, marks) := Format.Finish(h.text);
    var note := Trim(ToNote(Concat(h.note.Seq())));
    var rows := if h.cur && (text != "" || note != "")
                then Push(h.rows, Format.WithMarks(Item(0, h.indent, text, note, h.done, false, []), marks)) else h.rows;
    h.(rows := rows, cur := false, text := Format.Next(h.text), note := Empty, done := false, inItem := false, inNote := false)
  }

  function Begin(h: Html, indent: nat, inItem: bool): (r: Html)
    requires Clean(h.rows.Seq())
    ensures Clean(r.rows.Seq())
  {
    Flush(h).(cur := true, indent := indent, inItem := inItem)
  }

  function AddText(h: Html, t: string): (r: Html)
    requires Clean(h.rows.Seq())
    ensures Clean(r.rows.Seq())
  {
    var h' := if h.cur then h else if AllBlank(t) then h else Begin(h, if h.lists > 0 then h.lists - 1 else 0, false);
    if !h'.cur then h'
    else if h'.inNote then h'.(note := Push(h'.note, Collapse(t)))
    else h'.(text := Format.Write(h'.text, t))
  }

  // A paragraph starts or ends. Inside a list item that already has a text,
  // what follows belongs to the note.
  function Break(h: Html): (r: Html)
    requires Clean(h.rows.Seq())
    ensures Clean(r.rows.Seq())
  {
    if !h.cur then h
    else if !h.inItem then Flush(h)
    else if h.inNote then h.(note := Push(h.note, "\n"))
    else if AllBlank(Concat(h.text.parts.Seq())) then h
    else h.(inNote := true)
  }

  predicate Has(s: string, p: string) { FindStr(s, 0, p) < |s| }

  // The list level that Microsoft Word writes in a paragraph's style.
  function WordLevel(style: string): nat
  {
    var i := FindStr(style, 0, "level");
    if i + 5 < |style| && '1' <= style[i + 5] <= '9' then style[i + 5] as nat - '1' as nat else 0
  }

  predicate BlockTag(name: string)
  {
    name in ["p", "div", "h1", "h2", "h3", "h4", "h5", "h6", "tr", "blockquote", "pre", "dt", "dd", "section", "article"]
  }

  function HtmlStep(h: Html, t: Token): (r: Html)
    requires Clean(h.rows.Seq())
    ensures Clean(r.rows.Seq())
  {
    if h.skip != "" then
      if (t.Stop? && LowerName(t.name) == h.skip) || (t.Other? && h.skip == "!" && Has(t.raw, "endif"))
      then h.(skip := "") else h
    else match t
      case Chars(raw) => AddText(h, Unescape(raw))
      case Other(raw) => if Has(raw, "supportLists") then h.(skip := "!") else h
      case Start(tag, attrs, closed) =>
        var name := LowerName(tag);
        var class_ := Opml.Attr(attrs, "class");
        if name == "ul" || name == "ol" then Flush(h).(lists := h.lists + 1)
        else if name == "li" then
          Begin(h, if h.lists > 0 then h.lists - 1 else 0, true).(listed := true, done := Opml.Yes(attrs, "aria-checked"))
        else if name == "br" then
          if !h.inItem then Flush(h)
          else if h.inNote then h.(note := Push(h.note, "\n")) else AddText(h, " ")
        else if name == "td" || name == "th" then AddText(h, " ")
        else if (name == "style" || name == "script" || name == "title") && !closed then h.(skip := name)
        else if name == "input" then (if Get(attrs, "checked").Some? then h.(done := true) else h)
        else if name == "span" && h.inItem && (class_ == "note" || Has(class_, "note ")) then h.(inNote := true)
        else if name == "p" && Has(Opml.Attr(attrs, "style"), "mso-list:l") then
          Begin(h, WordLevel(Opml.Attr(attrs, "style")), true).(listed := true)
        else if BlockTag(name) then Break(h)
        else if Format.StyleTag(name) && !closed then h.(text := Format.OpenTag(h.text, name, attrs))
        else h
      case Stop(tag) =>
        var name := LowerName(tag);
        if name == "ul" || name == "ol" then Flush(h).(lists := if h.lists > 0 then h.lists - 1 else 0)
        else if name == "li" then Flush(h)
        else if BlockTag(name) then Break(h)
        else if Format.StyleTag(name) then h.(text := Format.CloseTag(h.text, name))
        else h
  }

  function HtmlFrom(s: string, i: nat, h: Html): (r: Html)
    requires i <= |s| && Clean(h.rows.Seq())
    ensures Clean(r.rows.Seq())
    decreases |s| - i
  {
    if i == |s| then Flush(h) else var (t, j) := Next(s, i); HtmlFrom(s, j, HtmlStep(h, t))
  }

  // ----- Choosing -----

  datatype Pasted = Nothing | Inline(text: string, marks: seq<Format.Mark>) | Rows(items: seq<Item>)

  ghost predicate GoodPaste(p: Pasted)
  {
    match p
    case Nothing => true
    case Inline(t, m) => CleanText(t) && Format.Good(m)
    case Rows(items) => |items| > 0 && Loose(items, 0) && Clean(items)
  }

  function AsRows(raw: seq<Item>): (r: Pasted)
    requires Clean(raw)
    ensures GoodPaste(r)
  {
    LevelValid(raw);
    if |raw| == 0 then Nothing else Rows(Level(raw))
  }

  function FromOpml(s: string): (r: Pasted)
    ensures GoodPaste(r)
  {
    match Opml.Read(s) case Good(items) => (if |items| > 0 then Rows(items) else Nothing) case Bad(_) => Nothing
  }

  // `own` is what this application puts on the clipboard for itself.
  function Parse(own: string, html: string, plain: string): (r: Pasted)
    ensures GoodPaste(r)
  {
    var first := if own == "" then Nothing else FromOpml(own);
    if first.Rows? then first
    else
      var a := SkipBlank(plain, 0);
      var second := if StartsAt(plain, a, "<?xml") || StartsAt(plain, a, "<opml") then FromOpml(plain) else Nothing;
      if second.Rows? then second
      else
        var single := LineEnd(plain, a) >= SkipBlankBack(plain, a, |plain|);
        var none: Stack<Item> := Empty;
        var h := HtmlFrom(html, 0, Html(none, false, 0, Format.NoText(), Empty, false, false, false, 0, "", false));
        if single && a < |plain| then
          var t := ToText(plain[a..SkipBlankBack(plain, a, |plain|)]);
          Inline(t, if h.rows.Push? && h.rows.top.text == t then Format.MarksOf(h.rows.top) else [])
        else
          if html != "" && h.rows.Push? && (h.listed || a == |plain|) then AsRows(h.rows.Seq())
          else AsRows(PlainRows(plain, 0, none).Seq())
  }

  // ----- Copying -----

  function Spaces(n: nat): string { seq(n, i => ' ') }

  // Notes can have several lines. Each is written under its item.
  function NoteLines(note: string, i: nat, pad: string): string
    requires i <= |note|
    decreases |note| - i
  {
    var j := LineEnd(note, i);
    pad + note[i..j] + "\n" + (if j == |note| then "" else NoteLines(note, j + 1, pad))
  }

  function PlainLine(x: Item, base: nat): string
  {
    var pad := Spaces(if x.depth > base then 2 * (x.depth - base) else 0);
    pad + "- " + (if x.done then "[x] " else "") + x.text + "\n"
    + (if x.note == "" then "" else NoteLines(x.note, 0, pad + "  "))
  }

  function ToPlain(s: seq<Item>): string
  {
    if |s| == 0 then "" else Concat(seq(|s|, i requires 0 <= i < |s| => PlainLine(s[i], s[0].depth)))
  }

  function Repeat(n: nat, t: string): string { Concat(seq(n, i => t)) }

  function NoteHtml(note: string, i: nat): string
    requires i <= |note|
    decreases |note| - i
  {
    var j := LineEnd(note, i);
    Escape(note[i..j]) + (if j == |note| then "" else "<br>" + NoteHtml(note, j + 1))
  }

  function HtmlLine(s: seq<Item>, i: nat): string
    requires i < |s|
  {
    var before := if i == 0 then 0 else s[i - 1].depth + 1;
    var here := s[i].depth;
    (if i == 0 || here >= before then "<ul>"
     else "</li>" + Repeat(before - here - 1, "</ul></li>"))
    + "<li>" + Format.ToHtml(s[i])
    + (if s[i].note == "" then "" else "<br><span class=\"note\">" + NoteHtml(s[i].note, 0) + "</span>")
  }

  function ToHtml(s: seq<Item>): string
    requires |s| > 0 && Loose(s, 0)
  {
    Concat(seq(|s|, i requires 0 <= i < |s| => HtmlLine(s, i))) + "</li>" + Repeat(s[|s| - 1].depth, "</ul></li>") + "</ul>"
  }
}
