include "Base.dfy"
include "Text.dfy"
include "Outline.dfy"
include "Format.dfy"
include "Kinds.dfy"
include "Paste.dfy"
include "Markdown.dfy"

// Items from a Markdown document, and a Markdown document from items.
module Document {
  import opened Base
  import opened Text
  import opened Outline
  import opened Format
  import Dates
  import Kinds
  import Paste
  import Markdown

  // ----- From Markdown -----

  // Whether a text is a Markdown document and not only lines: it has a heading,
  // a block of code or a table.
  predicate IsDocument(p: seq<Markdown.Part>) { exists i :: 0 <= i < |p| && p[i].kind in ["h", "code", "table"] }

  // How far to the right a part stands. A heading stands at its level, and
  // everything that is not a heading is to the right of every heading. So what
  // follows a heading is nested under it, until one of the same or a higher level.
  function Indent(p: Markdown.Part): nat
  { if p.kind == "h" then (if p.n > 0 then p.n - 1 else 0) else 6 + p.item.depth }

  function KindFor(p: Markdown.Part): (r: string)
    ensures r == "" || Kinds.IsKind(r)
  {
    match p.kind
    case "h" => if p.n <= 1 then "h1" else if p.n == 2 then "h2" else "h3"
    case "li" => if p.box then "todo" else ""
    case "ol" => "number"
    case "quote" => "quote"
    case "code" => "code"
    case "table" => "code"
    case "rule" => "divider"
    case _ => ""
  }

  function ItemFor(p: Markdown.Part): (r: Item)
    ensures CleanItem(r) && r.depth == Indent(p) && Kinds.KindOf(r) == KindFor(p)
    ensures r.text == p.item.text && r.note == p.item.note && r.done == p.item.done
  { Kinds.WithKind(p.item, KindFor(p)).(depth := Indent(p)) }

  // Whether a part is a further paragraph of the list entry before it. It becomes
  // the note of that entry. One with styles or links does not, because notes
  // have none.
  predicate Further(x: Item, p: Markdown.Part)
  {
    p.kind in ["p", "br"] && Kinds.KindOf(x) in ["", "todo", "number"] && x.depth >= 6 && Indent(p) > x.depth
    && MarksOf(p.item) == []
  }

  function ItemsFrom(p: seq<Markdown.Part>, i: nat, acc: Stack<Item>): (r: Stack<Item>)
    requires i <= |p| && Clean(acc.Seq())
    ensures Clean(r.Seq())
    decreases |p| - i
  {
    if i == |p| then acc
    else if acc.Push? && Further(acc.top, p[i]) then
      var x := acc.top;
      assert acc.Seq()[|acc.Seq()| - 1] == x;
      assert forall k :: 0 <= k < |acc.rest.Seq()| ==> acc.rest.Seq()[k] == acc.Seq()[k];
      var note := if x.note == "" then p[i].item.text else x.note + (if p[i].kind == "br" then "\n" else "\n\n") + p[i].item.text;
      ItemsFrom(p, i + 1, Push(acc.rest, x.(note := ToNote(note))))
    else ItemsFrom(p, i + 1, Push(acc, ItemFor(p[i])))
  }

  function Import(p: seq<Markdown.Part>): (r: Paste.Pasted)
    ensures Paste.GoodPaste(r)
  { Paste.AsRows(ItemsFrom(p, 0, Empty).Seq()) }

  // A heading has under it everything up to the next heading that is not below it.
  lemma HeadingsNest(raw: seq<Item>, i: nat, j: nat)
    requires i < j < |raw|
    ensures (forall k :: i < k <= j ==> raw[k].depth > raw[i].depth) <==> Within(Paste.Level(raw), i, j)
  {
    Paste.LevelNesting(raw, i, j);
  }

  // Whether some line begins as a heading, code or a table may. This is quick,
  // so that other long texts are not read twice.
  predicate Hints(s: string, i: nat)
    requires i <= |s|
    decreases |s| - i
  {
    var a := SkipBlank(s, i);
    if a < |s| && (s[a] in "#`~=|:" || StartsAt(s, a, "--") || StartsAt(s, a, "-|")) then true
    else var j := Paste.LineEnd(s, i); if j == |s| then false else Hints(s, j + 1)
  }

  // What is pasted. Only a text that no other application gives a better form is
  // read as Markdown.
  function Parse(own: string, html: string, plain: string): (r: Paste.Pasted)
    ensures Paste.GoodPaste(r)
  {
    var formed := Paste.Has(html, "<li") || Paste.Has(html, "<h1") || Paste.Has(html, "<h2") || Paste.Has(html, "<h3");
    var p := if own == "" && !formed && Paste.LineEnd(plain, SkipBlank(plain, 0)) < |plain| && Hints(plain, 0) then Markdown.Parts(plain) else [];
    if IsDocument(p) then Import(p) else Paste.Parse(own, html, plain)
  }

  // Windows ends each line with two characters.
  function Lines(s: string, i: nat, acc: Stack<char>): string
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then acc.Seq()
    else Lines(s, i + 1, if s[i] == '\r' && i + 1 < |s| && s[i + 1] == '\n' then acc else Push(acc, s[i]))
  }

  // What is pasted without being understood: a part of one line goes into the
  // text, and lines become one block of code.
  function Raw(plain: string): (r: Paste.Pasted)
    ensures Paste.GoodPaste(r)
  {
    var a := SkipBlank(plain, 0);
    var e := SkipBlankBack(plain, 0, |plain|);
    if e == 0 then Paste.Nothing
    else if Paste.LineEnd(plain, 0) >= e then Paste.Inline(ToText(plain[..e]), [])
    else
      var x := Kinds.WithKind(Item(0, 0, "", ToNote(Lines(plain[..e], 0, Empty)), false, false, []), "code");
      Paste.Rows([x])
  }

  // ----- A text in Markdown -----

  // The pieces of a text from a on, as long as each has the style, or none has it.
  function SameTo(p: seq<Piece>, b: nat, e: nat, has: bool, k: string): (r: nat)
    requires b <= e <= |p|
    ensures b <= r <= e
    decreases e - b
  { if b < e && (Style(p[b], k) != "") == has && (k != "a" || b == 0 || Style(p[b], k) == Style(p[b - 1], k) || !has) then SameTo(p, b + 1, e, has, k) else b }

  // The style of a piece that k stands for, or "". Links begin with "a:".
  function Style(p: Piece, k: string): string { StyleIn(p.kinds, k) }
  function StyleIn(s: seq<string>, k: string): string
  { if |s| == 0 then "" else if s[0] == k || (k == "a" && StartsAt(s[0], 0, "a:")) then s[0] else StyleIn(s[1..], k) }

  function Texts(p: seq<Piece>, b: nat, e: nat): string
    requires b <= e <= |p|
  { Concat(seq(e - b, i requires 0 <= i < e - b => p[b + i].text)) }

  // The longest run of the character c.
  function Longest(s: string, c: char, i: nat, n: nat, best: nat): nat
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then best
    else if s[i] == c then Longest(s, c, i + 1, n + 1, if n + 1 > best then n + 1 else best)
    else Longest(s, c, i + 1, 0, best)
  }

  function Code(t: string): string
  {
    var n := Longest(t, '`', 0, 0, 0);
    var q := Paste.Repeat(n + 1, "`");
    var pad := if |t| > 0 && (t[0] == '`' || t[|t| - 1] == '`') then " " else "";
    q + pad + t + pad + q
  }

  function Styles(): seq<string> { ["a", "b", "s", "i", "c"] }

  // The pieces from b up to e, with the styles from number k on. Underlining and
  // colours are left out, because Markdown has none.
  function Written(p: seq<Piece>, b: nat, e: nat, k: nat): string
    requires b <= e <= |p| && k <= |Styles()|
    decreases |Styles()| - k, 1
  {
    if k == |Styles()| then Markdown.Plain(Texts(p, b, e)) else Concat(Runs(p, b, e, k, Empty).Seq())
  }

  function Runs(p: seq<Piece>, b: nat, e: nat, k: nat, acc: Stack<string>): Stack<string>
    requires b <= e <= |p| && k < |Styles()|
    decreases |Styles()| - k, 0, e - b
  {
    if b == e then acc
    else
      var name := Styles()[k];
      var has := Style(p[b], name) != "";
      var n := SameTo(p, b + 1, e, has, name);
      Runs(p, n, e, k, Push(acc, if has then Wrapped(p, b, n, k) else Written(p, b, n, k + 1)))
  }

  function Wrapped(p: seq<Piece>, b: nat, e: nat, k: nat): string
    requires b < e <= |p| && k < |Styles()|
    decreases |Styles()| - k, 0, 0
  {
    var name := Styles()[k];
    if name == "c" then Code(Texts(p, b, e))
    else
      var t := Written(p, b, e, k + 1);
      // A style cannot begin or end with white space, so that goes outside.
      var x := SkipBlank(t, 0);
      if x == |t| then t
      else
        var y := SkipBlankBack(t, x, |t|);
        t[..x] + (if name == "a" then Linked(t[x..y], Style(p[b], "a"))
                  else var q := if name == "b" then "**" else if name == "s" then "~~" else if Alone(p, b, e) then "_" else "*"; q + t[x..y] + q) + t[y..]
  }

  // An address with brackets would end too early, so it is set in < and >.
  function Linked(t: string, kind: string): string
  {
    var u := if |kind| >= 2 then kind[2..] else "";
    "[" + t + "](" + (if '(' in u || ')' in u then "<" + u + ">" else u) + ")"
  }

  // Whether no word goes on before piece b or after the pieces up to e.
  predicate Alone(p: seq<Piece>, b: nat, e: nat)
    requires b < e <= |p|
  {
    (b == 0 || |p[b - 1].text| == 0 || !Markdown.Wordy(p[b - 1].text[|p[b - 1].text| - 1]))
    && (e == |p| || |p[e].text| == 0 || !Markdown.Wordy(p[e].text[0]))
  }

  function Reading(s: string): string { Markdown.Inline(s, 0, Empty, Markdown.Nothing()).text.Seq() }

  // The text of an item with its styles. Styles that begin and end in the middle
  // of words can touch in ways that Markdown cannot tell apart. Then they are
  // left out, so that what is read back is always the same text.
  function TextOf(x: Item): (r: string)
    ensures Reading(r) == x.text
  {
    var p := Pieces(x);
    var t := Written(p, 0, |p|, 0);
    if Reading(t) == x.text then t
    else
      Markdown.PlainIsPlain(Markdown.Plain(x.text), 0, x.text, Markdown.Nothing());
      Markdown.Plain(x.text)
  }

  // A line that begins with what begins a heading, a list and so on is marked so
  // that it does not.
  function Begun(s: string): string
  {
    var a := SkipBlank(s, 0);
    var d := Paste.DigitsEnd(s, a);
    if a < |s| && s[a] in "#>+-=|" then s[..a] + "\\" + s[a..]
    else if a < d < |s| && s[d] in ".)" then s[..d] + "\\" + s[d..]
    else s
  }

  // ----- To Markdown -----

  // An item that is around the next one: the level of its heading, or 7 if it is
  // none, how far to the right what is in it stands, and how many numbered
  // entries in a row it has so far.
  datatype Around = Around(level: nat, indent: nat, count: nat)

  // Lines under each other at `pad`. Blank ones stay blank.
  function Block(s: string, i: nat, pad: string, end: string, plain: bool, acc: Stack<string>): Stack<string>
    requires i <= |s|
    decreases |s| - i
  {
    var j := Paste.LineEnd(s, i);
    var t := if plain then Begun(Markdown.Plain(Trim(s[i..j]))) else s[i..j];
    var more := j < |s| && (!plain || (t != "" && !AllBlank(s[j + 1..Paste.LineEnd(s, j + 1)])));
    var acc' := Push(acc, (if t == "" then "" else pad + t) + (if more then end else "") + "\n");
    if j == |s| then acc' else Block(s, j + 1, pad, end, plain, acc')
  }

  function Outer(around: Stack<Around>, size: nat, depth: nat): (r: (Stack<Around>, nat))
    ensures around.Push? ==> r.0.Push?
    decreases around
  { if around.Push? && around.rest.Push? && size > depth + 1 then Outer(around.rest, size - 1, depth) else (around, size) }



  // One item, where it stands, and what is around its children.
  function Entry(x: Item, a: Around): (r: (string, Around, bool))
  {
    var k := Kinds.KindOf(x);
    var pad := Paste.Spaces(a.indent);
    var text := TextOf(x);
    var note := if x.note == "" then "" else Concat(Block(x.note, 0, pad, "  ", true, Empty).Seq());
    if k in ["h1", "h2", "h3"] && a.level < 6 then
      var own := if k == "h1" then 1 else if k == "h2" then 2 else 3;
      var level := if own > a.level then own else a.level + 1;
      var t := if |text| > 0 && text[|text| - 1] == '#' then text[..|text| - 1] + "\\#" else text;
      (Paste.Repeat(level, "#") + " " + t + "\n" + (if note == "" then "" else "\n" + note), Around(level, 0, 0), false)
    else if k == "divider" then (pad + "---\n", Around(7, a.indent, 0), false)
    else if k == "code" then
      var c := if '`' in x.text then "~" else "`";
      var n := Longest(x.note, c[0], 0, 0, 2);
      var fence := Paste.Repeat(n + 1, c);
      (pad + fence + x.text + "\n" + Concat(Block(x.note, 0, pad, "", false, Empty).Seq()) + pad + fence + "\n", Around(7, a.indent, 0), false)
    else if k == "quote" then
      (pad + "> " + Begun(text) + "\n" + (if note == "" then "" else "\n" + note), Around(7, a.indent, 0), false)
    else
      var mark := if k == "number" then Dates.NatText(a.count + 1) + ". " else "- ";
      var box := if x.done then "[x] " else if k == "todo" then "[ ] " else "";
      var bold := k in ["h1", "h2", "h3"] && !AllBlank(text);
      var inner := a.indent + |mark|;
      var under := if x.note == "" then "" else "\n" + Concat(Block(x.note, 0, Paste.Spaces(inner), "  ", true, Empty).Seq());
      (pad + mark + box + (if bold then "**" + text + "**" else Begun(text)) + "\n" + under, Around(7, inner, 0), true)
  }

  function Entries(s: seq<Item>, i: nat, around: Stack<Around>, size: nat, list: bool, acc: Stack<string>): Stack<string>
    requires i <= |s| && around.Push?
    decreases |s| - i
  {
    if i == |s| then acc
    else
      var (o, n) := Outer(around, size, s[i].depth);
      var (text, inner, entry) := Entry(s[i], o.top);
      var here := o.top.(count := if Kinds.KindOf(s[i]) == "number" then o.top.count + 1 else 0);
      var apart := if i == 0 || (list && entry) then "" else "\n";
      Entries(s, i + 1, Push(Push(o.rest, here), inner), n + 1, entry, Push(Push(acc, apart), text))
  }

  // Items as a Markdown document. The first one is at depth 0.
  function Export(s: seq<Item>): string
  { Concat(Entries(s, 0, Push(Empty, Around(0, 0, 0)), 1, false, Empty).Seq()) }

  // The page of an item: its text is the title of the document.
  function ExportPage(s: seq<Item>): string
    requires Clean(s)
  {
    if |s| == 0 || Kinds.KindOf(s[0]) == "code" then Export(s)
    else Export([Kinds.WithKind(s[0], "h1")] + s[1..])
  }
}
