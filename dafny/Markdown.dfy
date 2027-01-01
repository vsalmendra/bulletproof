include "Base.dfy"
include "Text.dfy"
include "Outline.dfy"
include "Format.dfy"
include "Paste.dfy"

// Reading Markdown: headings, paragraphs, lists, quotes, code, tables and lines,
// and the styles inside a text. Every text can be read. What is not understood
// stays as it was written, and HTML is only text.
module Markdown {
  import opened Base
  import opened Text
  import opened Outline
  import opened Format
  import Paste

  // ----- Inside a text -----

  // What has been read: the text, its length, and its styles.
  datatype Out = Out(text: Stack<char>, size: nat, marks: seq<Mark>)

  function Nothing(): Out { Out(Empty, 0, []) }
  function Add1(r: Out, c: char): Out { r.(text := Push(r.text, c), size := r.size + 1) }
  function AddFrom(r: Out, s: string, i: nat, e: nat): Out
    requires i <= e <= |s|
    decreases e - i
  { if i == e then r else AddFrom(Add1(r, s[i]), s, i + 1, e) }

  // Everything that was added between `a` and `b` gets a style.
  function Styling(a: Out, b: Out, kind: string): Out { b.(marks := b.marks + [Mark(a.size, b.size, kind)]) }

  predicate Punct(c: char) { '!' <= c <= '/' || ':' <= c <= '@' || '[' <= c <= '`' || '{' <= c <= '~' }
  predicate Wordy(c: char) { !IsBlank(c) && !Punct(c) }

  // Styles and links are only looked for this far, which keeps reading fast.
  function Near(i: nat, e: nat): (r: nat)
    requires i <= e
    ensures i <= r <= e
  { if e - i > 1000 then i + 1000 else e }

  function RunEnd(s: string, i: nat, e: nat, c: char): (r: nat)
    requires i <= e <= |s|
    ensures i <= r <= e
    decreases e - i
  { if i < e && s[i] == c then RunEnd(s, i + 1, e, c) else i }

  // Where a run of exactly n backquotes begins, or e.
  function CodeEnd(s: string, i: nat, e: nat, n: nat): (r: nat)
    requires i <= e <= |s| && n > 0
    ensures i <= r <= e && (r < e ==> r + n <= e)
    decreases e - i
  {
    if i == e then e
    else if s[i] != '`' then CodeEnd(s, i + 1, e, n)
    else
      var k := RunEnd(s, i, e, '`');
      if k == i then e else if k - i == n then i else CodeEnd(s, k, e, n)
  }

  // Where a style that began with n characters c ends, or e.
  function Close(s: string, i: nat, e: nat, c: char, n: nat): (r: nat)
    requires 0 < i <= e <= |s| && 1 <= n <= 2
    ensures i <= r <= e && (r < e ==> r + n <= e)
    decreases e - i
  {
    if i == e then e
    else if s[i] == '\\' && i + 1 < e then Close(s, i + 2, e, c, n)
    else if s[i] != c then Close(s, i + 1, e, c, n)
    else
      var two := i + 1 < e && s[i + 1] == c;
      var ends := !IsBlank(s[i - 1]) && (c != '_' || i + n >= |s| || !Wordy(s[i + n]));
      if n == 1 then
        if two then Close(s, i + 2, e, c, n) else if ends then i else Close(s, i + 1, e, c, n)
      else if !two then Close(s, i + 1, e, c, n)
      else if i + 2 < e && s[i + 2] == c then Close(s, i + 1, e, c, n)
      else if ends then i else Close(s, i + 2, e, c, n)
  }

  // The bracket that closes, or e. `depth` counts those that are open inside.
  function Bracket(s: string, i: nat, e: nat, a: char, b: char, depth: nat): (r: nat)
    requires i <= e <= |s|
    ensures i <= r <= e
    ensures r < e ==> s[r] == b
    decreases e - i
  {
    if i == e then e
    else if s[i] == '\\' && i + 1 < e then Bracket(s, i + 2, e, a, b, depth)
    else if s[i] == b then (if depth == 0 then i else Bracket(s, i + 1, e, a, b, depth - 1))
    else Bracket(s, i + 1, e, a, b, if s[i] == a then depth + 1 else depth)
  }

  function FirstBlank(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    decreases |s| - i
  { if i == |s| || IsBlank(s[i]) then i else FirstBlank(s, i + 1) }

  // The address in the brackets of a link. A title after it is left out.
  function Address(s: string): string
  {
    var t := Trim(s);
    var u := t[..FirstBlank(t, 0)];
    if |u| >= 2 && u[0] == '<' && u[|u| - 1] == '>' then u[1..|u| - 1] else u
  }

  // A link at i: where its text ends, where it ends, and its style.
  function LinkOf(s: string, i: nat, e: nat): (r: Option<(nat, nat, string)>)
    requires i < e <= |s|
    ensures r.Some? ==> i < r.value.0 < r.value.1 <= e && GoodKind(r.value.2)
  {
    var near := Near(i + 1, e);
    var j := Bracket(s, i + 1, near, '[', ']', 0);
    if j + 1 < near && s[j + 1] == '(' then
      var k := Bracket(s, j + 2, near, '(', ')', 0);
      var kind := "a:" + Address(s[j + 2..k]);
      if k < near && GoodKind(kind) then Some((j, k + 1, kind)) else None
    else None
  }

  // The characters that can mean something in a text.
  predicate Special(c: char) { c in "\\`*_~[<!" }

  // Whether a style can begin with the n characters before i.
  predicate Opens(s: string, i: nat, n: nat, e: nat)
    requires n <= i <= e <= |s|
  { i < e && !IsBlank(s[i]) && (s[i - n] != '_' || i == n || !Wordy(s[i - n - 1])) }

  // A style or link that is being read: where its text ends, where reading goes on
  // after it, what it is, and where it began in what was read.
  datatype Wrap = Wrap(end: nat, next: nat, kind: string, from: nat)

  // Where the innermost of them ends, or the whole text.
  function End(open: Stack<Wrap>, n: nat): nat { if open.Empty? then n else open.top.end }

  ghost predicate Inside(open: Stack<Wrap>, n: nat)
  { open.Empty? || (open.top.end < open.top.next <= End(open.rest, n) && Inside(open.rest, n)) }

  lemma EndWithin(open: Stack<Wrap>, n: nat)
    requires Inside(open, n)
    ensures End(open, n) <= n
  { if open.Push? { EndWithin(open.rest, n); } }

  function Inline(s: string, i: nat, open: Stack<Wrap>, r: Out): Out
    requires Inside(open, |s|) && i <= End(open, |s|)
    decreases |s| - i, open
  {
    EndWithin(open, |s|);
    var e := End(open, |s|);
    if i == e then
      if open.Empty? then r
      else
        EndWithin(open.rest, |s|);
        Inline(s, open.top.next, open.rest, r.(marks := r.marks + [Mark(open.top.from, r.size, open.top.kind)]))
    else
      var c := s[i];
      if !Special(c) then Inline(s, i + 1, open, Add1(r, c))
      else if c == '\\' && i + 1 < e && Punct(s[i + 1]) then Inline(s, i + 2, open, Add1(r, s[i + 1]))
      else if c == '`' then
        var k := RunEnd(s, i, e, '`');
        if k == i then r
        else
          var j := CodeEnd(s, k, Near(k, e), k - i);
          if j == Near(k, e) then Inline(s, k, open, AddFrom(r, s, i, k))
          else
            // One space on each side is there to set off a backquote.
            var pad := if j - k > 2 && s[k] == ' ' && s[j - 1] == ' ' then 1 else 0;
            Inline(s, j + (k - i), open, Styling(r, AddFrom(r, s, k + pad, j - pad), "c"))
      else if c in "*_~" && i + 2 <= e && s[i + 1] == c && Opens(s, i + 2, 2, e) && i + 2 < Close(s, i + 2, Near(i + 2, e), c, 2) < Near(i + 2, e) then
        var j := Close(s, i + 2, Near(i + 2, e), c, 2);
        Inline(s, i + 2, Push(open, Wrap(j, j + 2, if c == '~' then "s" else "b", r.size)), r)
      else if c in "*_" && Opens(s, i + 1, 1, e) && s[i + 1] != c && Close(s, i + 1, Near(i + 1, e), c, 1) < Near(i + 1, e) then
        var j := Close(s, i + 1, Near(i + 1, e), c, 1);
        Inline(s, i + 1, Push(open, Wrap(j, j + 1, "i", r.size)), r)
      else if c == '[' || (c == '!' && i + 1 < e && s[i + 1] == '[') then
        // Images are shown as links, because nothing is loaded from other sites.
        var a := if c == '[' then i else i + 1;
        var l := LinkOf(s, a, e);
        if l.Some? then Inline(s, a + 1, Push(open, Wrap(l.value.0, l.value.1, l.value.2, r.size)), r)
        else Inline(s, i + 1, open, Add1(r, c))
      else if c == '<' then
        var near := Near(i, e);
        var j := Bracket(s, i + 1, near, '<', '>', 0);
        if j < near && GoodKind("a:" + s[i + 1..j]) then Inline(s, j + 1, open, Styling(r, AddFrom(r, s, i + 1, j), "a:" + s[i + 1..j]))
        else Inline(s, i + 1, open, Add1(r, c))
      else Inline(s, i + 1, open, Add1(r, c))
  }

  // A text with its styles, as an item. A text with very many styles, which is
  // most likely no Markdown, keeps the first thousand.
  function Styled_(s: string, x: Item): (r: Item)
    requires CleanItem(x)
    ensures CleanItem(r) && r == x.(text := r.text, meta := r.meta)
  {
    var o := Inline(s, 0, Empty, Nothing());
    WithMarks(x.(text := ToText(o.text.Seq())), if |o.marks| > 1000 then o.marks[..1000] else o.marks)
  }

  // ----- Texts as they are -----

  // A text is written so that nothing in it means anything, with a backslash
  // before what would. An exclamation mark only means something before a bracket,
  // and `&` only in other applications.
  function Escaped(c: char): string { if c in "\\`*_~[]<&" then ['\\', c] else [c] }

  function Plain(t: string): string
  { if |t| == 0 then "" else Escaped(t[0]) + Plain(t[1..]) }
  by method {
    var r := seq(|t|, i requires 0 <= i < |t| => Escaped(t[i]));
    PlainConcat(t);
    return Concat(r);
  }

  lemma PlainConcat(t: string)
    ensures Concat(seq(|t|, i requires 0 <= i < |t| => Escaped(t[i]))) == Plain(t)
  {
    if |t| > 0 {
      PlainConcat(t[1..]);
      assert seq(|t|, i requires 0 <= i < |t| => Escaped(t[i]))[1..] == seq(|t[1..]|, i requires 0 <= i < |t[1..]| => Escaped(t[1..][i]));
    }
  }

  lemma PlainIsPlain(s: string, i: nat, t: string, r: Out)
    requires i <= |s| && s[i..] == Plain(t)
    ensures Inline(s, i, Empty, r).text.Seq() == r.text.Seq() + t && Inline(s, i, Empty, r).marks == r.marks
    decreases |t|
  {
    if |t| == 0 { assert i == |s|; return; }
    var w := Escaped(t[0]);
    assert s[i] == s[i..][0] == w[0];
    assert t == [t[0]] + t[1..];
    if |w| == 2 {
      assert s[i + 1] == s[i..][1] == t[0];
      assert s[i + 2..] == s[i..][2..] == Plain(t[1..]);
      PlainIsPlain(s, i + 2, t[1..], Add1(r, t[0]));
    } else {
      assert s[i + 1..] == s[i..][1..] == Plain(t[1..]);
      if i + 1 < |s| { assert s[i + 1] == s[i + 1..][0] == Escaped(t[1..][0])[0] != '['; }
      PlainIsPlain(s, i + 1, t[1..], Add1(r, t[0]));
    }
  }

  // ----- Lines -----

  // A part of the document. `kind` is h, p, br (a paragraph right under the last
  // one), li, ol, quote, code, table or rule. `n` is the level of a heading or a
  // quote, or the number of an entry, and `at` is where it begins. The code of a
  // code block and the lines of a table are the note of the item. Its depth is
  // the column where it stands.
  datatype AnyPart = Part(kind: string, n: nat, box: bool, at: nat, item: Item)
  type Part = p: AnyPart | CleanItem(p.item) witness *

  datatype Open =
    | Closed
    | Writing(kind: string, n: nat, box: bool, done: bool, at: nat, col: nat, text: Stack<string>, broken: bool)
    | Fence(c: char, len: nat, lang: string, at: nat, col: nat, lines: Stack<string>)
    | Grid(at: nat, col: nat, lines: Stack<string>)

  datatype State = State(out: Stack<Part>, open: Open)

  function ItemOf(col: nat, text: string, note: string, done: bool): (r: Item)
    ensures CleanItem(r)
  { Item(0, col, ToText(text), ToNote(note), done, false, []) }

  function Lines(l: Stack<string>): string
  {
    var s := Concat(l.Seq());
    if |s| > 0 then s[..|s| - 1] else s
  }

  function Flush(st: State): State
  {
    match st.open
    case Closed => st
    case Writing(kind, n, box, done, at, col, text, _) =>
      State(Push(st.out, Part(kind, n, box, at, Styled_(Trim(Concat(text.Seq())), ItemOf(col, "", "", done)))), Closed)
    case Fence(_, _, lang, at, col, lines) => State(Push(st.out, Part("code", 0, false, at, ItemOf(col, lang, Lines(lines), false))), Closed)
    case Grid(at, col, lines) => State(Push(st.out, Part("table", 0, false, at, ItemOf(col, "markdown", Lines(lines), false))), Closed)
  }

  // Whether a line has at least three of the character c and nothing else.
  predicate Ruled(s: string, i: nat, c: char, n: nat)
    requires i <= |s|
    decreases |s| - i
  { if i == |s| then n >= 3 else if s[i] != c && !IsBlank(s[i]) then false else Ruled(s, i + 1, c, if s[i] == c then n + 1 else n) }

  // Whether a line only has characters of a table's second line.
  predicate Dashes(s: string) { '-' in s && '|' in s && forall i :: 0 <= i < |s| ==> s[i] in "|-: \t" }

  function TextEnd(s: string, c: char): (r: nat)
    ensures r <= |s|
  {
    // `## Title ##` is the same as `## Title`.
    var b := SkipBlankBack(s, 0, |s|);
    var k := RunBack(s, b, c);
    if k < b && (k == 0 || IsBlank(s[k - 1])) then k else b
  }
  function RunBack(s: string, i: nat, c: char): (r: nat)
    requires i <= |s|
    ensures r <= i
  { if i > 0 && s[i - 1] == c then RunBack(s, i - 1, c) else i }

  // The level of a quote, and where its text begins.
  function Quoted(s: string, i: nat, n: nat): (r: (nat, nat))
    requires i <= |s|
    ensures i <= r.1 <= |s|
    decreases |s| - i
  {
    var a := SkipBlank(s, i);
    if a < |s| && s[a] == '>' then Quoted(s, a + 1, n + 1) else (n, a)
  }

  // The text after up to `col` columns of white space.
  function Outdented(s: string, i: nat, col: nat): string
    requires i <= |s|
    decreases |s| - i
  { if i < |s| && col > 0 && IsBlank(s[i]) then Outdented(s, i + 1, if s[i] == '\t' && col > 4 then col - 4 else col - 1) else s[i..] }

  // More text for what is being read, or a new paragraph.
  function More(st: State, kind: string, n: nat, t: string, at: nat, col: nat): State
  {
    var b := SkipBlankBack(t, 0, |t|);
    var slash := b == |t| && b > 1 && t[b - 1] == '\\';
    var broken := slash || b + 2 <= |t|;
    var words := if slash then t[..b - 1] else t[..b];
    if st.open.Writing? && !st.open.broken && (kind == "p" || (kind == st.open.kind && n == st.open.n)) then
      st.(open := st.open.(text := Push(Push(st.open.text, " "), words), broken := broken))
    else
      var again := st.open.Writing? && st.open.kind in ["p", "br"];
      State(Flush(st).out, Writing(if kind == "p" && again then "br" else kind, n, false, false, at, if kind == "p" && st.open.Writing? then st.open.col else col, Push(Empty, words), broken))
  }

  function Line(st: State, s: string, at: nat): State
  {
    var a := SkipBlank(s, 0);
    var col := Paste.Column(s, 0, a, 0);
    if st.open.Fence? then
      var k := RunEnd(s, a, |s|, st.open.c);
      if k - a >= st.open.len && SkipBlank(s, k) == |s| then Flush(st)
      else st.(open := st.open.(lines := Push(Push(st.open.lines, Outdented(s, 0, st.open.col)), "\n")))
    else if a == |s| then Flush(st)
    else
      var c := s[a];
      var run := RunEnd(s, a, |s|, c);
      var heading := c == '#' && run - a <= 6 && (run == |s| || IsBlank(s[run]));
      var body := if run <= |s| then s[run..] else "";
      var m := Paste.AfterMarker(s, a);
      if st.open.Grid? && '|' in s then st.(open := st.open.(lines := Push(Push(st.open.lines, s[a..]), "\n")))
      else if c in "`~" && run - a >= 3 && (c == '~' || '`' !in body) then
        State(Flush(st).out, Fence(c, run - a, Trim(ToText(body)), at, col, Empty))
      else if heading then
        State(Push(Flush(st).out, Part("h", run - a, false, at, Styled_(Trim(body[..TextEnd(body, '#')]), ItemOf(0, "", "", false)))), Closed)
      else if st.open.Writing? && st.open.kind == "p" && c in "=-" && run - a > 1 && SkipBlank(s, run) == |s| then
        Flush(st.(open := st.open.(kind := "h", n := if c == '=' then 1 else 2, col := 0)))
      else if st.open.Writing? && st.open.kind == "p" && Dashes(s) && st.open.text.Push? && st.open.text.rest.Empty? && '|' in st.open.text.top then
        st.(open := Grid(st.open.at, st.open.col, Push(Push(Push(Push(Empty, st.open.text.top), "\n"), s[a..]), "\n")))
      else if c in "-*_" && Ruled(s, a, c, 0) then
        State(Push(Flush(st).out, Part("rule", 0, false, at, ItemOf(0, "", "", false))), Closed)
      else if c == '>' then
        var (n, k) := Quoted(s, a, 0);
        if k == |s| then Flush(st) else More(st, "quote", n, s[k..], at, col)
      else if m > a && (c in "-+*" || '0' <= c <= '9') then
        var box := m + 3 <= |s| && s[m] == '[' && s[m + 1] in " xX" && s[m + 2] == ']' && (m + 3 == |s| || IsBlank(s[m + 3]));
        var fresh_ := More(State(Flush(st).out, Closed), if c in "-+*" then "li" else "ol", Number(s, a, 0), if box then s[m + 3..] else s[m..], at, col);
        if fresh_.open.Writing? then fresh_.(open := fresh_.open.(box := box, done := box && s[m + 1] != ' ')) else fresh_
      else More(st, "p", 0, s[a..], at, col)
  }

  function Number(s: string, i: nat, n: nat): nat
    requires i <= |s|
    decreases |s| - i
  { if i < |s| && '0' <= s[i] <= '9' then Number(s, i + 1, 10 * n + (s[i] as nat - '0' as nat)) else n }

  function LinesFrom(s: string, i: nat, st: State): State
    requires i <= |s|
    decreases |s| - i
  {
    var j := Paste.LineEnd(s, i);
    var next := Line(st, s[i..j], i);
    if j == |s| then Flush(next)
    else LinesFrom(s, if s[j] == '\r' && j + 1 < |s| && s[j + 1] == '\n' then j + 2 else j + 1, next)
  }

  function Parts(s: string): seq<Part> { LinesFrom(s, 0, State(Empty, Closed)).out.Seq() }

  // The parts with their depth in place of their column: an entry is nested in
  // the one above it that stands further to the left.
  function Read(s: string): (r: seq<Part>)
  {
    var p := Parts(s);
    var raw := seq(|p|, i requires 0 <= i < |p| => p[i].item);
    Paste.LevelValid(raw);
    var l := Paste.Level(raw);
    seq(|p|, i requires 0 <= i < |p| => assert CleanItem(l[i]); p[i].(item := l[i]))
  }

  // ----- Tables -----

  // The cells of a line of a table.
  function Cells(s: string): (r: seq<Item>)
    ensures Clean(r)
  {
    var a := SkipBlank(s, 0);
    var b := SkipBlankBack(s, a, |s|);
    var from := if a < b && s[a] == '|' then a + 1 else a;
    var to := if from < b && s[b - 1] == '|' && !(b - 1 > from && s[b - 2] == '\\') then b - 1 else b;
    CellsFrom(s[from..to], 0, 0, [])
  }

  function CellsFrom(s: string, from: nat, i: nat, acc: seq<Item>): (r: seq<Item>)
    requires from <= i <= |s| && Clean(acc)
    ensures Clean(r)
    decreases |s| - i
  {
    if i == |s| then acc + [Styled_(Trim(s[from..]), ItemOf(0, "", "", false))]
    else if s[i] == '\\' && i + 1 < |s| then CellsFrom(s, from, i + 2, acc)
    else if s[i] == '|' then CellsFrom(s, i + 1, i + 1, acc + [Styled_(Trim(s[from..i]), ItemOf(0, "", "", false))])
    else CellsFrom(s, from, i + 1, acc)
  }
}
