include "Outline.dfy"

// Reading and writing the tags of XML and HTML.
module Markup {
  import opened Base
  import opened Text
  import opened Outline

  // ----- Escaping -----

  predicate Special(c: char) { c == '&' || c == '<' || c == '>' || c == '"' || c == '\n' }

  function EscapeChar(c: char): string
  {
    if c == '&' then "&amp;" else if c == '<' then "&lt;" else if c == '>' then "&gt;"
    else if c == '"' then "&quot;" else if c == '\n' then "&#10;" else [c]
  }

  function Escape(s: string): string
  {
    if |s| == 0 then "" else EscapeChar(s[0]) + Escape(s[1..])
  } by method {
    var n := Len(s);
    var parts: Stack<string> := Empty;
    var a: u32 := 0;
    var k: u32 := 0;
    assert s[0..] == s;
    while k < n
      invariant 0 <= a <= k <= n
      invariant forall j :: a as int <= j < k as int ==> !Special(s[j])
      invariant Concat(parts.Seq()) + Escape(s[a..]) == Escape(s)
      decreases n as int - k as int
    {
      if Special(s[k]) {
        EscapeSplit(s[a..k], s[k..]);
        assert s[a..] == s[a..k] + s[k..];
        EscapePlain(s[a..k]);
        ghost var before := parts.Seq();
        assert s[k..][1..] == s[k as int + 1..];
        parts := Push(Push(parts, s[a..k]), EscapeChar(s[k]));
        ConcatSnoc(before, s[a..k]);
        ConcatSnoc(before + [s[a..k]], EscapeChar(s[k]));
        a := k + 1;
      }
      k := k + 1;
    }
    if a == 0 { EscapePlain(s); return s; }
    EscapePlain(s[a..]);
    ConcatSnoc(parts.Seq(), s[a..]);
    return Concat(Push(parts, s[a..]).Seq());
  }

  lemma EscapeSplit(a: string, b: string)
    ensures Escape(a + b) == Escape(a) + Escape(b)
  {
    if |a| == 0 { assert a + b == b; }
    else { assert (a + b)[1..] == a[1..] + b; EscapeSplit(a[1..], b); }
  }

  lemma EscapePlain(a: string)
    requires forall j :: 0 <= j < |a| ==> !Special(a[j])
    ensures Escape(a) == a
  {
    if |a| > 0 { EscapePlain(a[1..]); assert a == [a[0]] + a[1..]; }
  }

  lemma EscapeSafe(a: string)
    ensures forall j :: 0 <= j < |Escape(a)| ==> Escape(a)[j] !in "<>\"\n"
  {
    if |a| > 0 { EscapeSafe(a[1..]); }
  }

  function Digit(c: char, base: nat): (r: Option<nat>)
    ensures r.Some? ==> r.value < base
  {
    var v := if '0' <= c <= '9' then c as nat - '0' as nat
             else if 'a' <= c <= 'f' then c as nat - 'a' as nat + 10
             else if 'A' <= c <= 'F' then c as nat - 'A' as nat + 10
             else 99;
    if v < base then Some(v) else None
  }

  // Reads digits up to a semicolon. Gives the number and the position after it.
  function Number(s: string, i: nat, base: nat, acc: nat): (r: Option<(nat, nat)>)
    requires i <= |s|
    ensures r.Some? ==> i < r.value.1 <= |s|
    decreases |s| - i
  {
    if i == |s| || acc > 0x10FFFF then None
    else if s[i] == ';' then Some((acc, i + 1))
    else match Digit(s[i], base)
      case None => None
      case Some(v) => Number(s, i + 1, base, acc * base + v)
  }

  // The character written at i, and the position after it.
  function CharAt(s: string, i: nat): (r: (char, nat))
    requires i < |s|
    ensures i < r.1 <= |s|
  {
    if s[i] != '&' then (s[i], i + 1)
    else if StartsAt(s, i, "&amp;") then ('&', i + 5)
    else if StartsAt(s, i, "&lt;") then ('<', i + 4)
    else if StartsAt(s, i, "&gt;") then ('>', i + 4)
    else if StartsAt(s, i, "&quot;") then ('"', i + 6)
    else if StartsAt(s, i, "&#10;") then ('\n', i + 5)
    else if StartsAt(s, i, "&apos;") then ('\'', i + 6)
    else if StartsAt(s, i, "&nbsp;") then (' ', i + 6)
    else
      var n := if StartsAt(s, i, "&#x") || StartsAt(s, i, "&#X") then Number(s, i + 3, 16, 0)
               else if StartsAt(s, i, "&#") then Number(s, i + 2, 10, 0)
               else None;
      if n.Some? && (n.value.0 < 0xD800 || 0xE000 <= n.value.0 < 0x110000) then (n.value.0 as char, n.value.1)
      else ('&', i + 1)
  }

  function Unescape(s: string): string { UnescapeFrom(s, 0) }

  function UnescapeFrom(s: string, i: nat): string
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then "" else var (c, j) := CharAt(s, i); [c] + UnescapeFrom(s, j)
  } by method {
    var parts: Stack<string> := Empty;
    var a := i;
    while a < |s|
      invariant i <= a <= |s|
      invariant Concat(parts.Seq()) + UnescapeFrom(s, a) == UnescapeFrom(s, i)
      decreases |s| - a
    {
      var b := Find(s, a, '&');
      UnescapePlain(s, a, b);
      ConcatSnoc(parts.Seq(), s[a..b]);
      parts := Push(parts, s[a..b]);
      a := b;
      if b < |s| {
        var (c, j) := CharAt(s, b);
        ConcatSnoc(parts.Seq(), [c]);
        parts := Push(parts, [c]);
        a := j;
      }
    }
    return Concat(parts.Seq());
  }

  lemma UnescapePlain(s: string, a: nat, b: nat)
    requires a <= b <= |s| && forall k :: a <= k < b ==> s[k] != '&'
    ensures UnescapeFrom(s, a) == s[a..b] + UnescapeFrom(s, b)
    decreases b - a
  {
    if a < b { UnescapePlain(s, a + 1, b); assert s[a..b] == [s[a]] + s[a + 1..b]; }
  }

  // Splitting what follows position i.
  lemma Suffix(s: string, i: nat, a: string, b: string)
    requires i <= |s| && s[i..] == a + b
    ensures i + |a| <= |s| && s[i..i + |a|] == a && s[i + |a|..] == b
    ensures forall k :: 0 <= k < |a| ==> s[i + k] == a[k]
    ensures StartsAt(s, i, a)
  {
    assert forall k :: 0 <= k < |a| ==> s[i..][k] == s[i + k];
    assert s[i + |a|..] == s[i..][|a|..];
  }

  lemma UnescapeEscape(x: string)
    ensures Unescape(Escape(x)) == x
  {
    UnescapeEscapeFrom(Escape(x), 0, x);
  }

  lemma UnescapeEscapeFrom(s: string, i: nat, x: string)
    requires i <= |s| && s[i..] == Escape(x)
    ensures UnescapeFrom(s, i) == x
    decreases |x|
  {
    if |x| > 0 {
      var e := EscapeChar(x[0]);
      Suffix(s, i, e, Escape(x[1..]));
      assert s[i] == e[0];
      if Special(x[0]) {
        assert s[i + 1] == e[1];
        if x[0] == '&' { assert StartsAt(s, i, "&amp;"); }
        else if x[0] == '<' { assert s[i..i + 4] == "&lt;"; }
        else if x[0] == '>' { assert s[i..i + 4] == "&gt;"; }
        else if x[0] == '"' { assert s[i..i + 6] == "&quot;"; }
        else { assert s[i..i + 5] == "&#10;"; }
        NotStart(s, i, "&amp;"); NotStart(s, i, "&lt;"); NotStart(s, i, "&gt;"); NotStart(s, i, "&quot;");
      }
      assert CharAt(s, i) == (x[0], i + |e|);
      UnescapeEscapeFrom(s, i + |e|, x[1..]);
      assert x == [x[0]] + x[1..];
    }
  }

  lemma NotStart(s: string, i: nat, p: string)
    requires i < |s| && |p| > 1
    ensures i + 1 < |s| && s[i + 1] != p[1] ==> !StartsAt(s, i, p)
  {
    if StartsAt(s, i, p) { assert s[i..i + |p|][1] == s[i + 1]; }
  }

  // ----- Tags -----

  datatype Token =
    | Start(name: string, attrs: seq<Pair>, closed: bool)
    | Stop(name: string)
    | Chars(raw: string)
    | Other(raw: string)

  predicate NameChar(c: char) { !IsBlank(c) && c !in "/>=<\"'" }
  predicate Name(k: string) { |k| > 0 && forall i :: 0 <= i < |k| ==> NameChar(k[i]) }

  function NameEnd(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    ensures forall k :: i <= k < r ==> NameChar(s[k])
    ensures r < |s| ==> !NameChar(s[r])
    decreases |s| - i
  {
    if i < |s| && NameChar(s[i]) then NameEnd(s, i + 1) else i
  }

  function BareEnd(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    decreases |s| - i
  {
    if i < |s| && !IsBlank(s[i]) && s[i] != '>' then BareEnd(s, i + 1) else i
  }

  function Cap(s: string, i: nat): (r: nat)
    ensures r <= |s| && (i <= |s| ==> r == i)
  {
    if i <= |s| then i else |s|
  }

  // The value of an attribute, still escaped, and the position after it.
  function Value(s: string, i: nat): (r: (string, nat))
    requires i <= |s|
    ensures i <= r.1 <= |s|
  {
    if i < |s| && (s[i] == '"' || s[i] == '\'') then
      var j := Find(s, i + 1, s[i]);
      (s[i + 1..j], Cap(s, j + 1))
    else
      var j := BareEnd(s, i);
      (s[i..j], j)
  }

  // Attributes, whether the tag closes itself, and the position after the tag.
  function Attrs(s: string, i: nat): (r: (seq<Pair>, bool, nat))
    requires i <= |s|
    ensures i <= r.2 <= |s|
    decreases |s| - i
  {
    var k := SkipBlank(s, i);
    if k == |s| then ([], false, k)
    else if s[k] == '>' then ([], false, k + 1)
    else if s[k] == '/' && k + 1 < |s| && s[k + 1] == '>' then ([], true, k + 2)
    else
      var n := NameEnd(s, k);
      if n == k then Attrs(s, k + 1)
      else if n < |s| && s[n] == '=' then
        var (v, e) := Value(s, n + 1);
        var (more, closed, j) := Attrs(s, e);
        ([Pair(s[k..n], Unescape(v))] + more, closed, j)
      else
        var (more, closed, j) := Attrs(s, n);
        ([Pair(s[k..n], "")] + more, closed, j)
  }

  predicate Letter(c: char) { 'a' <= c <= 'z' || 'A' <= c <= 'Z' }

  // The token at position i and the position after it. Every input can be read:
  // something that is not a tag counts as text.
  function Next(s: string, i: nat): (r: (Token, nat))
    requires i < |s|
    ensures i < r.1 <= |s|
  {
    if s[i] != '<' then
      var j := Find(s, i, '<');
      (Chars(s[i..j]), j)
    else if i + 1 == |s| then (Chars("<"), i + 1)
    else if s[i + 1] == '!' && StartsAt(s, i, "<!--") then
      var j := Cap(s, FindStr(s, i + 4, "-->") + 3);
      (Other(s[i..j]), j)
    else if s[i + 1] == '!' || s[i + 1] == '?' then
      var j := Cap(s, Find(s, i, '>') + 1);
      (Other(s[i..j]), j)
    else if s[i + 1] == '/' then
      var n := NameEnd(s, i + 2);
      (Stop(s[i + 2..n]), Cap(s, Find(s, n, '>') + 1))
    else if Letter(s[i + 1]) then
      var n := NameEnd(s, i + 1);
      var (attrs, closed, j) := Attrs(s, n);
      (Start(s[i + 1..n], attrs, closed), j)
    else (Chars("<"), i + 1)
  }

  // ----- Writing tags, and reading them back -----

  function AttrText(a: seq<Pair>): string
  {
    if |a| == 0 then "" else " " + a[0].key + "=\"" + Escape(a[0].value) + "\"" + AttrText(a[1..])
  }

  function StartText(name: string, a: seq<Pair>): string { "<" + name + AttrText(a) + ">" }
  function StopText(name: string): string { "</" + name + ">" }

  lemma ReadName(s: string, i: nat, name: string, rest: string)
    requires i <= |s| && s[i..] == name + rest
    requires forall k :: 0 <= k < |name| ==> NameChar(name[k])
    requires |rest| > 0 && !NameChar(rest[0])
    ensures NameEnd(s, i) == i + |name|
  {
    Suffix(s, i, name, rest);
    var e := NameEnd(s, i);
    if e < i + |name| { assert s[e] == name[e - i]; }
    assert s[i + |name|] == rest[0];
  }

  // One attribute, written and read back.
  lemma ReadAttr(s: string, i: nat, key: string, value: string, more: string)
    requires i <= |s| && s[i..] == " " + key + "=\"" + Escape(value) + "\"" + more
    requires Name(key)
    ensures i + 1 + |key| + 3 + |Escape(value)| <= |s|
    ensures var n := i + 1 + |key|;
            SkipBlank(s, i) == i + 1 && s[i + 1] == key[0] && NameEnd(s, i + 1) == n && s[i + 1..n] == key
            && s[n] == '=' && Value(s, n + 1) == (Escape(value), n + 3 + |Escape(value)|)
            && s[n + 3 + |Escape(value)|..] == more
  {
    var val := Escape(value);
    var t3 := "\"" + more;
    var t2 := val + t3;
    var t1 := "=\"" + t2;
    assert s[i..] == " " + (key + t1);
    Suffix(s, i, " ", key + t1);
    assert s[i] == ' ';
    var k := i + 1;
    Suffix(s, k, key, t1);
    assert s[k] == key[0];
    assert SkipBlank(s, i) == k by { assert SkipBlank(s, i) == SkipBlank(s, k); }
    ReadName(s, k, key, t1);
    var n := k + |key|;
    Suffix(s, n, "=\"", t2);
    assert s[n] == '=' && s[n + 1] == '"';
    var v := n + 2;
    Suffix(s, v, val, t3);
    Suffix(s, v + |val|, "\"", more);
    EscapeSafe(value);
    assert Find(s, v, '"') == v + |val| by {
      var f := Find(s, v, '"');
      assert s[v + |val|] == '"';
      if f < v + |val| { assert s[f] == val[f - v]; }
    }
  }

  lemma ReadAttrs(s: string, i: nat, a: seq<Pair>, rest: string)
    requires i <= |s| && s[i..] == AttrText(a) + ">" + rest
    requires forall k :: 0 <= k < |a| ==> Name(a[k].key)
    ensures Attrs(s, i) == (a, false, |s| - |rest|)
    decreases |a|
  {
    if |a| == 0 {
      Suffix(s, i, ">", rest);
      assert s[i] == '>';
      assert SkipBlank(s, i) == i;
    } else {
      var key, value := a[0].key, a[0].value;
      var more := AttrText(a[1..]) + ">" + rest;
      assert s[i..] == " " + key + "=\"" + Escape(value) + "\"" + more;
      ReadAttr(s, i, key, value, more);
      UnescapeEscape(value);
      var e := i + 1 + |key| + 3 + |Escape(value)|;
      ReadAttrs(s, e, a[1..], rest);
      AttrsStep(s, i, key, value, e);
      assert a == [Pair(key, value)] + a[1..];
    }
  }

  lemma AttrsStep(s: string, i: nat, key: string, value: string, e: nat)
    requires i < |s| && SkipBlank(s, i) == i + 1 && i + 1 < |s| && NameChar(s[i + 1])
    requires NameEnd(s, i + 1) == i + 1 + |key| && |key| > 0 && s[i + 1..i + 1 + |key|] == key
    requires i + 1 + |key| < |s| && s[i + 1 + |key|] == '='
    requires i + 2 + |key| <= |s| && Value(s, i + 2 + |key|).1 == e && Unescape(Value(s, i + 2 + |key|).0) == value
    ensures Attrs(s, i) == ([Pair(key, value)] + Attrs(s, e).0, Attrs(s, e).1, Attrs(s, e).2)
  {}

  lemma ReadStart(s: string, i: nat, name: string, a: seq<Pair>, rest: string)
    requires i <= |s| && s[i..] == StartText(name, a) + rest
    requires Name(name) && Letter(name[0])
    requires forall k :: 0 <= k < |a| ==> Name(a[k].key)
    ensures i < |s| && Next(s, i) == (Start(name, a, false), |s| - |rest|)
    ensures s[|s| - |rest|..] == rest
  {
    var tail := AttrText(a) + ">" + rest;
    assert s[i..] == "<" + (name + tail);
    Suffix(s, i, "<", name + tail);
    Suffix(s, i + 1, name, tail);
    assert s[i] == '<' && s[i + 1] == name[0];
    assert tail[0] == ' ' || tail[0] == '>';
    ReadName(s, i + 1, name, tail);
    ReadAttrs(s, i + 1 + |name|, a, rest);
    assert s[i..] == StartText(name, a) + rest;
    Suffix(s, i, StartText(name, a), rest);
  }

  lemma ReadStop(s: string, i: nat, name: string, rest: string)
    requires i <= |s| && s[i..] == StopText(name) + rest
    requires Name(name)
    ensures i < |s| && Next(s, i) == (Stop(name), i + |name| + 3)
    ensures s[i + |name| + 3..] == rest
  {
    assert s[i..] == "</" + (name + (">" + rest));
    Suffix(s, i, "</", name + (">" + rest));
    assert s[i] == '<' && s[i + 1] == '/';
    Suffix(s, i + 2, name, ">" + rest);
    ReadName(s, i + 2, name, ">" + rest);
    Suffix(s, i + 2 + |name|, ">", rest);
    assert s[i + 2 + |name|] == '>';
  }

  lemma ReadNewline(s: string, i: nat, rest: string)
    requires i <= |s| && s[i..] == "\n" + rest && |rest| > 0 && rest[0] == '<'
    ensures i < |s| && Next(s, i) == (Chars("\n"), i + 1)
    ensures s[i + 1..] == rest
  {
    Suffix(s, i, "\n", rest);
    assert s[i] == '\n' && s[i + 1] == rest[0];
    assert Find(s, i, '<') == i + 1;
  }
}
