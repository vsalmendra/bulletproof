include "Base.dfy"

// Characters and strings: what an item may contain, searching, and
// recognising links and tags.
module Text {
  import opened Base

  // Item text is a single line without control characters. Notes may also
  // contain line breaks. The two excluded code points at the end are not
  // allowed in XML, so every item can be written to a backup.
  predicate TextChar(c: char) { ' ' <= c && c != '\U{FFFE}' && c != '\U{FFFF}' }
  predicate NoteChar(c: char) { TextChar(c) || c == '\n' }

  ghost predicate CleanText(s: string) { forall i :: 0 <= i < |s| ==> TextChar(s[i]) }
  ghost predicate CleanNote(s: string) { forall i :: 0 <= i < |s| ==> NoteChar(s[i]) }

  function ToText(s: string): (r: string)
    ensures CleanText(r)
    ensures |r| == |s|
    ensures CleanText(s) ==> r == s
  {
    seq(|s|, i requires 0 <= i < |s| => if TextChar(s[i]) then s[i] else ' ')
  }

  function ToNote(s: string): (r: string)
    ensures CleanNote(r)
    ensures |r| == |s|
    ensures CleanNote(s) ==> r == s
  {
    seq(|s|, i requires 0 <= i < |s| => if NoteChar(s[i]) then s[i] else ' ')
  }

  predicate IsBlank(c: char) { c <= ' ' || c == '\U{A0}' || c == '\U{200B}' || c == '\U{FEFF}' }

  predicate AllBlank(s: string) { forall i :: 0 <= i < |s| ==> IsBlank(s[i]) }

  function SkipBlank(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    ensures forall k :: i <= k < r ==> IsBlank(s[k])
    ensures r < |s| ==> !IsBlank(s[r])
    decreases |s| - i
  {
    if i == |s| || !IsBlank(s[i]) then i else SkipBlank(s, i + 1)
  }

  function SkipBlankBack(s: string, lo: nat, hi: nat): (r: nat)
    requires lo <= hi <= |s|
    ensures lo <= r <= hi
    ensures forall k :: r <= k < hi ==> IsBlank(s[k])
    ensures lo < r ==> !IsBlank(s[r - 1])
    decreases hi
  {
    if hi == lo || !IsBlank(s[hi - 1]) then hi else SkipBlankBack(s, lo, hi - 1)
  }

  function Trim(s: string): (r: string)
    ensures CleanText(s) ==> CleanText(r)
    ensures CleanNote(s) ==> CleanNote(r)
  {
    var a := SkipBlank(s, 0);
    var b := SkipBlankBack(s, a, |s|);
    s[a..b]
  }

  // ----- Search -----

  // Upper case to lower case for Latin (including Romanian, Hungarian and
  // Vietnamese letters), Greek and Cyrillic. Other scripts have no case.
  function Lower(c: char): char
  {
    var n := c as int;
    if n < 0x80 then (if 'A' <= c <= 'Z' then (n + 32) as char else c)
    else if n < 0x100 then (if 0xC0 <= n <= 0xDE && n != 0xD7 then (n + 32) as char else c)
    else if n < 0x250 then
      if 0x139 <= n <= 0x148 || 0x179 <= n <= 0x17E || 0x1CD <= n <= 0x1DC then
        (if n % 2 == 1 then (n + 1) as char else c)
      else if n == 0x130 then 'i'
      else if n == 0x178 then '\U{FF}'
      else if n <= 0x177 || 0x1DE <= n <= 0x1EE || 0x1F8 <= n <= 0x21E || 0x222 <= n <= 0x232 then
        (if n % 2 == 0 && n != 0x138 then (n + 1) as char else c)
      else c
    else if 0x391 <= n <= 0x3A9 && n != 0x3A2 then (n + 32) as char
    else if n == 0x386 then '\U{3AC}'
    else if 0x388 <= n <= 0x38A then (n + 37) as char
    else if n == 0x38C then '\U{3CC}'
    else if 0x38E <= n <= 0x38F then (n + 63) as char
    else if 0x410 <= n <= 0x42F then (n + 32) as char
    else if 0x400 <= n <= 0x40F then (n + 80) as char
    else if (0x460 <= n <= 0x480 || 0x48A <= n <= 0x4BE || 0x4D0 <= n <= 0x52E) then
      (if n % 2 == 0 then (n + 1) as char else c)
    else if 0x1E00 <= n <= 0x1E94 || 0x1EA0 <= n <= 0x1EFE then
      (if n % 2 == 0 then (n + 1) as char else c)
    else c
  }

  // `term` occurs in `s` at position i, ignoring case. `term` is already in
  // lower case.
  predicate MatchAt(s: string, i: nat, term: string)
    requires i + |term| <= |s|
  {
    forall k :: 0 <= k < |term| ==> Lower(s[i + k]) == term[k]
  }

  predicate Contains(s: string, term: string)
  {
    exists i :: 0 <= i <= |s| - |term| && MatchAt(s, i, term)
  } by method {
    if |term| > |s| { return false; }
    var n := Len(s);
    var m := Len(term);
    var i: u32 := 0;
    while i <= n - m
      invariant 0 <= i as int <= |s| - |term| + 1
      invariant forall j :: 0 <= j < i as int ==> !MatchAt(s, j, term)
      decreases n as int - i as int
    {
      var k: u32 := 0;
      while k < m && Lower(s[i + k]) == term[k]
        invariant 0 <= k <= m
        invariant forall j :: 0 <= j < k as int ==> Lower(s[i as int + j]) == term[j]
        decreases m - k
      {
        k := k + 1;
      }
      if k == m {
        assert MatchAt(s, i as int, term);
        return true;
      }
      assert !MatchAt(s, i as int, term) by {
        assert Lower(s[i as int + k as int]) != term[k as int];
      }
      if i == n - m { break; }
      i := i + 1;
    }
    return false;
  }

  // Splits a search into lower case words.
  function Words(q: string): (r: seq<string>)
    ensures forall w :: w in r ==> |w| > 0
  {
    WordsFrom(q, 0)
  }

  function WordsFrom(q: string, i: nat): (r: seq<string>)
    requires i <= |q|
    ensures forall w :: w in r ==> |w| > 0
    decreases |q| - i
  {
    var a := SkipBlank(q, i);
    if a == |q| then []
    else
      var b := WordEnd(q, a);
      [seq(b - a, k requires 0 <= k < b - a => Lower(q[a + k]))] + WordsFrom(q, b)
  }

  function WordEnd(q: string, i: nat): (r: nat)
    requires i < |q| && !IsBlank(q[i])
    ensures i < r <= |q|
    ensures forall k :: i <= k < r ==> !IsBlank(q[k])
    decreases |q| - i
  {
    if i + 1 == |q| || IsBlank(q[i + 1]) then i + 1 else WordEnd(q, i + 1)
  }

  // A tag is found as a whole, so that #art does not find #article. Other
  // words can be a part of a word.
  predicate Finds(s: string, w: string)
  {
    if |w| > 1 && (w[0] == '#' || w[0] == '@') && TagEnd(w, 1) == |w| then HasTag(s, w, 0) else Contains(s, w)
  }

  predicate HasTag(s: string, w: string, i: nat)
    requires i <= |s|
    decreases |s| - i
  {
    i < |s| && ((TagAt(s, i) && TagEnd(s, i + 1) == i + |w| && MatchAt(s, i, w)) || HasTag(s, w, i + 1))
  }

  // Whether a tag starts at position i.
  predicate TagAt(s: string, i: nat)
    requires i < |s|
  {
    (s[i] == '#' || s[i] == '@') && (i == 0 || !TagChar(s[i - 1])) && TagEnd(s, i + 1) > i + 1
  }

  // The tags in a text, in order.
  function TagsIn(s: string, i: nat): seq<string>
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then [] else (if TagAt(s, i) then [s[i..TagEnd(s, i + 1)]] else []) + TagsIn(s, i + 1)
  }

  // Where the tag that is being typed at the cursor begins.
  function TagStart(s: string, at: nat): Option<nat>
    requires at <= |s|
    decreases at
  {
    if at == 0 then None
    else if s[at - 1] == '#' || s[at - 1] == '@' then (if at == 1 || !TagChar(s[at - 2]) then Some(at - 1) else None)
    else if TagChar(s[at - 1]) then TagStart(s, at - 1) else None
  }

  // ----- Links and tags -----

  datatype Kind = Plain | Tag | Link
  datatype Segment = Segment(kind: Kind, text: string)

  predicate TagChar(c: char)
  {
    ('a' <= c <= 'z') || ('A' <= c <= 'Z') || ('0' <= c <= '9') || c == '_' || c == '-'
    || (c >= '\U{C0}' && c != '\U{D7}' && c != '\U{F7}' && !('\U{2000}' <= c <= '\U{2BFF}') && !('\U{3000}' <= c <= '\U{3020}') && c != '\U{FEFF}')
  }

  function TagEnd(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    decreases |s| - i
  {
    if i < |s| && TagChar(s[i]) then TagEnd(s, i + 1) else i
  }

  function LinkEnd(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    decreases |s| - i
  {
    if i < |s| && !IsBlank(s[i]) && s[i] !in "<>\"" then LinkEnd(s, i + 1) else i
  }

  // Punctuation that ends a sentence is not part of the address before it.
  function LinkTrim(s: string, lo: nat, hi: nat): (r: nat)
    requires lo <= hi <= |s|
    ensures lo <= r <= hi
    decreases hi
  {
    if hi > lo && s[hi - 1] in ".,;:!?)]}'" then LinkTrim(s, lo, hi - 1) else hi
  }

  // The end of the link or tag that starts at i, or i if there is none.
  function SpecialAt(s: string, i: nat): (r: (Kind, nat))
    requires i < |s|
    ensures i <= r.1 <= |s|
    ensures r.1 > i ==> r.0 != Plain
  {
    var atEdge := i == 0 || !TagChar(s[i - 1]);
    if atEdge && (s[i] == '#' || s[i] == '@') && TagEnd(s, i + 1) > i + 1 then (Tag, TagEnd(s, i + 1))
    else if atEdge && s[i] == 'h' && (StartsAt(s, i, "https://") || StartsAt(s, i, "http://")) then
      var p := if StartsAt(s, i, "https://") then i + 8 else i + 7;
      var e := LinkTrim(s, p, LinkEnd(s, p));
      if e > p then (Link, e) else (Plain, i)
    else (Plain, i)
  }

  function JoinSegments(r: seq<Segment>): string
  {
    if |r| == 0 then "" else r[0].text + JoinSegments(r[1..])
  }

  lemma JoinSegmentsSnoc(r: seq<Segment>, x: Segment)
    ensures JoinSegments(r + [x]) == JoinSegments(r) + x.text
  {
    if |r| == 0 { assert r + [x] == [x]; assert [x][1..] == []; }
    else { assert (r + [x])[1..] == r[1..] + [x]; JoinSegmentsSnoc(r[1..], x); }
  }

  // Where the next link or tag begins, or the end.
  function NextSpecial(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    ensures r < |s| ==> SpecialAt(s, r).1 > r
    decreases |s| - i
  { if i == |s| || SpecialAt(s, i).1 > i then i else NextSpecial(s, i + 1) }

  // Splitting a text for display never changes, drops or reorders any of it.
  function Segments(s: string): (r: seq<Segment>)
    ensures JoinSegments(r) == s
  {
    SegmentsFrom(s, 0, Empty)
  }

  function SegmentsFrom(s: string, a: nat, acc: Stack<Segment>): (r: seq<Segment>)
    requires a <= |s|
    ensures JoinSegments(r) == JoinSegments(acc.Seq()) + s[a..]
    decreases |s| - a
  {
    if a == |s| then acc.Seq()
    else
      var i := NextSpecial(s, a);
      var plain := Segment(Plain, s[a..i]);
      JoinSegmentsSnoc(acc.Seq(), plain);
      var acc' := if a == i then acc else Push(acc, plain);
      assert s[a..] == s[a..i] + s[i..];
      if i == |s| then acc'.Seq()
      else
        var (k, e) := SpecialAt(s, i);
        JoinSegmentsSnoc(acc'.Seq(), Segment(k, s[i..e]));
        assert s[i..] == s[i..e] + s[e..];
        SegmentsFrom(s, e, Push(acc', Segment(k, s[i..e])))
  }
}
