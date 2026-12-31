include "Tasks.dfy"

// Time entries, and the reports made from them.
//
// An entry is an ordinary item such as "2026-12-20 11:10 – 11:55 Garden". The
// text is what counts, so an entry can be corrected or added by typing.
module Entries {
  import opened Base
  import opened Text
  import opened Outline
  import opened Dates
  import opened Tasks

  // ----- One entry as text -----

  function StartKey(): string { "own-start" }     // the exact second, which the text rounds down to a minute
  function EndKey(): string { "own-end" }
  function RunningKey(): string { "own-running" } // "yes" while time is being tracked
  function ProjectKey(): string { "own-project" } // the reference of the project
  function NameKey(): string { "own-name" }       // the project's name when the entry was written

  function WorkedKey(): string { "own-worked" }   // the milliseconds in which a task had time too

  function Dash(): string { " – " }

  // The text of an entry. The date of the end is left out on the same day.
  function EntryText(start: nat, end: Option<nat>, name: string): string
  {
    DayText(start) + " " + ClockText(start) + Dash()
    + (match end
       case None => "now"
       case Some(e) => EndText(start, e))
    + " " + name
  }

  function EndText(start: nat, end: nat): string
  {
    (if end / 86400 == start / 86400 then "" else DayText(end) + " ") + ClockText(end)
  }

  // A date and a time, as minutes since 1970, and the position after them.
  function ReadMoment(s: string, i: nat): (r: Option<(nat, nat)>)
    ensures r.Some? ==> i < r.value.1 <= |s|
  {
    if i + 16 > |s| || s[i + 10] != ' ' then None
    else match (ReadDate(s, i), ReadTime(s, i + 11))
      case (Some(d), Some(t)) => Some((DayNumber(d) * 1440 + t, i + 16))
      case _ => None
  }

  // What an entry's text says: the minutes of the start and the end (or None
  // for "now"), and the name of the project.
  datatype Line = Line(start: nat, end: Option<nat>, name: string)

  function ReadLine(s: string): Option<Line>
  {
    match ReadMoment(s, 0)
    case None => None
    case Some((start, i)) =>
      var j := SkipBlank(s, i);
      if j == |s| || s[j] !in "–—-" then None else ReadEnd(s, start, SkipBlank(s, j + 1))
  }

  // The part after the dash, which is at position k.
  function ReadEnd(s: string, start: nat, k: nat): Option<Line>
    requires k <= |s|
  {
    if StartsAt(s, k, "now") then Some(Line(start, None, Trim(s[k + 3..])))
    else match ReadMoment(s, k)
      case Some((end, e)) => if end < start then None else Some(Line(start, Some(end), Trim(s[e..])))
      case None =>
        match ReadTime(s, k)
        case None => None
        case Some(t) =>
          // An end that is earlier than the start is on the next day.
          var end := start / 1440 * 1440 + t;
          Some(Line(start, Some(if end < start then end + 1440 else end), Trim(s[k + 5..])))
  }

  // Prefers the exact second in the metadata while it agrees with the text.
  function Exact(x: Item, key: string, minute: nat): (r: nat)
    ensures r / 60 == minute
  {
    var n := Amount(x, key);
    if n / 60 == minute then n else minute * 60
  }

  datatype Span = Span(start: nat, end: nat, name: string)

  // The interval of an entry. One that is running lasts until now.
  function SpanOf(s: seq<Item>, x: Item, now: nat): Option<Span>
  {
    match ReadLine(x.text)
    case None => None
    case Some(l) =>
      var start := Exact(x, StartKey(), l.start);
      match l.end
      case Some(m) =>
        var end := Exact(x, EndKey(), m);
        Some(Span(start, if end < start then start else end, ProjectName(s, x, l.name)))
      case None =>
        if Flag(x, RunningKey()) then Some(Span(start, if now < start then start else now, ProjectName(s, x, l.name)))
        else None
  }

  function RowWith(s: seq<Item>, key: string, value: string, i: nat): (r: Option<nat>)
    requires i <= |s|
    ensures r.Some? ==> i <= r.value < |s| && Value(s[r.value], key) == value
    ensures r.None? ==> forall k :: i <= k < |s| ==> Value(s[k], key) != value
    decreases |s| - i
  {
    if i == |s| then None else if Value(s[i], key) == value then Some(i) else RowWith(s, key, value, i + 1)
  }

  // The name of an entry's project as it is now. If the name in the entry was
  // changed by hand, the changed name counts.
  function ProjectName(s: seq<Item>, x: Item, name: string): string
  {
    var ref := Value(x, ProjectKey());
    if ref == "" || name != Value(x, NameKey()) then name
    else match RowWith(s, RefKey(), ref, 0)
      case Some(i) => LineName(s[i].text)
      case None => name
  }

  // The name of a project as entries show it.
  function LineName(text: string): (r: string)
    ensures CleanText(text) ==> CleanText(r)
  {
    if AllBlank(text) then "Untitled" else Trim(text)
  }

  // A name that has been trimmed can be written after a space and read back.
  lemma NameRoundTrip(s: string)
    ensures Trim(" " + Trim(s)) == Trim(s)
  {
    var a := SkipBlank(s, 0);
    var b := SkipBlankBack(s, a, |s|);
    var t := s[a..b];
    var u := " " + t;
    if a < b {
      assert u[1] == s[a] && u[|u| - 1] == s[b - 1];
      assert SkipBlank(u, 0) == SkipBlank(u, 1) == 1;
      assert SkipBlankBack(u, 1, |u|) == |u|;
      assert u[1..] == t;
    } else {
      assert u == " ";
      assert SkipBlank(u, 0) == SkipBlank(u, 1) == 1;
    }
  }

  // Skipping the dash between the two moments.
  lemma ReadDash(t: string, tail: string)
    requires |t| >= 19 && t[16..] == Dash() + tail && |tail| > 0 && IsDigit(tail[0])
    ensures t[19..] == tail
    ensures var j := SkipBlank(t, 16);
            j == 17 && t[j] == '–' && SkipBlank(t, j + 1) == 19 && !StartsAt(t, 19, "now")
  {
    var u := t[16..];
    assert t[16] == u[0] == ' ' && t[17] == u[1] == '–' && t[18] == u[2] == ' ' && t[19] == u[3] == tail[0];
    assert u[3..] == tail;
    assert SkipBlank(t, 16) == SkipBlank(t, 17) == 17;
    assert SkipBlank(t, 18) == SkipBlank(t, 19) == 19;
    if StartsAt(t, 19, "now") { assert t[19..22][0] == 'n'; }
  }

  lemma EndRoundTrip(t: string, start: nat, end: nat, name: string)
    requires start <= end < EndOfTime() && |t| >= 19 && !StartsAt(t, 19, "now")
    requires Trim(" " + name) == name
    requires t[19..] == EndText(start, end) + " " + name
    ensures ReadEnd(t, start / 60, 19) == Some(Line(start / 60, Some(end / 60), name))
  {
    hide ReadMoment, DayText, ClockText, Trim, ReadTime;
    if end / 86400 == start / 86400 {
      assert |ClockText(end)| == 5 by { reveal ClockText; }
      SameDay(t, start, end, name);
      assert t[24..] == t[19..][5..] == " " + name;
    } else {
      assert t[19..] == DayText(end) + " " + ClockText(end) + (" " + name);
      MomentRoundTrip(t, 19, end, " " + name);
    }
  }

  lemma {:isolate_assertions} LineRoundTrip(start: nat, end: nat, name: string)
    requires start <= end < EndOfTime()
    requires Trim(" " + name) == name
    ensures ReadLine(EntryText(start, Some(end), name)) == Some(Line(start / 60, Some(end / 60), name))
  {
    hide ReadMoment, DayText, ClockText, Trim, SkipBlank, ReadTime, EndText, ReadEnd;
    var t := EntryText(start, Some(end), name);
    var tail := EndText(start, end) + " " + name;
    assert t == DayText(start) + " " + ClockText(start) + (Dash() + tail);
    assert t[0..] == t;
    MomentRoundTrip(t, 0, start, Dash() + tail);
    assert t[16..] == Dash() + tail;
    assert |Dash()| == 3;
    assert |tail| > 0 && IsDigit(tail[0]) by { reveal EndText, DayText, ClockText; }
    ReadDash(t, tail);
    EndRoundTrip(t, start, end, name);
  }

  // What is written for a finished entry is read back as the same interval,
  // so reports count exactly the time that was tracked.
  lemma EntryRoundTrip(s: seq<Item>, x: Item, start: nat, end: nat, name: string, now: nat)
    requires start <= end < EndOfTime()
    requires x.text == EntryText(start, Some(end), name) && Trim(" " + name) == name
    requires Value(x, StartKey()) == NatText(start) && Value(x, EndKey()) == NatText(end)
    ensures SpanOf(s, x, now).Some?
    ensures SpanOf(s, x, now).value.start == start && SpanOf(s, x, now).value.end == end
  {
    hide ReadLine, EntryText;
    LineRoundTrip(start, end, name);
    NatRoundTrip(start);
    NatRoundTrip(end);
  }

  // The same for an entry that is running: its start is read back.
  lemma {:isolate_assertions} RunningRoundTrip(s: seq<Item>, x: Item, start: nat, name: string, now: nat)
    requires start <= now && start < EndOfTime()
    requires x.text == EntryText(start, None, name) && Value(x, StartKey()) == NatText(start) && Flag(x, RunningKey())
    ensures SpanOf(s, x, now).Some? && SpanOf(s, x, now).value.start == start && SpanOf(s, x, now).value.end == now
  {
    hide ReadMoment, DayText, ClockText, Trim, SkipBlank, ReadTime, ProjectName, LineName;
    var t := x.text;
    var tail := "now" + " " + name;
    assert t == DayText(start) + " " + ClockText(start) + (Dash() + tail);
    assert t[0..] == t;
    MomentRoundTrip(t, 0, start, Dash() + tail);
    var u := t[16..];
    assert u == Dash() + tail;
    assert t[16] == u[0] == ' ' && t[17] == u[1] == '–' && t[18] == u[2] == ' ';
    assert t[19] == u[3] == 'n' && t[20] == u[4] == 'o' && t[21] == u[5] == 'w';
    assert SkipBlank(t, 16) == 17 && SkipBlank(t, 18) == 19 by { reveal SkipBlank; }
    assert t[19..22] == "now";
    assert StartsAt(t, 19, "now");
    assert ReadLine(t).Some? && ReadLine(t).value.start == start / 60 && ReadLine(t).value.end.None?;
    NatRoundTrip(start);
  }

  lemma SameDay(t: string, start: nat, end: nat, name: string)
    requires |t| >= 24 && t[19..] == ClockText(end) + " " + name
    requires start <= end && end / 86400 == start / 86400
    ensures ReadMoment(t, 19).None?
    ensures ReadTime(t, 19) == Some(end % 86400 / 60)
    ensures start / 60 / 1440 * 1440 + end % 86400 / 60 == end / 60
  {
    var c := ClockText(end);
    assert forall k :: 0 <= k < 5 ==> t[19 + k] == c[k];
    if ReadMoment(t, 19).Some? {
      // A date has a digit where the time has its colon.
      assert ReadDate(t, 19).Some?;
      assert ReadTwo(t, 21).Some?;
      assert t[21] == ':';
    }
  }

  lemma MomentRoundTrip(t: string, i: nat, x: nat, rest: string)
    requires x < EndOfTime() && i <= |t|
    requires t[i..] == DayText(x) + " " + ClockText(x) + rest
    ensures ReadMoment(t, i) == Some((x / 60, i + 16))
    ensures t[i + 16..] == rest
  {
    var d := DateOf(x / 86400);
    var u := t[i..];
    var day, clock := DateText(d), TimeText(x % 86400 / 60);
    assert forall k :: 0 <= k < 10 ==> t[i + k] == u[k] == day[k];
    assert t[i + 10] == u[10] == ' ';
    assert forall k :: 0 <= k < 5 ==> t[i + 11 + k] == u[11 + k] == clock[k];
    assert ReadDate(t, i) == Some(d);
    assert ReadTime(t, i + 11) == Some(x % 86400 / 60);
    assert x / 86400 * 1440 + x % 86400 / 60 == x / 60;
    assert u[16..] == rest;
  }

  // ----- Reports -----

  function MarkKey(): string { "own-time" }  // which of the special items this is
  function HomeMark(): string { "tracking" }
  function EntriesMark(): string { "entries" }
  function SessionsMark(): string { "sessions" }

  // A mirror shows an entry that is somewhere else, so it does not count.
  function SpansFrom(s: seq<Item>, i: nat, e: nat, now: nat): seq<Span>
    requires i <= e <= |s|
    decreases e - i
  {
    if i == e then []
    else (match if Value(s[i], MirrorKey()) != "" then None else SpanOf(s, s[i], now) case Some(x) => [x] case None => []) + SpansFrom(s, i + 1, e, now)
  }

  // All entries, in the order of the outline.
  function Spans(s: seq<Item>, now: nat): seq<Span>
  {
    match RowWith(s, MarkKey(), EntriesMark(), 0)
    case None => []
    case Some(i) => SpansFrom(s, i + 1, End(s, i), now)
  }

  // The seconds of an interval that fall between a and b.
  function Overlap(x: Span, a: nat, b: nat): nat
  {
    var lo := if x.start < a then a else x.start;
    var hi := if x.end < b then x.end else b;
    if lo < hi then hi - lo else 0
  }

  // An interval that crosses midnight counts for each day with the part that
  // falls on it, and the parts add up.
  lemma OverlapSplit(x: Span, a: nat, m: nat, b: nat)
    requires a <= m <= b
    ensures Overlap(x, a, b) == Overlap(x, a, m) + Overlap(x, m, b)
  {}

  datatype Share = Share(name: string, seconds: nat)

  function AddShare(r: seq<Share>, name: string, n: nat): seq<Share>
  {
    if |r| == 0 then [Share(name, n)]
    else if r[0].name == name then [Share(name, r[0].seconds + n)] + r[1..]
    else [r[0]] + AddShare(r[1..], name, n)
  }

  // The time per project between a and b.
  function Report(x: seq<Span>, a: nat, b: nat): seq<Share>
  {
    if |x| == 0 then []
    else
      var last := x[|x| - 1];
      var r := Report(x[..|x| - 1], a, b);
      if Overlap(last, a, b) == 0 then r else AddShare(r, last.name, Overlap(last, a, b))
  }

  function Seconds(r: seq<Share>): nat { if |r| == 0 then 0 else r[0].seconds + Seconds(r[1..]) }
  ghost function Tracked(x: seq<Span>, a: nat, b: nat): nat
  {
    if |x| == 0 then 0 else Tracked(x[..|x| - 1], a, b) + Overlap(x[|x| - 1], a, b)
  }

  lemma AddShareSum(r: seq<Share>, name: string, n: nat)
    ensures Seconds(AddShare(r, name, n)) == Seconds(r) + n
  {
    if |r| > 0 && r[0].name != name {
      AddShareSum(r[1..], name, n);
      assert AddShare(r, name, n)[1..] == AddShare(r[1..], name, n);
    }
  }

  // The shares of a report add up to all the time tracked in its period.
  lemma ReportSum(x: seq<Span>, a: nat, b: nat)
    ensures Seconds(Report(x, a, b)) == Tracked(x, a, b)
  {
    if |x| > 0 {
      ReportSum(x[..|x| - 1], a, b);
      AddShareSum(Report(x[..|x| - 1], a, b), x[|x| - 1].name, Overlap(x[|x| - 1], a, b));
    }
  }

  // And reports for two periods in a row add up to the report for both.
  lemma TrackedSplit(x: seq<Span>, a: nat, m: nat, b: nat)
    requires a <= m <= b
    ensures Tracked(x, a, b) == Tracked(x, a, m) + Tracked(x, m, b)
  {
    if |x| > 0 { TrackedSplit(x[..|x| - 1], a, m, b); OverlapSplit(x[|x| - 1], a, m, b); }
  }

  // ----- How much of the time went to tasks -----

  // An entry and the seconds of it in which a task had time.
  datatype Worked = Worked(span: Span, seconds: nat)

  // Entries from before this was counted are left out. `extra` are the
  // milliseconds that are not on the running entry yet.
  function WorkedFrom(s: seq<Item>, i: nat, e: nat, now: nat, extra: nat): seq<Worked>
    requires i <= e <= |s|
    decreases e - i
  {
    if i == e then []
    else
      (if Value(s[i], WorkedKey()) == "" || Value(s[i], MirrorKey()) != "" then []
       else match SpanOf(s, s[i], now)
         case None => []
         case Some(x) => [Worked(x, (Amount(s[i], WorkedKey()) + if Flag(s[i], RunningKey()) then extra else 0) / 1000)])
      + WorkedFrom(s, i + 1, e, now, extra)
  }

  // The part that falls between a and b. If the entry reaches over an edge, its
  // tasks are taken to be spread evenly. An entry that was shortened by hand
  // has at most its whole length.
  function WorkedIn(x: Worked, a: nat, b: nat): (r: nat)
    ensures r <= Overlap(x.span, a, b)
  {
    var part := Overlap(x.span, a, b);
    if part == 0 then 0
    else
      var all := x.span.end - x.span.start;
      if x.seconds >= all then part
      else
        assert part * x.seconds / all <= part by { Smaller(part, x.seconds, all); }
        part * x.seconds / all
  }

  lemma Smaller(part: nat, n: nat, all: nat)
    requires n < all
    ensures part * n / all <= part
  {
    assert part * n <= part * all;
    assert part * all / all == part;
  }

  datatype Focus = Focus(tasks: nat, all: nat)

  // The seconds with a task, and all seconds. The first is never more.
  function FocusOf(x: seq<Worked>, a: nat, b: nat): (r: Focus)
    ensures r.tasks <= r.all
  {
    if |x| == 0 then Focus(0, 0)
    else
      var r := FocusOf(x[1..], a, b);
      Focus(r.tasks + WorkedIn(x[0], a, b), r.all + Overlap(x[0].span, a, b))
  }

  datatype Period = Today | Yesterday | ThisWeek | LastWeek | ThisMonth | LastMonth | ThisYear | AllTime

  function MonthStart(day: nat): (r: nat)
    ensures r <= day
  {
    if day < LastDay() then day - (DateOf(day).day - 1) else day
  }

  function YearStart(day: nat): (r: nat)
    ensures r <= day
  {
    if day < LastDay() then
      var d := DateOf(day);
      assert DayNumber(Date(d.year, 1, 1)) <= day;
      DayNumber(Date(d.year, 1, 1))
    else day
  }

  // The first second of a period and the first one after it. Weeks start on
  // Monday.
  function Bounds(p: Period, now: nat): (r: (nat, nat))
    ensures r.0 <= r.1
  {
    var day := now / 86400;
    var week := if day < Weekday(day) then 0 else day - Weekday(day);
    var month := MonthStart(day);
    match p
    case Today => (day * 86400, (day + 1) * 86400)
    case Yesterday => (if day == 0 then 0 else (day - 1) * 86400, day * 86400)
    case ThisWeek => (week * 86400, (week + 7) * 86400)
    case LastWeek => (if week < 7 then 0 else (week - 7) * 86400, week * 86400)
    case ThisMonth => (month * 86400, (day + 1) * 86400)
    case LastMonth => (if month == 0 then 0 else MonthStart(month - 1) * 86400, month * 86400)
    case ThisYear => (YearStart(day) * 86400, (day + 1) * 86400)
    case AllTime => (0, (day + 1) * 86400)
  }
}
