include "App.dfy"
include "Entries.dfy"

// The calendar: every item that mentions a date, and a page for each day.
module Calendar {
  import opened Base
  import opened Text
  import opened Outline
  import opened Edits
  import opened Dates
  import opened Tasks
  import opened Entries
  import App

  function CalendarMark(): string { "calendar" }
  function DayKey(): string { "own-day" }   // the date that an item is the page of

  // ----- Dates in a text -----

  predicate IsLetter(c: char) { 'a' <= Lower(c) <= 'z' }

  function LettersEnd(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
    decreases |s| - i
  {
    if i < |s| && IsLetter(s[i]) then LettersEnd(s, i + 1) else i
  }

  function Months(): seq<string>
  {
    ["january", "february", "march", "april", "may", "june", "july", "august", "september", "october", "november", "december"]
  }

  // `names` is Months(), which would be made again for every step otherwise.
  function MonthNamed(names: seq<string>, w: string, m: nat): (r: Option<nat>)
    requires m <= 12 == |names|
    ensures r.Some? ==> 1 <= r.value <= 12
    decreases 12 - m
  {
    if m == 12 then None
    else if w == names[m] || (|names[m]| > 3 && w == names[m][..3]) || (m == 8 && w == "sept") then Some(m + 1)
    else MonthNamed(names, w, m + 1)
  }

  // A month's name or its first three letters, and the position after it.
  function ReadMonth(s: string, i: nat): (r: Option<(nat, nat)>)
    requires i <= |s|
    ensures r.Some? ==> 1 <= r.value.0 <= 12 && i <= r.value.1 <= |s|
  {
    var e := LettersEnd(s, i);
    if !(i + 3 <= e <= i + 9) then None
    else
      match MonthNamed(Months(), seq(e - i, k requires 0 <= k < e - i => Lower(s[i + k])), 0)
      case None => None
      case Some(m) => Some((m, if e < |s| && s[e] == '.' then e + 1 else e))
  }

  // A day of the month such as 5, 05 or 5th, and the position after it.
  function ReadDay(s: string, i: nat): (r: Option<(nat, nat)>)
    requires i <= |s|
    ensures r.Some? ==> i <= r.value.1 <= |s|
  {
    if i == |s| || !IsDigit(s[i]) then None
    else
      var two := i + 1 < |s| && IsDigit(s[i + 1]);
      var n := if two then (s[i] as int - '0' as int) * 10 + (s[i + 1] as int - '0' as int) else s[i] as int - '0' as int;
      var e := if two then i + 2 else i + 1;
      if e < |s| && IsDigit(s[e]) then None
      else if StartsAt(s, e, "st") || StartsAt(s, e, "nd") || StartsAt(s, e, "rd") || StartsAt(s, e, "th") then Some((n, e + 2))
      else Some((n, e))
  }

  function AfterComma(s: string, i: nat): (r: nat)
    requires i <= |s|
    ensures i <= r <= |s|
  {
    SkipBlank(s, if i < |s| && s[i] == ',' then i + 1 else i)
  }

  function WithYear(s: string, i: nat, month: nat, day: nat): (r: Option<nat>)
    requires i <= |s|
    ensures r.Some? ==> exists k :: 0 <= k < |s| - 3 && IsDigit(s[k]) && IsDigit(s[k + 1]) && IsDigit(s[k + 2]) && IsDigit(s[k + 3])
  {
    var k := AfterComma(s, i);
    match (ReadTwo(s, k), ReadTwo(s, k + 2))
    case (Some(a), Some(b)) =>
      assert IsDigit(s[k]) && IsDigit(s[k + 1]) && IsDigit(s[k + 2]) && IsDigit(s[k + 3]);
      var d := Date(a * 100 + b, month, day);
      if k > i && !(k + 4 < |s| && IsDigit(s[k + 4])) && ValidDate(d) then Some(DayNumber(d)) else None
    case _ => None
  }

  // The date that starts at position i, as a day number: 2026-12-15,
  // Dec 15, 2026 or 15 December 2026.
  function DateAt(s: string, i: nat): Option<nat>
    requires i < |s|
  {
    if i > 0 && (IsDigit(s[i - 1]) || IsLetter(s[i - 1])) then None
    else if IsDigit(s[i]) then
      match ReadDate(s, i)
      case Some(d) => if i + 10 < |s| && IsDigit(s[i + 10]) then None else Some(DayNumber(d))
      case None =>
        match ReadDay(s, i)
        case None => None
        case Some((day, j)) =>
          match ReadMonth(s, SkipBlank(s, j))
          case None => None
          case Some((month, k)) => WithYear(s, k, month, day)
    else if IsLetter(s[i]) then
      match ReadMonth(s, i)
      case None => None
      case Some((month, j)) =>
        match ReadDay(s, SkipBlank(s, j))
        case None => None
        case Some((day, k)) => WithYear(s, k, month, day)
    else None
  }

  ghost predicate Has(s: string, day: nat) { exists i :: 0 <= i < |s| && DateAt(s, i) == Some(day) }

  // Adds the days that a text mentions from position i on, each one once.
  function DaysFrom(s: string, i: nat, acc: seq<nat>): (r: seq<nat>)
    requires i <= |s|
    ensures forall d :: d in r <==> d in acc || exists k :: i <= k < |s| && DateAt(s, k) == Some(d)
    decreases |s| - i
  {
    if i == |s| then acc
    else
      match DateAt(s, i)
      case Some(d) => DaysFrom(s, i + 1, if d in acc then acc else acc + [d])
      case None => DaysFrom(s, i + 1, acc)
  }

  // Whether four digits stand together somewhere, as in the year of every date.
  // Most texts have none, and then there is no need to look further.
  predicate MayHaveDate(s: string)
  {
    exists k :: 0 <= k < |s| - 3 && IsDigit(s[k]) && IsDigit(s[k + 1]) && IsDigit(s[k + 2]) && IsDigit(s[k + 3])
  } by method {
    var n := 0;
    for i := 0 to |s|
      invariant 0 <= n <= 3 && n <= i
      invariant forall k :: i - n <= k < i ==> IsDigit(s[k])
      invariant n < 3 && i > n ==> !IsDigit(s[i - n - 1])
      invariant forall k :: 0 <= k < i - 3 ==> !(IsDigit(s[k]) && IsDigit(s[k + 1]) && IsDigit(s[k + 2]) && IsDigit(s[k + 3]))
    {
      if '0' <= s[i] <= '9' {
        if n == 3 {
          assert IsDigit(s[i - 3]) && IsDigit(s[i - 3 + 1]) && IsDigit(s[i - 3 + 2]) && IsDigit(s[i - 3 + 3]);
          return true;
        }
        n := n + 1;
      } else { n := 0; }
    }
    return false;
  }

  lemma DateHasYear(s: string, i: nat)
    requires i < |s| && DateAt(s, i).Some?
    ensures MayHaveDate(s)
  {
    if ReadDate(s, i).Some? {
      assert IsDigit(s[i]) && IsDigit(s[i + 1]) && IsDigit(s[i + 2]) && IsDigit(s[i + 3]);
    }
  }

  function DaysIn(s: string, acc: seq<nat>): (r: seq<nat>)
    ensures forall d :: d in r <==> d in acc || Has(s, d)
  {
    if MayHaveDate(s) then DaysFrom(s, 0, acc)
    else
      assert forall i :: 0 <= i < |s| ==> DateAt(s, i).None? by {
        forall i | 0 <= i < |s| ensures DateAt(s, i).None? { if DateAt(s, i).Some? { DateHasYear(s, i); } }
      }
      acc
  }

  // ----- What is on each day -----

  ghost predicate Mentions(x: Item, day: nat) { Has(x.text, day) || Has(x.note, day) }

  // The days that an item mentions in its text or its note.
  function DaysOf(x: Item): (r: seq<nat>)
    ensures forall d :: d in r <==> Mentions(x, d)
  {
    DaysIn(x.note, DaysIn(x.text, []))
  }

  datatype Found = Found(day: nat, id: nat)

  function OnDays(days: seq<nat>, id: nat): (r: seq<Found>)
    ensures forall f :: f in r <==> f.id == id && f.day in days
  {
    var r := seq(|days|, k requires 0 <= k < |days| => Found(days[k], id));
    assert forall k :: 0 <= k < |days| ==> r[k].day == days[k];
    assert forall f :: f in r ==> f.id == id && f.day in days;
    assert forall f: Found :: f.id == id && f.day in days ==> f in r by {
      forall f: Found | f.id == id && f.day in days ensures f in r {
        var k :| 0 <= k < |days| && days[k] == f.day;
        assert r[k] == f;
      }
    }
    r
  }

  // An item is on a day exactly when it mentions the date, whether it is a
  // task, a session, a time entry or anything else. Only the pages of days
  // are left out, and mirrors, because the item they show is in the calendar.
  ghost predicate Lands(s: seq<Item>, i: nat, f: Found)
  {
    exists k :: i <= k < |s| && s[k].id == f.id && Value(s[k], DayKey()) == "" && Value(s[k], MirrorKey()) == "" && Mentions(s[k], f.day)
  }

  function FindFrom(s: seq<Item>, i: nat, acc: seq<Found>): (r: seq<Found>)
    requires i <= |s|
    ensures forall f :: f in r <==> f in acc || Lands(s, i, f)
    decreases |s| - i
  {
    if i == |s| then acc
    else
      var here := if Value(s[i], DayKey()) != "" || Value(s[i], MirrorKey()) != "" then [] else OnDays(DaysOf(s[i]), s[i].id);
      assert forall f :: Lands(s, i, f) <==> f in here || Lands(s, i + 1, f);
      FindFrom(s, i + 1, if |here| == 0 then acc else acc + here)
  }

  function Find(s: seq<Item>): (r: seq<Found>)
    ensures forall f :: f in r <==> Lands(s, 0, f)
  {
    FindFrom(s, 0, [])
  }

  // Entries and sessions start with their date, so they are in the calendar.
  lemma StampedLands(s: seq<Item>, i: nat, t: nat, rest: string)
    requires i < |s| && s[i].text == DayText(t) + rest && t < EndOfTime()
    requires |rest| > 0 ==> !IsDigit(rest[0])
    requires Value(s[i], DayKey()) == "" && Value(s[i], MirrorKey()) == ""
    ensures Found(t / 86400, s[i].id) in Find(s)
  {
    var d := DateOf(t / 86400);
    DateRoundTrip(d, rest);
    assert DateAt(s[i].text, 0) == Some(t / 86400);
    assert Has(s[i].text, t / 86400);
  }

  // ----- The pages of days -----

  function DayOfPage(x: Item): Option<nat>
  {
    var v := Value(x, DayKey());
    if v == "" then None else match ReadDate(v, 0) case Some(d) => Some(DayNumber(d)) case None => None
  }

  // The pages that have something on them.
  function Pages(s: seq<Item>, i: nat): seq<Found>
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then []
    else
      (match DayOfPage(s[i])
       case Some(d) => if AnyNamed(s, i + 1, End(s, i)) then [Found(d, s[i].id)] else []
       case None => []) + Pages(s, i + 1)
  }

  // Where the page of a day goes: before the first page of a later day.
  function PagePlace(s: seq<Item>, c: nat, day: nat, j: nat): (q: nat)
    requires WF(s) && c < |s| && c < j <= End(s, c)
    requires forall k :: c < k < End(s, c) ==> s[k].depth > s[c].depth
    ensures j <= q <= End(s, c) && Fits(s, q, s[c].depth + 1)
    decreases End(s, c) - j
  {
    if j == End(s, c) then j
    else if s[j].depth == s[c].depth + 1 && DayOfPage(s[j]).Some? && DayOfPage(s[j]).value > day then j
    else PagePlace(s, c, day, j + 1)
  }

  // Opens the page of a day, which is made when it is first opened.
  function OpenDay(a: App.State, day: nat): (r: App.State)
    requires App.Good(a)
    ensures App.Good(r)
  {
    if day >= LastDay() then a
    else
      var name := DateText(DateOf(day));
      match RowWith(a.doc.items, DayKey(), name, 0)
      case Some(i) => App.Settle(a.(zoom := Some(a.doc.items[i].id), at := [], query := "", cursor := App.Nowhere, group := App.NoGroup))
      case None =>
        var home := [Item(0, 0, "Calendar", "", false, true, [Pair(MarkKey(), CalendarMark())])];
        var page := [Item(0, 0, name, "", false, false, [Pair(DayKey(), name)]), Item(0, 1, "", "", false, false, [])];
        if !App.IsValidRestore(home) || !App.IsValidRestore(page) then a
        else
          var d := if RowWith(a.doc.items, MarkKey(), CalendarMark(), 0).Some? then a.doc else AddRows(a.doc, |a.doc.items|, home);
          match RowWith(d.items, MarkKey(), CalendarMark(), 0)
          case None => a
          case Some(c) =>
            var q := PagePlace(d.items, c, day, c + 1);
            var made := App.Commit(a, App.PasteAt(d, q, d.items[c].depth + 1, page), App.Caret(d.next + 1, App.TextField, 0), App.NoGroup);
            App.Settle(made.(zoom := Some(d.next), at := [], query := ""))
  }

  // The items that an item is nested under, outermost first.
  function Path(a: App.State, id: nat): seq<Item>
    requires App.Good(a)
  {
    var s := a.doc.items;
    var i := IndexOf(s, id);
    if i == |s| then []
    else var up := Ancestors(s, i); seq(|up|, k requires 0 <= k < |up| => s[up[k]])
  }

  // ----- Months -----

  // The days of a month: the number of the first one, how many there are, and
  // the weekday of the first, where Monday is 0.
  datatype Month = Month(year: nat, month: nat, first: nat, count: nat, weekday: nat)

  function MonthWith(day: nat): (m: Month)
    ensures day < LastDay() ==> m.first <= day < m.first + m.count
  {
    if day >= LastDay() then Month(1970, 1, 0, 31, Weekday(0))
    else
      var d := DateOf(day);
      var first := Date(d.year, d.month, 1);
      Month(d.year, d.month, DayNumber(first), DaysInMonth(d.year, d.month), Weekday(DayNumber(first)))
  }
}
