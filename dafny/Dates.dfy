include "Base.dfy"

// Numbers and dates as text.
//
// A moment is a number of seconds since the start of 1970 on the clock on the
// wall, so there are no time zones here. The browser code converts.
module Dates {
  import opened Base

  // ----- Numbers -----

  function DigitChar(n: nat): (c: char)
    requires n < 10
    ensures '0' <= c <= '9' && c as int - '0' as int == n
  {
    ('0' as int + n) as char
  }

  predicate IsDigit(c: char) { '0' <= c <= '9' }

  function NatText(n: nat): (s: string)
    ensures |s| > 0 && forall i :: 0 <= i < |s| ==> IsDigit(s[i])
  {
    if n < 10 then [DigitChar(n)] else NatText(n / 10) + [DigitChar(n % 10)]
  }

  function Digits(s: string): (r: Option<nat>)
  {
    if |s| == 0 then None else DigitsFrom(s, 0, 0)
  }

  function DigitsFrom(s: string, i: nat, acc: nat): Option<nat>
    requires i <= |s|
    decreases |s| - i
  {
    if i == |s| then Some(acc)
    else if IsDigit(s[i]) then DigitsFrom(s, i + 1, acc * 10 + (s[i] as int - '0' as int))
    else None
  }

  lemma DigitsSnoc(s: string, i: nat, acc: nat, c: char)
    requires i <= |s| && IsDigit(c)
    ensures DigitsFrom(s + [c], i, acc) ==
            match DigitsFrom(s, i, acc) case Some(n) => Some(n * 10 + (c as int - '0' as int)) case None => None
    decreases |s| - i
  {
    if i < |s| { assert (s + [c])[i] == s[i]; if IsDigit(s[i]) { DigitsSnoc(s, i + 1, acc * 10 + (s[i] as int - '0' as int), c); } }
    else { assert (s + [c])[i] == c; }
  }

  // A number that is written can be read.
  lemma NatRoundTrip(n: nat)
    ensures Digits(NatText(n)) == Some(n)
  {
    if n < 10 {
      var s := NatText(n);
      assert s == [DigitChar(n)];
      assert DigitsFrom(s, 1, n) == Some(n);
      assert DigitsFrom(s, 0, 0) == DigitsFrom(s, 1, 0 * 10 + n);
    }
    else {
      NatRoundTrip(n / 10);
      DigitsSnoc(NatText(n / 10), 0, 0, DigitChar(n % 10));
    }
  }

  function TwoText(n: nat): (s: string)
    requires n < 100
    ensures |s| == 2 && IsDigit(s[0]) && IsDigit(s[1])
  {
    [DigitChar(n / 10), DigitChar(n % 10)]
  }

  function ReadTwo(s: string, i: nat): (r: Option<nat>)
    ensures r.Some? ==> i + 2 <= |s| && r.value < 100
  {
    if i + 2 <= |s| && IsDigit(s[i]) && IsDigit(s[i + 1])
    then Some((s[i] as int - '0' as int) * 10 + (s[i + 1] as int - '0' as int)) else None
  }

  // ----- The calendar -----

  datatype Date = Date(year: nat, month: nat, day: nat)

  predicate Leap(y: nat) { y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) }

  // Days in the years 1 to y.
  function DaysThrough(y: nat): nat { 365 * y + y / 4 - y / 100 + y / 400 }

  function DaysInMonth(y: nat, m: nat): (n: nat)
    ensures 28 <= n <= 31
  {
    if m == 2 then (if Leap(y) then 29 else 28)
    else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31
  }

  // Days in the year before month m.
  function DaysBeforeMonth(y: nat, m: nat): nat
    requires 1 <= m <= 13
  {
    if m == 1 then 0 else DaysBeforeMonth(y, m - 1) + DaysInMonth(y, m - 1)
  }

  predicate ValidDate(d: Date)
  {
    1970 <= d.year <= 9999 && 1 <= d.month <= 12 && 1 <= d.day <= DaysInMonth(d.year, d.month)
  }

  function Epoch(): nat { DaysThrough(1969) }

  lemma YearsGrow(a: nat, b: nat)
    requires a <= b
    ensures DaysThrough(a) + 365 * (b - a) <= DaysThrough(b)
    decreases b - a
  {
    if a < b { YearsGrow(a, b - 1); YearLength(b); }
  }

  lemma YearLength(y: nat)
    requires y > 0
    ensures DaysThrough(y) == DaysThrough(y - 1) + (if Leap(y) then 366 else 365)
  {}

  lemma MonthsFillYear(y: nat)
    ensures DaysBeforeMonth(y, 13) == if Leap(y) then 366 else 365
  {
    assert DaysBeforeMonth(y, 2) == 31;
    assert DaysBeforeMonth(y, 3) == 31 + DaysInMonth(y, 2);
    assert DaysBeforeMonth(y, 5) == DaysBeforeMonth(y, 3) + 61;
    assert DaysBeforeMonth(y, 7) == DaysBeforeMonth(y, 5) + 61;
    assert DaysBeforeMonth(y, 9) == DaysBeforeMonth(y, 7) + 62;
    assert DaysBeforeMonth(y, 11) == DaysBeforeMonth(y, 9) + 61;
    assert DaysBeforeMonth(y, 13) == DaysBeforeMonth(y, 11) + 61;
  }

  // The number of a date, counted from 1970-01-01.
  function DayNumber(d: Date): nat
    requires ValidDate(d)
  {
    YearsGrow(1969, d.year - 1);
    DaysThrough(d.year - 1) - Epoch() + DaysBeforeMonth(d.year, d.month) + d.day - 1
  }

  function LastDay(): nat { DaysThrough(9999) - Epoch() }

  function YearOf(n: nat, y: nat): (r: nat)
    requires 1970 <= y <= 9999 && DaysThrough(y - 1) - Epoch() <= n < LastDay()
    ensures y <= r <= 9999
    ensures DaysThrough(r - 1) - Epoch() <= n < DaysThrough(r) - Epoch()
    decreases 9999 - y
  {
    if n < DaysThrough(y) - Epoch() then y else YearOf(n, y + 1)
  }

  function MonthOf(y: nat, n: nat, m: nat): (r: nat)
    requires 1 <= m <= 12 && DaysBeforeMonth(y, m) <= n < DaysBeforeMonth(y, 13)
    ensures m <= r <= 12
    ensures DaysBeforeMonth(y, r) <= n < DaysBeforeMonth(y, r + 1)
    decreases 12 - m
  {
    if n < DaysBeforeMonth(y, m + 1) then m else MonthOf(y, n, m + 1)
  }

  // The date with a number. It is proved to be the right one, because turning
  // it back into a number gives the same number.
  function DateOf(n: nat): (d: Date)
    requires n < LastDay()
    ensures ValidDate(d) && DayNumber(d) == n
  {
    var y := YearOf(n, 1970);
    var k := n - (DaysThrough(y - 1) - Epoch());
    YearLength(y);
    MonthsFillYear(y);
    var m := MonthOf(y, k, 1);
    Date(y, m, k - DaysBeforeMonth(y, m) + 1)
  }

  // Monday is 0.
  function Weekday(day: nat): nat { (day + 3) % 7 }

  // ----- Dates and times as text -----

  function DateText(d: Date): (s: string)
    requires ValidDate(d)
    ensures |s| == 10
  {
    TwoText(d.year / 100) + TwoText(d.year % 100) + "-" + TwoText(d.month) + "-" + TwoText(d.day)
  }

  // Reads a date such as 2026-12-20 at position i.
  function ReadDate(s: string, i: nat): (r: Option<Date>)
    ensures r.Some? ==> i + 10 <= |s| && ValidDate(r.value)
  {
    if i + 10 > |s| || s[i + 4] != '-' || s[i + 7] != '-' then None
    else
      match (ReadTwo(s, i), ReadTwo(s, i + 2), ReadTwo(s, i + 5), ReadTwo(s, i + 8))
      case (Some(a), Some(b), Some(m), Some(d)) =>
        var date := Date(a * 100 + b, m, d);
        if ValidDate(date) then Some(date) else None
      case _ => None
  }

  lemma DateRoundTrip(d: Date, rest: string)
    requires ValidDate(d)
    ensures ReadDate(DateText(d) + rest, 0) == Some(d)
  {}

  // A time such as 09:05, as minutes.
  function ReadTime(s: string, i: nat): (r: Option<nat>)
    ensures r.Some? ==> i + 5 <= |s| && r.value < 1440
  {
    if i + 5 > |s| || s[i + 2] != ':' then None
    else match (ReadTwo(s, i), ReadTwo(s, i + 3))
      case (Some(h), Some(m)) => if h < 24 && m < 60 then Some(h * 60 + m) else None
      case _ => None
  }

  function TimeText(minutes: nat): (s: string)
    requires minutes < 1440
    ensures |s| == 5
  {
    TwoText(minutes / 60) + ":" + TwoText(minutes % 60)
  }

  // The last moment that can be written.
  function EndOfTime(): nat { LastDay() * 86400 }

  function DayText(t: nat): (s: string)
    ensures |s| == 10
  {
    if t < EndOfTime() then DateText(DateOf(t / 86400)) else "9999-12-31"
  }

  function ClockText(t: nat): (s: string) { TimeText(t % 86400 / 60) }
}
