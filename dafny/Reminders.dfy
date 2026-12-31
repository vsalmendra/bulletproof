include "Calendar.dfy"

// Reminders: an item with a time, such as 14:30, 9h or 14h30, and a date. The
// date is in the item, or it is the one of the day's page that the item is on.
module Reminders {
  import opened Base
  import opened Text
  import opened Outline
  import opened Dates
  import opened Tasks
  import opened Entries
  import Calendar

  predicate Joined(c: char) { IsDigit(c) || Calendar.IsLetter(c) || c == ':' }
  function Digit(c: char): (r: nat) requires IsDigit(c) ensures r < 10 { c as int - '0' as int }

  // The minutes that are at position i, after a ':' or an 'h'.
  function MinutesAt(s: string, i: nat): (r: Option<nat>)
    ensures r.Some? ==> r.value < 60
  {
    if i + 2 <= |s| && IsDigit(s[i]) && IsDigit(s[i + 1]) && s[i] < '6' && (i + 2 == |s| || !Joined(s[i + 2]))
    then Some(Digit(s[i]) * 10 + Digit(s[i + 1])) else None
  }

  // The time that begins at position i, in minutes since midnight.
  function TimeAt(s: string, i: nat): (r: Option<nat>)
    requires i < |s|
    ensures r.Some? ==> r.value < 1440
  {
    if !IsDigit(s[i]) || (i > 0 && Joined(s[i - 1])) then None
    else
      var two := i + 1 < |s| && IsDigit(s[i + 1]);
      var hour := if two then Digit(s[i]) * 10 + Digit(s[i + 1]) else Digit(s[i]);
      var j := if two then i + 2 else i + 1;
      if hour >= 24 || j >= |s| then None
      else if s[j] == ':' then (match MinutesAt(s, j + 1) case Some(m) => Some(hour * 60 + m) case None => None)
      else if s[j] == 'h' then
        if j + 1 == |s| || !Joined(s[j + 1]) then Some(hour * 60)
        else (match MinutesAt(s, j + 1) case Some(m) => Some(hour * 60 + m) case None => None)
      else None
  }

  // The first time in a text.
  function TimeFrom(s: string, i: nat): (r: Option<nat>)
    requires i <= |s|
    ensures r.None? ==> forall k :: i <= k < |s| ==> TimeAt(s, k).None?
    ensures r.Some? ==> r.value < 1440 && exists k :: i <= k < |s| && TimeAt(s, k) == r && forall j :: i <= j < k ==> TimeAt(s, j).None?
    decreases |s| - i
  {
    if i == |s| then None else match TimeAt(s, i) case Some(m) => Some(m) case None => TimeFrom(s, i + 1)
  }

  // What is above an item: the page of a day, and what the app writes itself
  // about tracked time, where a time is no reminder. Each with its depth.
  datatype Above = Above(page: Option<(nat, nat)>, tracked: Option<nat>)

  function Next(x: Item, a: Above): Above
  {
    var page := if a.page.Some? && x.depth <= a.page.value.1 then None else a.page;
    var tracked := if a.tracked.Some? && x.depth <= a.tracked.value then None else a.tracked;
    Above(match Calendar.DayOfPage(x) case Some(d) => Some((d, x.depth)) case None => page,
          if tracked.None? && Value(x, MarkKey()) == HomeMark() then Some(x.depth) else tracked)
  }

  function AboveOf(s: seq<Item>, i: nat): Above
    requires i <= |s|
  { if i == 0 then Above(None, None) else Next(s[i - 1], AboveOf(s, i - 1)) }

  // The days of an item: those in its text, or else the day of its page.
  function DaysFor(x: Item, a: Above): seq<nat>
  {
    var own := Calendar.DaysIn(x.text, []);
    if |own| > 0 then own else match a.page case Some((d, _)) => [d] case None => []
  }

  datatype Reminder = Reminder(id: nat, at: nat) // `at` in seconds since 1970, by the clock on the wall

  // What item i reminds of. Completed items remind of nothing, and mirrors
  // leave it to their originals.
  function Of(x: Item, a: Above): (r: seq<Reminder>)
    ensures x.done ==> r == []
    ensures forall m :: m in r ==> m.id == x.id
  {
    if x.done || Value(x, MirrorKey()) != "" || Value(x, Calendar.DayKey()) != "" || Next(x, a).tracked.Some? then []
    else match TimeFrom(x.text, 0)
      case None => []
      case Some(t) =>
        var b := Next(x, a);
        var days := DaysFor(x, b);
        seq(|days|, k requires 0 <= k < |days| => Reminder(x.id, days[k] * 86400 + t * 60))
  }

  function From(s: seq<Item>, i: nat, a: Above, acc: seq<Reminder>): (r: seq<Reminder>)
    requires i <= |s| && a == AboveOf(s, i)
    ensures forall m :: m in r <==> m in acc || exists k :: i <= k < |s| && m in Of(s[k], AboveOf(s, k))
    decreases |s| - i
  {
    if i == |s| then acc
    else
      var here := Of(s[i], a);
      From(s, i + 1, Next(s[i], a), if |here| == 0 then acc else acc + here)
  }

  // All reminders: exactly those of the items.
  function All(s: seq<Item>): (r: seq<Reminder>)
    ensures forall m :: m in r <==> exists k :: 0 <= k < |s| && m in Of(s[k], AboveOf(s, k))
  { From(s, 0, Above(None, None), []) }

  // Every moment is in one stretch of time only, so looking at one stretch
  // after the other shows each reminder once.
  predicate In(m: Reminder, after: nat, until: nat) { after < m.at <= until }

  lemma Once(m: Reminder, a: nat, b: nat, c: nat)
    requires a <= b <= c
    ensures In(m, a, c) <==> In(m, a, b) || In(m, b, c)
    ensures !(In(m, a, b) && In(m, b, c))
  {}

  function Due(r: seq<Reminder>, after: nat, until: nat): (d: seq<Reminder>)
    ensures forall m :: m in d <==> m in r && In(m, after, until)
  { if |r| == 0 then [] else (if In(r[0], after, until) then [r[0]] else []) + Due(r[1..], after, until) }
}
