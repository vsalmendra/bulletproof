// How large the text of the outline is shown.
module Size {
  // In percent. The steps grow with the text, so that each one is as noticeable.
  const TextSizes: seq<int> := [75, 85, 100, 115, 130, 150, 175, 200]

  function NextLarger(now: int, i: nat): int
    requires i < |TextSizes|
    decreases |TextSizes| - i
  {
    if i == |TextSizes| - 1 || TextSizes[i] > now then TextSizes[i] else NextLarger(now, i + 1)
  }

  function NextSmaller(now: int, i: nat): int
    requires i < |TextSizes|
  {
    if i == 0 || TextSizes[i] < now then TextSizes[i] else NextSmaller(now, i - 1)
  }

  function OtherTextSize(now: int, larger: bool): int
  { if larger then NextLarger(now, 0) else NextSmaller(now, |TextSizes| - 1) }

  // What the browser kept may be anything.
  function TextSize(kept: int): int
  { if kept in TextSizes then kept else 100 }

  // It is always one of the sizes, and moves the way that was asked for, until
  // the last one. The way back leads to the same size.
  lemma {:fuel NextLarger, 9} {:fuel NextSmaller, 9} TextSizeSteps(now: int, larger: bool)
    requires now in TextSizes
    ensures TextSize(now) == now
    ensures var to := OtherTextSize(now, larger);
      to in TextSizes &&
      (to == now ==> now == if larger then 200 else 75) &&
      (to != now ==> (to > now <==> larger) && OtherTextSize(to, !larger) == now)
  {
    var i :| 0 <= i < |TextSizes| && TextSizes[i] == now;
    assert i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7;
  }
}
