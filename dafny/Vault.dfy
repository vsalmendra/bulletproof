include "Base.dfy"

// What encryption relies on besides the ciphers, which are in a library.
//
// An outline is encrypted, and the reverse, by moving it to a new folder on
// Google Drive. So a folder is encrypted from its first file on, or never, and
// the old one can be removed as a whole. Other devices may write to the old
// folder meanwhile. This decides what to do when, and proves that nothing they
// wrote is lost.
module Vault {
  import opened Base

  // ----- Moving to another folder -----

  // The old folder has numbered changes, and each number can be written once.
  // It is closed by taking the next number for a note that says where the
  // outline is now. Nobody can write a change after that.
  datatype Old = Old(written: nat, closed: bool, removed: bool)

  // What the device that moves the outline did so far: up to which change it
  // read the old folder, up to which one the new folder has a copy, and up to
  // which one that copy was read back and was the same.
  datatype Done = Done(read: nat, copied: Option<nat>, checked: Option<nat>, closed: bool, ready: bool)

  datatype Action = Copy | Check | Close | Announce | Remove

  function Next(d: Done): Action
  {
    if d.closed then if d.ready then Remove else Announce
    else if d.copied != Some(d.read) then Copy
    else if d.checked != d.copied then Check
    else Close
  }

  // What the actions do. An action that fails changes nothing. Closing fails
  // if someone else took the number, and then this device reads what is new.
  function After(o: Old, d: Done): (Old, Done)
  {
    match Next(d)
    case Copy => (o, d.(copied := Some(d.read)))
    case Check => (o, d.(checked := d.copied))
    case Close => if o.written == d.read then (o.(closed := true), d.(closed := true)) else (o, d)
    case Announce => (o, d.(ready := true))
    case Remove => (o.(removed := true), d)
  }

  ghost predicate Step(o: Old, d: Done, o': Old, d': Done)
  {
    (o', d') == After(o, d)
    || (!o.closed && d' == d && o' == o.(written := o.written + 1))                  // someone else writes
    || (!d.closed && o' == o && d.read < d'.read <= o.written && d' == d.(read := d'.read))   // this device reads
  }

  ghost predicate Fine(o: Old, d: Done)
  {
    d.read <= o.written && d.closed == o.closed
    // Once it is closed, the new folder has everything, and it was checked.
    && (o.closed ==> d.checked == Some(o.written))
    && (o.removed ==> o.closed && d.ready)
  }

  lemma Begins(o: Old, read: nat)
    requires !o.closed && !o.removed && read <= o.written
    ensures Fine(o, Done(read, None, None, false, false))
  {}

  lemma StaysFine(o: Old, d: Done, o': Old, d': Done)
    requires Fine(o, d) && Step(o, d, o', d')
    ensures Fine(o', d')
  {}

  // The old folder only goes when a copy of all that was ever written to it was
  // read back, and nobody can add to it any more.
  lemma NothingIsLost(o: Old, d: Done)
    requires Fine(o, d) && (o.removed || Next(d) == Remove)
    ensures o.closed && d.checked == Some(o.written)
  {}

  // If nobody else writes, four actions are enough to get to where the old
  // folder can go.
  lemma Finishes(o: Old, d: Done)
    requires Fine(o, d) && !o.closed && d.read == o.written && !d.ready
    ensures var (o1, d1) := After(o, d); var (o2, d2) := After(o1, d1); var (o3, d3) := After(o2, d2); var (o4, d4) := After(o3, d3);
            Next(d1) == Remove || Next(d2) == Remove || Next(d3) == Remove || Next(d4) == Remove
  {}

  // ----- Which key -----

  // `mine` names the key of the copy in this browser, and `theirs` that of the
  // folder. They are empty without encryption.
  datatype Way = Go | Unlock | AskReadable

  // Nothing is read or written before both are the same. If the folder says
  // that it is not encrypted and the outline here is, only the user can agree to
  // that, because it could be a trick to get the outline in readable form.
  function Meet(mine: string, theirs: string): (r: Way)
    ensures r == Go <==> mine == theirs
    ensures mine != "" && theirs == "" ==> r == AskReadable
  {
    if mine == theirs then Go else if theirs == "" then AskReadable else Unlock
  }

  // Whether files are written encrypted. Where it is used the two agree, so an
  // encrypted folder never gets a readable file.
  predicate Sealed(mine: string) { mine != "" }

  lemma NeverReadable(mine: string, theirs: string)
    requires Meet(mine, theirs) == Go && theirs != ""
    ensures Sealed(mine)
  {}

  // ----- The locked copies of the key -----

  // `cred` names the passkey that opens a copy, and is empty for other kinds.
  datatype Lock = Lock(id: string, kind: string, cred: string)

  ghost predicate Opens(locks: seq<Lock>, kind: string) { exists l <- locks :: l.kind == kind }
  // A passkey can be deleted by accident, so it is never the only way in.
  ghost predicate Safe(locks: seq<Lock>) { Opens(locks, "password") && Opens(locks, "code") }

  function Keep(locks: seq<Lock>, keep: Lock -> bool): (r: seq<Lock>)
    ensures forall l :: l in r <==> l in locks && keep(l)
  {
    if |locks| == 0 then []
    else
      var rest := Keep(locks[1..], keep);
      assert forall l :: l in locks <==> l == locks[0] || l in locks[1..];
      if keep(locks[0]) then [locks[0]] + rest else rest
  }

  // A passkey that is added again takes the place of what it opened before.
  function AddPasskey(locks: seq<Lock>, new_: Lock): (r: seq<Lock>)
    requires new_.kind == "passkey"
    ensures new_ in r
    ensures forall l <- locks :: l.kind != "passkey" || l.cred != new_.cred ==> l in r
    ensures Safe(locks) ==> Safe(r)
  {
    Keep(locks, (l: Lock) => !(l.kind == "passkey" && l.cred == new_.cred)) + [new_]
  }

  // Only passkeys can be removed.
  function RemovePasskey(locks: seq<Lock>, id: string): (r: seq<Lock>)
    ensures forall l :: l in r <==> l in locks && !(l.kind == "passkey" && l.id == id)
    ensures Safe(locks) ==> Safe(r)
  {
    Keep(locks, (l: Lock) => !(l.kind == "passkey" && l.id == id))
  }

  // The old password opens nothing any more, and everything else still works.
  function SetPassword(locks: seq<Lock>, new_: Lock): (r: seq<Lock>)
    requires new_.kind == "password"
    ensures forall l :: l in r && l.kind == "password" ==> l == new_
    ensures forall l <- locks :: l.kind != "password" ==> l in r
    ensures Safe(locks) ==> Safe(r)
  {
    Keep(locks, (l: Lock) => l.kind != "password") + [new_]
  }

  // ----- Passwords -----

  // Characters that a guess would not get from the one before them, such as the
  // second one of "aa" or "ab".
  function Fresh(s: string): nat
  {
    if |s| == 0 then 0
    else Fresh(s[..|s| - 1]) + if |s| > 1 && Near(s[|s| - 2], s[|s| - 1]) then 0 else 1
  }
  predicate Near(a: char, b: char) { -1 <= a as int - b as int <= 1 }

  function Kind(c: char): nat
    ensures Kind(c) < 4
  {
    if 'a' <= c <= 'z' then 0 else if 'A' <= c <= 'Z' then 1 else if '0' <= c <= '9' then 2 else 3
  }
  predicate Has(s: string, k: nat) { exists i :: 0 <= i < |s| && Kind(s[i]) == k }

  // Bits for each character, in tenths. It is less than for random ones,
  // because people choose words.
  function Bits(s: string): nat
  {
    20 + (if Has(s, 1) then 3 else 0) + (if Has(s, 2) then 4 else 0) + (if Has(s, 3) then 6 else 0)
  }

  function Strength(s: string): nat { Fresh(s) * Bits(s) / 10 }

  // 0: too short to be used, 1: weak, 2: good, 3: strong.
  function Grade(s: string): (r: nat)
    ensures r <= 3 && (|s| < 12 ==> r == 0)
  {
    if |s| < 12 || Strength(s) < 20 then 0 else if Strength(s) < 36 then 1 else if Strength(s) < 52 then 2 else 3
  }

  // Making a password longer never makes it count as weaker.
  lemma LongerIsNotWeaker(s: string, c: char)
    ensures Strength(s + [c]) >= Strength(s)
    ensures Grade(s + [c]) >= Grade(s)
  {
    var t := s + [c];
    assert t[..|t| - 1] == s;
    assert Fresh(t) >= Fresh(s);
    forall k | Has(s, k) ensures Has(t, k) {
      var i :| 0 <= i < |s| && Kind(s[i]) == k;
      assert t[i] == s[i];
    }
    assert Bits(t) >= Bits(s);
    Product(Fresh(s), Fresh(t), Bits(s), Bits(t));
  }

  lemma Product(a: nat, b: nat, c: nat, d: nat)
    requires a <= b && c <= d
    ensures a * c <= b * d
  {
    assert a * c <= b * c by { assert (b - a) * c >= 0; }
    assert b * c <= b * d by { assert b * (d - c) >= 0; }
  }
}
