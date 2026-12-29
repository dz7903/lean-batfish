import LeanBatfish.Data.Regex

/-! A copy of the matcher of `LeanBatfish/Data/Regex.lean`, whose auxiliary functions are private. -/

namespace Company.Trial.Rx
open LeanBatfish

def isLineTerminator (c : Char) : Bool :=
  c == '\n' || c == '\r' || c == '\u0085' || c == '\u2028' || c == '\u2029'

def insertSorted (xs : List Nat) (x : Nat) : List Nat :=
  match xs with
  | [] => [x]
  | y :: ys => if x < y then x :: xs else if x == y then xs else y :: insertSorted ys x

def union (xs ys : List Nat) : List Nat := ys.foldl insertSorted xs

def iterate (step : Nat → List Nat) (frontier : List Nat) (min : Nat)
    (max : Option Nat) (fuel : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    if frontier.isEmpty || max == some 0 then acc
    else
      let next := frontier.foldl (fun s p => union s (step p)) []
      let min' := min - 1
      let max' := max.map (· - 1)
      let acc' := if min' == 0 then union acc next else acc
      let frontier' := if min' == 0 then next.filter (fun p => !acc.contains p) else next
      iterate step frontier' min' max' fuel acc'

def ends (s : Array Char) : Regex → Nat → List Nat
  | .empty, i => [i]
  | .chars c, i => if h : i < s.size then (if c.contains s[i] then [i + 1] else []) else []
  | .seq a b, i => (ends s a i).foldl (fun acc j => union acc (ends s b j)) []
  | .alt a b, i => union (ends s a i) (ends s b i)
  | .rep a min max, i =>
    let start := if min == 0 then [i] else []
    iterate (ends s a) [i] min max (s.size + min + 1) start
  | .start, i => if i == 0 then [i] else []
  | .finish, i =>
    if i == s.size then [i]
    else if h : i + 1 = s.size then
      if isLineTerminator s[i] && !(s[i] == '\n' && i > 0 && s[i - 1]! == '\r') then [i]
      else []
    else if h : i + 2 = s.size then
      if s[i] == '\r' && s[i + 1] == '\n' then [i] else []
    else []

end Company.Trial.Rx

namespace Company.Trial.Rx

/-- One step of `insertSorted`, with the recursive call as an argument. -/
def insStep (rec : List Nat) (y : Nat) (ys : List Nat) (x : Nat) : List Nat :=
  if x < y then x :: y :: ys else if x == y then y :: ys else y :: rec

/-- One step of `iterate`, with the recursive call as an argument. -/
def iterStep (rec : List Nat → Nat → Option Nat → List Nat → List Nat) (un : List Nat → List Nat → List Nat)
    (step : Nat → List Nat) (frontier : List Nat) (min : Nat) (max : Option Nat) (acc : List Nat) : List Nat :=
  if frontier.isEmpty || max == some 0 then acc
  else
    let next := frontier.foldl (fun s p => un s (step p)) []
    let min' := min - 1
    let max' := max.map (· - 1)
    let acc' := if min' == 0 then un acc next else acc
    let frontier' := if min' == 0 then next.filter (fun p => !acc.contains p) else next
    rec frontier' min' max' acc'

def finishStep (ilt : Char → Bool) (s : Array Char) (i : Nat) : List Nat :=
  if i == s.size then [i]
  else if h : i + 1 = s.size then
    if ilt s[i] && !(s[i] == '\n' && i > 0 && s[i - 1]! == '\r') then [i]
    else []
  else if h : i + 2 = s.size then
    if s[i] == '\r' && s[i + 1] == '\n' then [i] else []
  else []

def startStep (i : Nat) : List Nat := if i == 0 then [i] else []

def repStart (min i : Nat) : List Nat := if min == 0 then [i] else []

end Company.Trial.Rx
