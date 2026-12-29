import experiments.fattree.runs.trial.Accept

/-!
# The exact environments and the plan of the liveness proof
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company Company.Abs

def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- The regex of the internal ASes. -/
def isInternalRe (ρ : String) : Bool := hasSub ρ "42[0-9]"

/-- The value a regex of the lists takes on paths of class `t`, as intended. -/
def predRe (ρ : String) (t : Nat) : Bool :=
  if ρ == ".*" || ρ == "(,|\\{|\\}|^|$| )[0-9]+$" then true
  else if ρ == "(,|\\{|\\}|^|$| )[0-9]$" || ρ == "(,|\\{|\\}|^|$| )[0-9][0-9]$" ||
      ρ == "(,|\\{|\\}|^|$| )[0-9][0-9][0-9]$" || ρ == "(,|\\{|\\}|^|$| )[0-9][0-9][0-9][0-9]$" ||
      ρ == "(,|\\{|\\}|^|$| )[0-9][0-9][0-9][0-9][0-9]$" then t != 2
  else if hasSub ρ "64500" then t == 1
  else if hasSub ρ "2914" then t == 3
  else if hasSub ρ "7018" then t == 4
  else t == 2

/-- First-match evaluation of AS-path list lines from values of their regexes. -/
def predLines (val : String → Option Bool) : List AsPathAccessListLine → Option Bool
  | [] => some false
  | l :: ls =>
    match val l.regex with
    | some true => some (l.action == .permit)
    | some false => predLines val ls
    | none => none

def keyOf (l : AsPathAccessList) : List (Bool × String) := l.lines.toList.map fun x => (x.action == .permit, x.regex)

/-- The shapes of the AS-path lists of the network. -/
def knownKeys : List (List (Bool × String)) :=
  (network.routers.toList.flatMap fun r => r.config.asPathAccessLists.toList.map fun x => keyOf x.2).eraseDups

/-- First-match evaluation on a list shape. -/
def predKey (val : String → Option Bool) : List (Bool × String) → Option Bool
  | [] => some false
  | (a, ρ) :: ls =>
    match val ρ with
    | some true => some a
    | some false => predKey val ls
    | none => none

def aslExp (t : Nat) (l : AsPathAccessList) : Option Bool :=
  if knownKeys.contains (keyOf l) then
    predKey (fun ρ => if isInternalRe ρ then none else some (predRe ρ t)) (keyOf l)
  else none

def aslW (t : Nat) (l : AsPathAccessList) : Option Bool :=
  if knownKeys.contains (keyOf l) then
    predKey (fun ρ => if isInternalRe ρ then some false else some (predRe ρ t)) (keyOf l)
  else none

/-- The range of class `d` of destinations. -/
def classRange (d : Nat) : NetRange := NetRange.under (destBlock d) (destLengths d).1 (destLengths d).2

/-- Whether two ranges share no prefix: their lengths, or a bit both care about, differ. -/
def disjointB (a b : NetRange) : Bool :=
  b.lens.hi < a.lens.lo || a.lens.hi < b.lens.lo ||
  ((a.wild.ip.bits ^^^ b.wild.ip.bits) &&& ~~~a.wild.wildcardMask &&& ~~~b.wild.wildcardMask) != 0

def lineRange (l : RouteFilterLine) : NetRange := ⟨l.ipWildcard, l.lengthRange⟩

def predRfl (d : Nat) : List RouteFilterLine → Option Bool
  | [] => some false
  | l :: ls =>
    if NetRange.subset (classRange d) (lineRange l) then some (l.action == .permit)
    else if disjointB (classRange d) (lineRange l) then predRfl d ls
    else none

def rfExp (d : Nat) (l : RouteFilterList) : Option Bool := predRfl d l.lines.toList

/-! ## Reaching the routers -/

def reachStep (d t s : Nat) (R : List Nat) : List Nat :=
  (List.range network.size).filter fun j =>
    R.contains j ||
    (network.routers[j]!).bgpLinks.any fun l =>
      R.contains l.sender && tierOf j < tierOf l.sender &&
        linkOpen s (aslExp t) (rfExp d) (network.routers[j]!).config l

def reach0 (d t s : Nat) : List Nat :=
  (List.range network.size).filter fun j =>
    tierOf j == 3 && (network.routers[j]!).externalPeers.size > 0 &&
      wanOpen s (aslW t) (rfExp d) (network.routers[j]!)

def reachN (d t s : Nat) : Nat → List Nat
  | 0 => reach0 d t s
  | n + 1 => reachStep d t s (reachN d t s n)

def planOk (d t s : Nat) : Bool :=
  (List.range network.size).all fun j => tierOf j != 0 || (reachN d t s 3).contains j

theorem plans_ok : [1, 2, 3, 4].all (fun d => [1, 2, 3, 4].all fun t => [1, 2, 3].all fun s => planOk d t s) = true := by
  native_decide

end Company.Policies.K4
