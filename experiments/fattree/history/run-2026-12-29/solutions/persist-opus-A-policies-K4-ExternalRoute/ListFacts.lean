import experiments.fattree.runs.trial.RegexFacts

/-!
# AS-path lists on rendered paths
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model Company Company.Rx

def isShortDeny (ρ : String) : Bool :=
  ρ == "(,|\\{|\\}|^|$| )[0-9]$" || ρ == "(,|\\{|\\}|^|$| )[0-9][0-9]$" ||
  ρ == "(,|\\{|\\}|^|$| )[0-9][0-9][0-9]$" || ρ == "(,|\\{|\\}|^|$| )[0-9][0-9][0-9][0-9]$" ||
  ρ == "(,|\\{|\\}|^|$| )[0-9][0-9][0-9][0-9][0-9]$"

def kindOf (ρ : String) : Option Nat :=
  if ρ == ".*" || ρ == "(,|\\{|\\}|^|$| )[0-9]+$" || isInternalRe ρ then none
  else if isShortDeny ρ then some 2
  else if hasSub ρ "64500" then some 1 else if hasSub ρ "2914" then some 3
  else if hasSub ρ "7018" then some 4 else some 2

def needed (k : List (Bool × String)) : List Nat :=
  [1, 2, 3, 4].filter fun c => k.any fun x => kindOf x.2 == some c

def listRs (k : List (Bool × String)) : List Regex :=
  k.map (fun x => pr x.2) ++ (needed k).map (fun c => pr (classRegex c))

def lookupV (ρs : List String) (vs : List Bool) (ρ : String) : Bool :=
  match (ρs.zip vs).find? (·.1 == ρ) with
  | some x => x.2
  | none => false

def predOf (wan : Bool) (t : Nat) (ρ : String) : Option Bool :=
  if isInternalRe ρ then (if wan then some false else none) else some (predRe ρ t)

def listP (k : List (Bool × String)) (wan : Bool) (v : List Bool) (_ : List Bool) : Bool :=
  let vals := v.take k.length
  let cv := v.drop k.length
  [1, 2, 3, 4].all fun t => (cv != (needed k).map (· == t)) ||
    match predKey (predOf wan t) k with
    | some b => predKey (fun ρ => some (lookupV (k.map (·.2)) vals ρ)) k == some b
    | none => true

def keyOk (k : List (Bool × String)) : Bool :=
  k.all (fun x => (Regex.parse x.2).isOk && CB (pr x.2)) &&
  (needed k).all (fun c => (Regex.parse (classRegex c)).isOk && CB (pr (classRegex c))) &&
  check (listRs k) [] netAsns (listP k false) &&
  check (listRs k) [] (if k.any (fun x => isInternalRe x.2) then [] else netAsns) (listP k true)

end Company.Policies.K4
