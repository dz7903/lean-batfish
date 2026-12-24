import experiments.fattree.runs.trial.Defs

/-!
# The AS paths of the interfaces, as patterns of AS numbers

Each interface's regex is included (`Cre.incl`, checked by computation) in a union of
*patterns*: sequences of sets of AS numbers, separated by spaces. A pattern says which AS
numbers an AS path has, one segment per set; the tiers of the sets give the path's tiers.
-/

namespace FatTree.Irregular.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- A literal word. -/
def wordOf (s : String) : Cre := .word (s.toList.map Char.toNat)

/-- One of the AS numbers of `S`, in decimal. -/
def tokCre (S : List Nat) : Cre := Cre.unionOf (S.map fun a => wordOf (toString a))

/-- A pattern: one AS number of each set, separated by spaces. -/
def patCre : List (List Nat) → Cre
  | [] => .none
  | [S] => tokCre S
  | S :: rest => .concat (tokCre S) (.concat (wordOf " ") (patCre rest))

/-- One of the patterns. -/
def patsCre (ps : List (List (List Nat))) : Cre := Cre.unionOf (ps.map patCre)

def asE : List Nat := [4200000200]
def asA0 : List Nat := (List.range 6).map (4200000100 + ·)
def asD : List Nat := [4200000101]
def asC : List Nat := (List.range 36).map (4200100000 + ·)
def asAp : List Nat :=
  ([2, 3, 4, 5, 7, 8, 9, 10].flatMap fun p => (List.range 6).map fun i => 4200000000 + 1000 * p + 100 + i) ++
  ([646, 647, 648].flatMap fun x => (List.range 6).map (x * 100 + ·))

/-- The paths through a pod-0 aggregation router, possibly drained. -/
def tailPats : List (List (List Nat)) := [[asA0, asE], [asD, asD, asD, asA0, asE]]

/-- The patterns of the AS paths at each role (but `edge0_0`, whose paths are empty). -/
def pats : Role → List (List (List Nat))
  | .e0 => []
  | .a0 => [[asE]]
  | .c | .e0x => tailPats
  | .ap => tailPats.map (asC :: ·)
  | .ep => [[asAp], [asAp, asAp], [asAp, asAp, asAp]].flatMap fun pre => tailPats.map (pre ++ asC :: ·)

/-- The regex of each role's interface. -/
def reOf : Role → Regex
  | .e0 => reA0
  | .a0 => reA0
  | .c => reC
  | .ap => reAp
  | .e0x => reE0x
  | .ep => reEp

/-- The tier of each role. -/
def roleTier : Role → Nat
  | .e0 | .e0x | .ep => 0
  | .a0 | .ap => 1
  | .c => 2

/-- A list of tiers climbs then descends, by computation. -/
def utd (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

end FatTree.Irregular.K12.VF
