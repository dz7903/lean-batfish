import experiments.fattree.runs.trial.Paths

/-!
# The interfaces give valley-free routes

Each word of an interface's regex parses into a path whose tiers climb then descend
(`vfB`, checked by computation on the regex's words and the topology), so a route in the
interface of a router is valley-free there (`valleyFree_of_PR`).
-/

namespace FatTree.Guarded.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- A list of tiers that climbs then descends, by computation. -/
def utd (l : List Nat) : Bool := (List.range (l.length + 1)).any fun k =>
  decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of_utd {l : List Nat} (h : utd l = true) : UpThenDown l := by
  simp only [utd, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨_, _, (List.take_append_drop k l).symm, h1, h2⟩

/-- The tier of each role. -/
def roleTier : Role → Nat
  | .e00 | .e0 | .ep => 0
  | .a0 | .ap => 1
  | .c => 2

/-- The regex of each role's interface. -/
def roleRe : Role → Regex
  | .e00 => reE00
  | .a0 => reA0
  | .c | .e0 => reC
  | .ap => reAp
  | .ep => reEp

/-- A rendering, at a router of tier `t`, parses into a path whose tiers, followed by `t`,
climb then descend. -/
def vfB (t : Nat) (cs : List Char) : Bool :=
  match parsePath cs with
  | some ns => match ns.reverse.mapM (tierOfAs network) with
    | some ts => utd (ts ++ [t])
    | none => false
  | none => false

/-- What is checked of each role: its regex has the form the parser needs, and its words are
valley-free paths at the role's tier. -/
def roleOk (ro : Role) : Bool :=
  ((roleRe ro).repFree && noNeg (roleRe ro) && anchoredLeft (roleRe ro) &&
    anchoredRight (roleRe ro)) && (words (roleRe ro)).all (vfB (roleTier ro))

theorem roleOk_all : ∀ ro, roleOk ro = true := by
  intro ro; cases ro <;> native_decide

theorem tier_roleOf : ∀ i : Fin network.size, tier (hostOf network i) = some (roleTier (roleOf i.val)) := by
  native_decide

theorem reE00_empty : Regex.find reE00 "" = true := by native_decide

end FatTree.Guarded.K20.Sol
