import experiments.fattree.runs.trial.Defs

/-!
# Shortest routes beat the others, by the solver
-/

namespace FatTree.PlainVF

open LeanBatfish LeanBatfish.Smt

/-- The length of the shortest paths of a kind. -/
def dist : Kind → Nat
  | .e0 => 0 | .a0 => 1 | .ex => 2 | .c => 2 | .ap => 3 | .ep => 4

/-- What selection sees of an interface: the length of the path, `d` or at least `d + 2`. -/
def LenIntf (d : Nat) (r : Route) : Prop :=
  Base r ∧ (r.asPath.length = d ∨ r.asPath.length ≥ d + 2)

def LenShort (d : Nat) (r : Route) : Prop := Base r ∧ r.asPath.length = d

theorem dom_len1 : Dominates (LenIntf 1) (LenShort 1) := by
  dominates_vc [LenIntf, LenShort, Base, Route.asPath, Option.map_some, Option.map_none]
theorem dom_len2 : Dominates (LenIntf 2) (LenShort 2) := by
  dominates_vc [LenIntf, LenShort, Base, Route.asPath, Option.map_some, Option.map_none]
theorem dom_len3 : Dominates (LenIntf 3) (LenShort 3) := by
  dominates_vc [LenIntf, LenShort, Base, Route.asPath, Option.map_some, Option.map_none]
theorem dom_len4 : Dominates (LenIntf 4) (LenShort 4) := by
  dominates_vc [LenIntf, LenShort, Base, Route.asPath, Option.map_some, Option.map_none]

theorem intf_lenIntf {k : Kind} (hk : k ≠ .e0) {r : Route} (h : Intf k r) :
    LenIntf (dist k) r := by
  cases k <;> simp only [Intf, LenIntf, dist] at h ⊢
  · exact absurd rfl hk
  all_goals exact ⟨h.1, h.2.2.elim (fun h => Or.inl h.2) Or.inr⟩

theorem short_of {k : Kind} (hk : k ≠ .e0) {r : Route} (h : Intf k r) (hl : LenShort (dist k) r) :
    Short k r := by
  cases k <;> simp only [Intf, Short, LenShort, dist] at h hl ⊢
  · exact absurd rfl hk
  all_goals
    refine ⟨h.1, ?_⟩
    rcases h.2.2 with h' | h'
    · exact h'
    · omega

theorem dominates (k : Kind) (hk : k ≠ .e0) : Dominates (Intf k) (LenShort (dist k)) := by
  intro c s hc hnc hs hS
  have key : Dominates (LenIntf (dist k)) (LenShort (dist k)) := by
    cases k
    · exact absurd rfl hk
    · exact dom_len2
    · exact dom_len1
    · exact dom_len2
    · exact dom_len3
    · exact dom_len4
  exact key c s (intf_lenIntf hk hc) hnc (intf_lenIntf hk hs) hS

end FatTree.PlainVF

namespace FatTree.PlainVF
theorem short_len {k : Kind} (hk : k ≠ .e0) {r : LeanBatfish.Route} (h : Short k r) :
    LenShort (dist k) r := by
  cases k <;> simp only [Short, LenShort, dist] at h ⊢
  · exact absurd rfl hk
  all_goals exact ⟨h.1, h.2.2⟩
end FatTree.PlainVF
