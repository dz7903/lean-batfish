import experiments.fattree.runs.trial.Defs

/-! # Selection: a shortest route beats the others of the interface (by the SMT solver) -/

namespace FatTree.Plain.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

theorem dom_learned (d : Nat) (re : Regex) :
    Dominates (Learned d re) (fun r => len r ≤ d) := by
  dominates_vc [Learned, len]

theorem dom_iface (ρ : Role) (hρ : ρ ≠ .e00) :
    Dominates (Iface ρ) (fun r => len r ≤ dist ρ) := by
  cases ρ
  · exact absurd rfl hρ
  all_goals exact dom_learned _ _

end FatTree.Plain.K12.Proof
