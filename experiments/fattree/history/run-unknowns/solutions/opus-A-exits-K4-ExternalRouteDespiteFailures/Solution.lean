import experiments.fattree.spec.exits.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Final

/-!
# Every edge router reaches an external prefix despite failures (4 pods)

The proof is in the modules of this folder; `NOTES.md` explains it.
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model

theorem external_route_despite_failures (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) := by
  obtain ⟨S', hS', hiff⟩ := Trial.mem_allS hS hne h2
  have hT : ∀ r, ForTenants S r ↔ ForTenants S' r := by
    intro r; simp only [ForTenants, hiff]
  have hO : ∀ r, InOrder S r ↔ InOrder S' r := by
    intro r; simp only [InOrder, hT]
  have hA : Announced network p S W = Announced network p S' W := by
    funext i x; simp only [Announced, hO]
  have hR : External.Requirement network p S = External.Requirement network p S' := by
    funext X; simp only [External.Requirement, hT]
  rw [hA, hR]
  exact Trial.main_theorem p hp S' hS' F hF W hk

end FatTree.Exits.K4
