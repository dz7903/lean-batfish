import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ReachOrigin
import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.Checks

/-!
# R for the fat tree with 12 pods under the policy `open`

The proof is generic over a network that passes the computed checks (`Trial.allChecks`), and
the fat tree passes them (`Trial.allChecks_true`, by evaluation). See `NOTES.md`.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model

namespace Trial

theorem fromOrigin_of {r : Route} (h : fromOriginB r = true) : FromOrigin r := by
  unfold fromOriginB at h
  unfold FromOrigin
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    split at h
    · rename_i re hre
      exact ⟨re, hre, h⟩
    · cases h

theorem reach_generic (M : Network) (hM : allChecks M = true) :
    M.system.EventuallyStable (FatTree.Open M) M.init (ReachOrigin.Requirement M) := by
  intro ψ hψ env henv
  have hI : ∀ t i, Inv M i (M.system.run ψ env M.init t i) :=
    M.system.run_invariant_adm (FatTree.Open M) (Inv M) M.init (fun i => inv_init M i)
      (fun i Y x hx hY => update_inv hM i Y x hx hY) ψ env henv
  have h0 : ∃ T, ∀ t, T ≤ t → ∀ i, Good M 0 i (M.system.run ψ env M.init t i) :=
    stage M.system ψ hψ env (FatTree.Open M) henv M.init (Inv M) (fun _ _ => True) (Good M 0) hI
      ⟨0, fun _ _ _ => trivial⟩
      (fun i Y x hx _ _ => ⟨update_conn hM i Y x hx, fun h => absurd h (Nat.not_lt_zero _)⟩)
  have hs : ∀ L, (∃ T, ∀ t, T ≤ t → ∀ i, Good M L i (M.system.run ψ env M.init t i)) →
      ∃ T, ∀ t, T ≤ t → ∀ i, Good M (L + 1) i (M.system.run ψ env M.init t i) :=
    fun L h => stage M.system ψ hψ env (FatTree.Open M) henv M.init (Inv M) (Good M L)
      (Good M (L + 1)) hI h (fun i Y x hx hY hG => update_good hM L i Y x hx hY hG)
  obtain ⟨T, hT⟩ := hs 4 (hs 3 (hs 2 (hs 1 (hs 0 h0))))
  refine ⟨T, fun t ht i => ⟨?_, ?_⟩⟩
  · obtain ⟨r, hr, hrn⟩ := (hT t ht i).2 (hLvl hM i i.isLt)
    exact ⟨r, hr, hrn⟩
  · rintro r ⟨hr, hrn⟩
    have hb : blk r.network = true := blk_iff.mpr hrn
    exact fromOrigin_of (hFrom hM ((Every.ofKeeps (hI t i).1).2.2.1 r hr hb) hb)

end Trial

theorem reach :
    network.system.EventuallyStable (Open network) network.init
      (ReachOrigin.Requirement network) :=
  Trial.reach_generic network Trial.allChecks_true

end FatTree.Open.K12
