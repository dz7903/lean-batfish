import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Eventually
import experiments.fattree.runs.trial.Steps

/-!
# R. Every router reaches the destination (4 pods, policy `guarded`)

Every update keeps the invariant `Inv`; every router is eventually `Started` forever; and,
level by level from `edge0_0`, every router eventually selects a route for the destination
forever (`Good`), since it updates after its parent does.
-/

namespace FatTree.Guarded.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Guarded.K4.Trial

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  intro ψ hfair env henv
  have hinv : ∀ t k, Inv k (N.system.run ψ env N.init t k) :=
    N.system.run_invariant_adm (Quiet N) Inv N.init
      (fun i => ⟨keepsBlock_empty, by simp [Network.init, AllFwd, RouterState.routes, Every]⟩)
      (fun i Y x hx hY => by
        have hx : x = #[] := hx
        subst hx
        exact inv_update i Y hY) ψ env henv
  have hstart : ∀ k, ∃ T, ∀ t, T ≤ t → Started k (N.system.run ψ env N.init t k) := by
    intro k
    exact N.system.eventually_of_update (Quiet N) ψ hfair env henv N.init Inv hinv
      (fun _ _ => True) (fun _ => ⟨0, fun _ _ => trivial⟩) (Started k) k
      (fun Y x hx _ _ => by
        have hx : x = #[] := hx
        subst hx
        exact started_update k Y)
  have stage : ∀ s k, ∃ T, ∀ t, T ≤ t → Started k (N.system.run ψ env N.init t k) ∧
      (lvl k.val < s → Good k (N.system.run ψ env N.init t k)) := by
    intro s
    induction s with
    | zero =>
      intro k
      obtain ⟨T, hT⟩ := hstart k
      exact ⟨T, fun t ht => ⟨hT t ht, fun h => absurd h (Nat.not_lt_zero _)⟩⟩
    | succ s ih =>
      intro k
      have hgood : lvl k.val < s + 1 →
          ∃ T, ∀ t, T ≤ t → Good k (N.system.run ψ env N.init t k) := by
        intro hk
        exact N.system.eventually_of_update (Quiet N) ψ hfair env henv N.init Inv hinv
          (fun j x => Started j x ∧ (lvl j.val < s → Good j x)) ih (Good k) k
          (fun Y x hx hI hR => by
            have hx : x = #[] := hx
            subst hx
            by_cases h12 : k.val = 12
            · have hke : edgeIdx = k := Fin.ext h12.symm
              subst hke
              exact good_update_origin Y hI (hR edgeIdx).1
            · exact good_update_child k h12 Y hI (hR k).1
                (fun j hj => (hR j).2 (by omega)))
      by_cases hk : lvl k.val < s + 1
      · obtain ⟨T, hT⟩ := System.eventually_and (hstart k) (hgood hk)
        exact ⟨T, fun t ht => ⟨(hT t ht).1, fun _ => (hT t ht).2⟩⟩
      · obtain ⟨T, hT⟩ := hstart k
        exact ⟨T, fun t ht => ⟨hT t ht, fun h => absurd h hk⟩⟩
  obtain ⟨T, hT⟩ := uniform_eventually _ (stage 5)
  refine ⟨T, fun t ht i => ?_⟩
  have hl : lvl i.val < 5 := by unfold lvl; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  obtain ⟨b, hb, hbd, _⟩ := (hT i t ht).2 hl
  exact ⟨b, hb, hbd⟩

end FatTree.Guarded.K4
