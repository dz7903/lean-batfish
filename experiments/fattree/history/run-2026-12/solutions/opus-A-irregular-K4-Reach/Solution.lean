import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Step

/-!
# R. Every router reaches the destination (4 pods, policy `irregular`)

The proof (see `NOTES.md`):
* every router keeps, at all times, only routes of a computed finite set `U` for the destination
  (`keeps_run`);
* after its first update, a router's main RIB has its connected routes (`base_update`);
* along a spanning tree rooted at `edge0_0`, a router's update makes it select a route for the
  destination that it passes on (`root_good`, `step_good`), once its parent does;
* fairness turns these into eventual stability (`eventually_of_step`), by induction on depth.
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model
open FatTree.Irregular.K4.Proof

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  intro ψ hψ env henv
  have hK := keeps_run ψ env henv
  have henv' : ∀ t i, env t i = #[] := henv
  -- after its first update, a router has its connected routes
  have hBase : ∀ i, ∃ T, ∀ t, T ≤ t → Base i (Sys.run ψ env network.init t i) := by
    intro i
    exact eventually_of_step Sys ψ hψ env network.init i (Base i) (fun _ _ => True)
      (fun _ => ⟨0, fun _ _ => trivial⟩)
      (fun t Y _ => by rw [henv']; exact base_update i Y)
  -- the routers select a route for the destination, by depth in the tree
  have hGood : ∀ d, ∀ i : Fin network.size, depth i = d →
      ∃ T, ∀ t, T ≤ t → Good i (Sys.run ψ env network.init t i) := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
    intro i hd
    by_cases hi : i.val = root
    · obtain rfl : i = ⟨root, root_lt⟩ := Fin.ext hi
      apply eventually_of_step Sys ψ hψ env network.init _ (Good _)
        (fun k x => Keeps k x ∧ (k = ⟨root, root_lt⟩ → Base k x))
      · intro k
        obtain ⟨T, hT⟩ := hBase k
        exact ⟨T, fun t ht => ⟨hK t k, fun _ => hT t ht⟩⟩
      · intro t Y hY
        rw [henv']
        exact root_good Y (fun k => (hY k).1) ((hY _).2 rfl)
    · obtain ⟨_, _, hplt, hdep, _⟩ := nonroot_facts i hi
      have hpar := ih (depth (parent i)) (by omega) ⟨parent i, hplt⟩ rfl
      apply eventually_of_step Sys ψ hψ env network.init _ (Good _)
        (fun k x => Keeps k x ∧ (k = i → Base k x) ∧ (k = ⟨parent i, hplt⟩ → Good k x))
      · intro k
        obtain ⟨T1, hT1⟩ := hBase k
        obtain ⟨T2, hT2⟩ := hpar
        refine ⟨max T1 T2, fun t ht => ⟨hK t k, fun _ => hT1 t (by omega), fun h => ?_⟩⟩
        subst h
        exact hT2 t (by omega)
      · intro t Y hY
        rw [henv']
        exact step_good i hi Y (fun k => (hY k).1) ((hY _).2.2 rfl) ((hY i).2.1 rfl)
  obtain ⟨T, hT⟩ := eventually_all (P := fun k t => Good k (Sys.run ψ env network.init t k))
    (fun k => hGood _ k rfl)
  refine ⟨T, fun t ht i => ?_⟩
  obtain ⟨b, hb, hbn, _⟩ := hT t ht i
  exact ⟨b, hb, hbn⟩

end FatTree.Irregular.K4
