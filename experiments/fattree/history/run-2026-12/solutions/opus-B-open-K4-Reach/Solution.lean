import experiments.fattree.runs.trial.VCs

/-!
# R for the fat tree with 4 pods, policy `open`, by a CB-graph

The CB-graph (`Proof.G`, a `SystemCBGraph` of `network.system`) has, for every router, the
predicate `sel` (it selects a route for the destination that it sends on) connected to the
root `sel` at `edge0_0`; its invariant keeps every route for the destination among routes that
`edge0_0` originated. `SystemCBGraph.eventuallyStable` concludes.
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

namespace Proof

/-- The CB-graph. -/
def G : SystemCBGraph network.system (Open network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := (edge_facts he).1
  inv_empty := inv_empty
  inv_update v Y x hx hY := by
    obtain ⟨st, hupd, _, hinv⟩ := update_spec v Y x hx hY
    rw [hupd]; exact hinv
  root_update r hr Y x hx hY hown := by
    rcases root_cases hr with ⟨_, hc⟩ | ⟨ho, hown', hc⟩
    · rw [hc]; exact root_conn _ Y x hx hY
    · rw [hc]; exact root_sel _ ho Y x hx hY (hown .conn (by rw [hown']; simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨_, hv, hp, ho, hc, l, hl, hls, hlink⟩ := edge_facts he
    rw [hc]; rw [hp] at hsrc
    exact edge_sel e.src e.dst hv l hl hls hlink Y x hx hY hsrc (hown .conn (by rw [ho]; simp))

/-- The predicates to reach: every router selects. -/
def targets : List (Fin network.size × Idx) := (List.finRange network.size).map (·, .sel)

theorem fromOrigin_of {r : Route} (h : fromOriginB r = true) : FromOrigin r := by
  unfold fromOriginB at h
  unfold FromOrigin
  cases hre : Regex.parse "(^| )4200000200$" with
  | ok re =>
    rw [hre] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨re, rfl, h⟩
  | error e =>
    rw [hre] at h
    simp only [Bool.or_false, beq_iff_eq] at h
    exact Or.inl h

end Proof

open Proof in
theorem reach :
    network.system.EventuallyStable (Open network) network.init
      (ReachOrigin.Requirement network) := by
  refine @SystemCBGraph.eventuallyStable _ _ _ _ _ (inferInstanceAs (DecidableEq RouterState)) G
    network.init (fun v => inv_empty v) targets ?_ _ ?_
  · intro f hf
    simp only [targets, List.mem_map] at hf
    obtain ⟨v, _, rfl⟩ := hf
    exact Connected.of_connected (connected_ok v)
  · intro Y hY hQ i
    obtain ⟨r, hr, hrd, _⟩ := hQ (i, .sel) (by simp [targets])
    refine ⟨⟨r, hr, hrd⟩, fun r' hr' => ?_⟩
    obtain ⟨hr'b, hr'd⟩ := hr'
    exact fromOrigin_of (uB_mem (router_ok i).2.2.2.2.2.1 (fits_best (hY i) hr'b hr'd) hr'd).1

end FatTree.Open.K4
