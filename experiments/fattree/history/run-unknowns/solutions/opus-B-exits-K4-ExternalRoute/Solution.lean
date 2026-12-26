import experiments.fattree.spec.exits.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Roots

/-!
# Every edge router reaches an external prefix (4 pods): the proof

A CB-graph of the network (`graph`): its verification conditions are in `VC.lean`, its roots
and edges in `Graph.lean`, its invariant and converged predicates in `Inv.lean`. The property
follows from the CB-graph's soundness (`SystemCBGraph.eventuallyStable`).
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

theorem cbEdges_ne : ∀ e ∈ cbEdges, e.src ≠ e.dst := by
  have h : cbEdges.all (fun e => decide (e.src ≠ e.dst)) = true := by native_decide
  intro e he
  simpa using List.all_eq_true.mp h e he

theorem inv_init (p : Prefix) (S : List Nat) (v : Fin network.size) : Inv p S v {} :=
  ⟨by simp [AllFwd, RouterState.routes, Every], fun r hr _ => by simp at hr⟩

/-- The CB-graph. -/
def graph (p : Prefix) (S : List Nat) (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hne : S ≠ []) :
    SystemCBGraph network.system (Announced network p S []) Idx ({} : RouterState) where
  Inv := Inv p S
  Q := Q p
  roots := cbRoots
  edges := cbEdges
  edge_ne := cbEdges_ne
  inv_empty := inv_init p S
  inv_update := inv_update hp hS hne
  root_update := root_update hp hS hne
  edge_update := edge_update hp hS hne

theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (_h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) := by
  refine (graph p S hp hS hne).eventuallyStable (fun v => inv_init p S v) targets ?_ _ ?_
  · intro f hf
    exact Connected.of_connected (List.all_eq_true.mp targets_connected f hf)
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have hmem : (i, Idx.has) ∈ targets := by
        simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          Prod.mk.injEq, and_true, exists_eq_right]
        simpa [IsEdge] using hi
      obtain ⟨r, hr, hrp⟩ := hQ _ hmem
      exact ⟨r, hr, hrp⟩
    · have g := (hY i).2 r (Or.inr (Or.inl hr.1)) hr.2
      exact ⟨g.ext, g.tenants⟩

end FatTree.Exits.K4
