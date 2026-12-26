import experiments.fattree.runs.trial.Steps

/-!
# Every edge router reaches the WAN's prefix (4 pods)

The proof is a converges-before graph of the network (`SystemCBGraph`), concluded by
`SystemCBGraph.eventuallyStable`:

* **invariant**: each router keeps the announced prefix `p` within its interface (`KeepsBlockP`
  with the predicates of `Defs`; the links' conditions are the solver's, `Links` and `Wan`);
* **converged predicates**, two per router: `false`, its next hops resolve (`Qc`); `true`, it has
  an active best route for `p` (`Qb`);
* **CB-roots**: `Qc` at every router; `Qb` at each core, given its own `Qc` (the WAN announces
  `p` there);
* **CB-edges**: `Qb` from a core to an aggregation router over the links open to every tenant,
  and from an aggregation router to an edge router, given the receiver's own `Qc` (each
  delivery proved by the solver).

The edge routers' `Qb` are connected (checked by computation), and with the invariant they give
the requirement.
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- Router `k`. -/
def fin (k : Nat) (h : k < 20 := by decide) : Fin network.size := ⟨k, size_eq ▸ h⟩

def connRoots : List (Root network.size Bool) :=
  (List.finRange network.size).map fun v => { router := v, concl := false }

def coreRoots : List (Root network.size Bool) :=
  ((List.finRange network.size).filter fun v => decide (8 ≤ v.val ∧ v.val < 12)).map
    fun v => { router := v, own := [false], concl := true }

def edgeList : List (Edge network.size Bool) := [
  { src := fin 9, prem := true, dst := fin 0, own := [false], concl := true },
  { src := fin 8, prem := true, dst := fin 0, own := [false], concl := true },
  { src := fin 10, prem := true, dst := fin 1, own := [false], concl := true },
  { src := fin 8, prem := true, dst := fin 2, own := [false], concl := true },
  { src := fin 10, prem := true, dst := fin 3, own := [false], concl := true },
  { src := fin 11, prem := true, dst := fin 3, own := [false], concl := true },
  { src := fin 8, prem := true, dst := fin 4, own := [false], concl := true },
  { src := fin 11, prem := true, dst := fin 5, own := [false], concl := true },
  { src := fin 10, prem := true, dst := fin 5, own := [false], concl := true },
  { src := fin 9, prem := true, dst := fin 6, own := [false], concl := true },
  { src := fin 8, prem := true, dst := fin 6, own := [false], concl := true },
  { src := fin 11, prem := true, dst := fin 7, own := [false], concl := true },
  { src := fin 10, prem := true, dst := fin 7, own := [false], concl := true },
  { src := fin 0, prem := true, dst := fin 12, own := [false], concl := true },
  { src := fin 1, prem := true, dst := fin 12, own := [false], concl := true },
  { src := fin 1, prem := true, dst := fin 13, own := [false], concl := true },
  { src := fin 0, prem := true, dst := fin 13, own := [false], concl := true },
  { src := fin 3, prem := true, dst := fin 14, own := [false], concl := true },
  { src := fin 2, prem := true, dst := fin 14, own := [false], concl := true },
  { src := fin 3, prem := true, dst := fin 15, own := [false], concl := true },
  { src := fin 2, prem := true, dst := fin 15, own := [false], concl := true },
  { src := fin 4, prem := true, dst := fin 16, own := [false], concl := true },
  { src := fin 5, prem := true, dst := fin 16, own := [false], concl := true },
  { src := fin 4, prem := true, dst := fin 17, own := [false], concl := true },
  { src := fin 5, prem := true, dst := fin 17, own := [false], concl := true },
  { src := fin 7, prem := true, dst := fin 18, own := [false], concl := true },
  { src := fin 6, prem := true, dst := fin 18, own := [false], concl := true },
  { src := fin 7, prem := true, dst := fin 19, own := [false], concl := true },
  { src := fin 6, prem := true, dst := fin 19, own := [false], concl := true }]

def targets : List (Fin network.size × Bool) :=
  ((List.finRange network.size).filter fun v => decide (12 ≤ v.val)).map fun v => (v, true)

theorem cores_tier : ∀ i : Fin network.size, 8 ≤ i.val ∧ i.val < 12 → tier (hostOf network i) = some 2 := by
  native_decide

theorem edge_ne : ∀ e ∈ edgeList, e.src ≠ e.dst := by native_decide

theorem targets_connected : targets.all (fun f => connected (connRoots ++ coreRoots) edgeList f.1 f.2) = true := by
  native_decide

/-- The converged predicates. -/
def Qp (p : Prefix) (v : Fin network.size) (i : Bool) (X : RouterState) : Prop :=
  if i then Qb p X else Qc v.val X

set_option maxHeartbeats 0 in
/-- The CB-graph of the network. -/
def graph (p : Prefix) (S : List Nat) (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) :
    SystemCBGraph network.system (Announced network p S []) Bool {} where
  Inv := InvP p S
  Q := Qp p
  roots := connRoots ++ coreRoots
  edges := edgeList
  edge_ne := edge_ne
  inv_empty _ := keepsBlockP_empty
  inv_update := inv_update hp hS hne
  root_update := by
    intro r hr Y x hadm hY hown
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact conn_update v Y x hadm
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      have hc : 8 ≤ v.val ∧ v.val < 12 := by simpa using (List.mem_filter.mp hv).2
      exact core_update hp hS hne v hc (cores_tier v hc) Y x hadm hY (hown false (by simp))
  edge_update := by
    intro e he Y x hadm hY hprem hown
    simp only [edgeList, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact edge_gen hp hS hne (fin 0) (fin 9) 2 (by native_decide) (by native_decide) ⟨1681915906⟩
        (by native_decide) (fun r hr => deliver_0_2 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 0) (fin 8) 3 (by native_decide) (by native_decide) ⟨1681915904⟩
        (by native_decide) (fun r hr => deliver_0_3 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 1) (fin 10) 2 (by native_decide) (by native_decide) ⟨1681915908⟩
        (by native_decide) (fun r hr => deliver_1_2 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 2) (fin 8) 3 (by native_decide) (by native_decide) ⟨1681915912⟩
        (by native_decide) (fun r hr => deliver_2_3 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 3) (fin 10) 1 (by native_decide) (by native_decide) ⟨1681915916⟩
        (by native_decide) (fun r hr => deliver_3_1 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 3) (fin 11) 2 (by native_decide) (by native_decide) ⟨1681915918⟩
        (by native_decide) (fun r hr => deliver_3_2 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 4) (fin 8) 0 (by native_decide) (by native_decide) ⟨1681915920⟩
        (by native_decide) (fun r hr => deliver_4_0 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 5) (fin 11) 0 (by native_decide) (by native_decide) ⟨1681915926⟩
        (by native_decide) (fun r hr => deliver_5_0 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 5) (fin 10) 2 (by native_decide) (by native_decide) ⟨1681915924⟩
        (by native_decide) (fun r hr => deliver_5_2 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 6) (fin 9) 2 (by native_decide) (by native_decide) ⟨1681915930⟩
        (by native_decide) (fun r hr => deliver_6_2 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 6) (fin 8) 3 (by native_decide) (by native_decide) ⟨1681915928⟩
        (by native_decide) (fun r hr => deliver_6_3 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 7) (fin 11) 0 (by native_decide) (by native_decide) ⟨1681915934⟩
        (by native_decide) (fun r hr => deliver_7_0 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 7) (fin 10) 1 (by native_decide) (by native_decide) ⟨1681915932⟩
        (by native_decide) (fun r hr => deliver_7_1 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 12) (fin 0) 0 (by native_decide) (by native_decide) ⟨1681915936⟩
        (by native_decide) (fun r hr => deliver_12_0 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 12) (fin 1) 1 (by native_decide) (by native_decide) ⟨1681915940⟩
        (by native_decide) (fun r hr => deliver_12_1 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 13) (fin 1) 0 (by native_decide) (by native_decide) ⟨1681915942⟩
        (by native_decide) (fun r hr => deliver_13_0 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 13) (fin 0) 1 (by native_decide) (by native_decide) ⟨1681915938⟩
        (by native_decide) (fun r hr => deliver_13_1 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 14) (fin 3) 0 (by native_decide) (by native_decide) ⟨1681915948⟩
        (by native_decide) (fun r hr => deliver_14_0 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 14) (fin 2) 1 (by native_decide) (by native_decide) ⟨1681915944⟩
        (by native_decide) (fun r hr => deliver_14_1 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 15) (fin 3) 0 (by native_decide) (by native_decide) ⟨1681915950⟩
        (by native_decide) (fun r hr => deliver_15_0 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 15) (fin 2) 1 (by native_decide) (by native_decide) ⟨1681915946⟩
        (by native_decide) (fun r hr => deliver_15_1 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 16) (fin 4) 0 (by native_decide) (by native_decide) ⟨1681915952⟩
        (by native_decide) (fun r hr => deliver_16_0 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 16) (fin 5) 1 (by native_decide) (by native_decide) ⟨1681915956⟩
        (by native_decide) (fun r hr => deliver_16_1 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 17) (fin 4) 0 (by native_decide) (by native_decide) ⟨1681915954⟩
        (by native_decide) (fun r hr => deliver_17_0 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 17) (fin 5) 1 (by native_decide) (by native_decide) ⟨1681915958⟩
        (by native_decide) (fun r hr => deliver_17_1 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 18) (fin 7) 0 (by native_decide) (by native_decide) ⟨1681915964⟩
        (by native_decide) (fun r hr => deliver_18_0 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 18) (fin 6) 1 (by native_decide) (by native_decide) ⟨1681915960⟩
        (by native_decide) (fun r hr => deliver_18_1 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 19) (fin 7) 0 (by native_decide) (by native_decide) ⟨1681915966⟩
        (by native_decide) (fun r hr => deliver_19_0 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))
    · exact edge_gen hp hS hne (fin 19) (fin 6) 1 (by native_decide) (by native_decide) ⟨1681915962⟩
        (by native_decide) (fun r hr => deliver_19_1 _ _ _ _ _ _ _ _ r hr) Y x hadm hY hprem (hown false (by simp))

end FatTree.Exits.K4.Trial

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph Trial

theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) := by
  refine (graph p S hp hS hne).eventuallyStable (X := network.init) (fun _ => keepsBlockP_empty)
    targets ?_ _ ?_
  · intro f hf
    exact Connected.of_connected (List.all_eq_true.mp targets_connected f hf)
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have h12 := edges_tier i hi
      have hmem : (i, true) ∈ targets := by
        simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Prod.mk.injEq, and_true]
        exact ⟨i, h12, rfl⟩
      obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
      exact ⟨r, hr, hrn⟩
    · obtain ⟨hr, hrn⟩ := hr
      have hP : Pi S i.val r := (Every.ofKeepsP (hY i)).2.2.1 r hr (by simp [InBlock, blk, hrn])
      exact tier_requirement hP

end FatTree.Exits.K4
