import experiments.fattree.runs.trial.Conn

/-!
# The CB-graph and the conclusion, given the solver's conditions (`LinksOk`, `WanOk`)
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

/-- **The CB-graph** of the network, for the prefix `p`, the tenants `S` and the cores `W` whose
announcement may be missing. -/
def cbGraph (hL : LinksOk) (hW : WanOk) {p : Prefix} (hp : FatTree.External p) {S : List Nat}
    (hne : S ≠ []) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (W : List (Fin network.size)) :
    SystemCBGraph network.system (FatTree.Announced network p S W) Idx ({} : RouterState) where
  Inv := Inv p (fun t => decide (t ∈ S))
  Q := Qof p
  roots := rootsOf W
  edges := edgesOf S
  edge_ne := by
    intro e he
    simp only [edgesOf, List.mem_flatMap, List.mem_filterMap] at he
    obtain ⟨v, _, l, hl, hsome⟩ := he
    split at hsome
    · split at hsome
      · cases hsome
        intro h
        have := of_allR links_ok v
        simp only [Array.all_eq_true', Bool.and_eq_true, bne_iff_ne, ne_eq] at this
        exact (this l (Array.mem_toList_iff.mp hl)).1.1.1.2 (congrArg Fin.val h)
      · cases hsome
    · cases hsome
  inv_empty := fun _ => ⟨keepsBlockP_empty, fun y hy => by simp [RouterState.routes] at hy⟩
  inv_update := fun v Y x hx hY => inv_update hL hW hp hne hS v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    simp only [rootsOf, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr
    rcases hr with ⟨v, rfl⟩ | ⟨c, ⟨hc, hcW⟩, rfl⟩
    · exact root_base hL hW hp hne hS v Y x hx hY
    · exact root_route hL hW hp hne hS c hc (by simpa using hcW) Y x hx hY (hown .base (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    simp only [edgesOf, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨v, l, hl, hsome⟩ := he
    split at hsome
    · rename_i hs
      split at hsome
      · rename_i hdo
        cases hsome
        simp only [Bool.and_eq_true] at hdo
        exact edge_route hL hW hp hne hS ⟨l.sender, hs⟩ v (Array.mem_toList_iff.mp hl) rfl hdo.1 hdo.2
          Y x hx hY hsrc (hown .base (by simp))
      · cases hsome
    · cases hsome

theorem ext_eq : FatTree.externalTag = .standard 4260036609 := by decide

/-- **The theorem, given the solver's conditions.** -/
theorem final (hL : LinksOk) (hW : WanOk) (p : Prefix) (hp : FatTree.External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 3) :
    network.system.EventuallyStableExcept (FatTree.bothWays network F) (FatTree.Announced network p S W)
      network.init (FatTree.External.Requirement network p S) := by
  let G := cbGraph hL hW hp hne hS W
  let targets : List (Fin network.size × Idx) :=
    ((List.finRange network.size).filter fun e => role e.val == 0).map fun e => (e, Idx.route)
  refine G.eventuallyStableExcept (X := network.init)
    (fun _ => ⟨keepsBlockP_empty, fun y hy => by simp [Network.init, RouterState.routes] at hy⟩)
    (FatTree.bothWays network F) targets ?_ _ ?_
  · intro f hf
    simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hf
    obtain ⟨e, he, rfl⟩ := hf
    exact conn hS hne h2 hF hk e he
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have hrole : role i.val = 0 := by
        have := of_allR tier_ok i
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        have h1 := this.1
        have hi' : (FatTree.tier network.routers[i].config.hostname == some 0) = true := by
          simpa [FatTree.IsEdge, FatTree.hostOf] using hi
        rw [hi'] at h1
        exact role0.mpr (by simpa using h1.symm)
      obtain ⟨r, hr, hrp, _⟩ := hQ (i, Idx.route) (by
        simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
        exact ⟨i, hrole, rfl⟩)
      exact ⟨r, hr, hrp⟩
    · obtain ⟨hr, hrp⟩ := hr
      have hI : Intf (fun t => decide (t ∈ S)) i.val r :=
        (Every.ofKeepsP (hY i).1).2.2.1 r hr (by simp [hrp])
      obtain ⟨_, _, a, ha, hq, hten⟩ := hI
      have hcom : FatTree.communitiesOf r = a.communities := by simp [FatTree.communitiesOf, ha]
      refine ⟨?_, fun t h1 h8 => ?_⟩
      · rw [hcom, ext_eq]
        by_cases h200 : i.val < 200
        · simp only [h200, ↓reduceIte] at hq; exact hq.1.1
        · by_cases h300 : i.val < 300
          · simp only [h200, h300, ↓reduceIte] at hq; exact hq.1.1
          · simp only [h200, h300, ↓reduceIte] at hq; exact hq.1
      · rw [hcom, cTen_eq t h1 h8, tenL_bit hten h1 h8]
        simp

end FatTree.Exits.K20.Trial
