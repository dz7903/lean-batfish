import Crush.Frontend.Tactic
import experiments.fattree.spec.exits.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Cands
import experiments.fattree.runs.trial.Graph

/-!
# Every edge router reaches an external prefix despite failures (4 pods)

The proof is a CB-graph of the network (`Sol.cbg`, a `SystemCBGraph`):

* the invariant `Sol.Inv`: the routes each router holds for the prefix satisfy its symbolic
  interface (`KeepsBlockP` with `Sol.PS`: attributes, communities, AS-path facts, tenants);
  updates keep it by the link conditions the solver proves (`Sol.linksVc`, `Sol.wan_keeps*`);
* the converged predicates `Sol.Q`: `conn` (next hops resolve) and `sel` (an active best route
  for the prefix); roots at every router (`conn`) and at the cores outside `W` (`sel`), edges
  down the links open to the tenants (`sel`), whose delivery the solver proves;
* eventual stability from `SystemCBGraph.eventuallyStable_chains`: two link-disjoint chains to
  every edge router's `sel` when no announcement is missing (one failed link), one chain when
  one is (no failed link), certificates checked by computation (`Sol.chains_noW`,
  `Sol.chains_oneW`).
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Sol

/-- Links never go from a router to itself. -/
theorem Sol.link_ne {i j : Fin network.size} (h : Link network i j) : i ≠ j := by
  obtain ⟨l, hl, hs⟩ := h
  intro hij
  subst hij
  have := ((shape_of i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl).2.1
  rw [index_eq] at this
  exact this hs

theorem Sol.open_of {S : List Nat} {u v : Nat}
    (h : openB (decide (2 ∈ S)) (decide (7 ∈ S)) u v = true) : ∀ t ∈ closed u v, t ∉ S := by
  intro t ht
  simp only [openB, List.all_eq_true] at h
  have := h t ht
  have ht27 : t = 2 ∨ t = 7 := by
    simp only [closed] at ht; split at ht <;> (try split at ht) <;> simp at ht <;> omega
  rcases ht27 with rfl | rfl <;> simpa using this

/-- **The CB-graph.** -/
def Sol.cbg (p : Prefix) (hp : External p) (S : List Nat) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hne : S ≠ []) (W : List (Fin network.size)) :
    SystemCBGraph network.system (Announced network p S W) Nat ({} : RouterState) where
  Inv := Inv p S
  Q := Q p
  roots := rootsG W
  edges := edgesG (decide (2 ∈ S)) (decide (7 ∈ S))
  edge_ne := by
    intro e he
    simp only [edgesG, List.mem_flatMap, List.mem_filterMap] at he
    obtain ⟨v, _, l, hl, he⟩ := he
    split at he
    · split at he
      · simp only [Option.some.injEq] at he
        subst he
        intro h
        have := ((shape_of v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l (Array.mem_toList_iff.mp hl)).2.1
        rw [index_eq] at this
        exact this (congrArg Fin.val h)
      · cases he
    · cases he
  inv_empty := fun _ => ⟨keepsBlockP_empty, allFwd_empty⟩
  inv_update := fun v Y x hadm hY => inv_update hp S W v Y x hadm hY
  root_update := by
    intro r hr Y x hadm hY hown
    simp only [rootsG, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true', List.contains_eq_any_beq] at hr
    rcases hr with ⟨v, _, rfl⟩ | ⟨v, ⟨_, htier, hW⟩, rfl⟩
    · exact conn_update hp S W v Y x hadm hY
    · have hW' : v ∉ W := by
        intro hv
        simp only [List.any_eq_false, beq_iff_eq] at hW
        exact hW v hv rfl
      have h8 : 8 ≤ v.val := by simp only [tierOf] at htier; split at htier <;> (try split at htier) <;> omega
      have h11 : v.val ≤ 11 := by simp only [tierOf] at htier; split at htier <;> (try split at htier) <;> omega
      exact sel_update hp S W v Y x hadm hY
        (core_cand hp hS hne v h8 h11 hW' Y x hadm (hown 0 (by simp)))
  edge_update := by
    intro e he Y x hadm hY hprem hown
    simp only [edgesG, List.mem_flatMap, List.mem_filterMap] at he
    obtain ⟨v, _, l, hl, he⟩ := he
    split at he
    · rename_i hlt
      split at he
      · rename_i hcond
        simp only [Option.some.injEq] at he
        subst he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact sel_update hp S W v Y x hadm hY
          (edge_cand v (Array.mem_toList_iff.mp hl) hlt hcond.1 (open_of hcond.2) Y x hY hprem
            (hown 0 (by simp)))
      · cases he
    · cases he

theorem external_route_despite_failures (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) := by
  have hX : ∀ v, (Sol.cbg p hp S hS hne W).Inv v (network.init v) :=
    fun _ => ⟨keepsBlockP_empty, allFwd_empty⟩
  have hφ : ∀ Y : network.system.States, (∀ v, (Sol.cbg p hp S hS hne W).Inv v (Y v)) →
      (∀ f ∈ targets, (Sol.cbg p hp S hS hne W).Q f.1 f.2 (Y f.1)) →
      External.Requirement network p S Y := by
    intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have h0 := edges_are_edges i hi
      have := hQ (i, 1) (by simp [targets, h0])
      simp only [Sol.cbg, Q, if_neg (show (1 : Nat) ≠ 0 by decide)] at this
      obtain ⟨b, hb, hbn, _⟩ := this
      exact ⟨b, hb, hbn⟩
    · obtain ⟨hr, hrn⟩ := hr
      have hP : PS S i.val r := (Every.ofKeepsP (hY i).1).2.2.1 r hr (show block p r.network = true by simp [block, hrn])
      refine ⟨hP.1.1.2.2.1, fun t h1 h8 => ?_⟩
      have := hP.2 t (by simp; omega)
      rw [this]
      simp
  cases W with
  | nil =>
    exact (Sol.cbg p hp S hS hne []).eventuallyStable_chains hX targets 1
      (cert [] (decide (2 ∈ S)) (decide (7 ∈ S)) 1) (chains_noW _ _) _ hφ (bothWays network F) F
      (by simpa using hk) (by
        intro x hx
        simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
        obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
        have hne' := Sol.link_ne (hF _ hij)
        rcases hx with rfl | rfl
        · exact ⟨hne', (i, j), hij, by simp [IndexedCBGraph.sameLink]⟩
        · exact ⟨Ne.symm hne', (i, j), hij, by simp [IndexedCBGraph.sameLink]⟩)
  | cons w W' =>
    have hF0 : F = [] := by
      cases F with
      | nil => rfl
      | cons _ _ => simp at hk; omega
    have hW0 : W' = [] := by
      cases W' with
      | nil => rfl
      | cons _ _ => simp at hk; omega
    subst hF0 hW0
    exact (Sol.cbg p hp S hS hne [w]).eventuallyStable_chains hX targets 0
      (cert [w] (decide (2 ∈ S)) (decide (7 ∈ S)) 0) (chains_oneW w _ _) _ hφ (bothWays network [])
      [] (Nat.le_refl _) (by simp [bothWays])

end FatTree.Exits.K4
