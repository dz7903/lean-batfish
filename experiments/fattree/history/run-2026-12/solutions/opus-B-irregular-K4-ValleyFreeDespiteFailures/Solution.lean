import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Edges

/-!
# VF for the fat tree with 4 pods, policy `irregular`, by a converges-before graph

The CB-graph (`graph`): every router's routes for the destination and for the links are among
computed closures (the invariant, `Inv`); every router resolves its neighbors' addresses
(`conn`, CB-roots); `edge0_0` has its server subnet in its main RIB (`connD`, a CB-root) and
then selects its own route (`sel`, a CB-root); a router selects a route for the destination once
a neighbor does whose every possible route it accepts (`sel`, CB-edges). Every edge router ends
two link-disjoint chains, so one failed link leaves it connected (`eventuallyStable_chains`).
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph Trial

namespace Trial

theorem mem_roots {r : Root network.size Idx} (hr : r ∈ roots) :
    (r.own = [] ∧ r.concl = .conn) ∨ (r.router.val = origin ∧ r.own = [] ∧ r.concl = .connD) ∨
      (r.router.val = origin ∧ r.own = [.connD] ∧ r.concl = .sel) := by
  unfold roots at hr
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_flatMap,
    List.mem_filter, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨v, rfl⟩ | ⟨v, hv, rfl | rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨hv, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨hv, rfl, rfl⟩)

/-- The CB-graph. -/
def graph : SystemCBGraph network.system (FatTree.Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨u, v, huv, rfl⟩ := mem_edges he
    obtain ⟨_, l, hl, hlu, _⟩ := edgeOk_spec huv
    have : ∀ v : Fin network.size, ∀ l ∈ network.routers[v].bgpLinks, l.sender ≠ v.val := by
      native_decide
    intro h
    exact this v l hl (hlu.trans (congrArg Fin.val h))
  inv_empty := inv_empty
  inv_update := inv_update
  root_update r hr Y x hx hY hown := by
    unfold FatTree.Quiet at hx
    subst hx
    rcases mem_roots hr with ⟨_, hc⟩ | ⟨hv, _, hc⟩ | ⟨hv, ho, hc⟩
    · rw [hc]; exact root_conn hY r.router
    · rw [hc]; exact root_connD hY r.router hv
    · rw [hc]; exact root_sel hY r.router hv (hown .connD (by simp [ho]))
  edge_update e he Y x hx hY hsrc hown := by
    unfold FatTree.Quiet at hx
    subst hx
    obtain ⟨u, v, huv, rfl⟩ := mem_edges he
    exact edge_sel hY huv hsrc (hown .conn (by simp))

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : FatTree.UpThenDown l := by
  unfold upThenDownB at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hk.1, hk.2⟩

theorem valleyFree_of {i : Fin network.size} {r : Route} (h : vfB i r = true) :
    FatTree.ValleyFree network i r := by
  unfold vfB at h
  split at h
  · rename_i l hl; exact ⟨l, hl, upThenDown_of h⟩
  · cases h

theorem f_vf : ∀ i : Fin network.size, ∀ r ∈ UD i.val, blockD r.network = true → vfB i r = true := by
  native_decide

theorem f_targets : ∀ i : Fin network.size, FatTree.IsEdge network i → (i, Idx.sel) ∈ targets := by
  intro i hi
  have : ∀ i : Fin network.size, isEdgeB i = true → (i, Idx.sel) ∈ targets := by native_decide
  exact this i (by simp [isEdgeB, FatTree.IsEdge] at hi ⊢; exact hi)

theorem f_chains : ∀ f ∈ targets, chainsOk roots edges 1 f.1 f.2 (cert f) = true := by
  have : chainsAll = true := by native_decide
  exact List.all_eq_true.mp this

theorem requirement (Y : Fin network.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) : ValleyFreeDespiteFailures.Requirement network Y := by
  refine ⟨fun i hi => ?_, fun i r ⟨hr, hrn⟩ => ?_⟩
  · obtain ⟨r, hr, hrn, _⟩ := hQ (i, .sel) (f_targets i hi)
    exact ⟨r, hr, hrn⟩
  · have hb : blockD r.network = true := blockD_iff.mpr hrn
    exact valleyFree_of (f_vf i r (memD_best (hY i) hr hb) hb)

end Trial

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  have hself : ∀ v : Fin network.size, ∀ l ∈ network.routers[v].bgpLinks, l.sender ≠ v.val := by
    native_decide
  refine graph.eventuallyStable_chains (fun v => inv_empty v) targets 1 cert f_chains _
    (fun Y hY hQ => requirement Y hY hQ) (bothWays network F) F hk ?_
  intro x hx
  unfold bothWays at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨l, hl, hlj⟩ := hF (i, j) hij
  have hne : i ≠ j := fun h => hself i l hl (by rw [hlj, h])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end FatTree.Irregular.K4
