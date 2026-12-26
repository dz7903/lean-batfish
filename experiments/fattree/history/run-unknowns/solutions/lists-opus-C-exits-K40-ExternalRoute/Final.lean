import experiments.fattree.runs.trial.Cb

/-! The CB-graph of the network and the requirement, given the links' conditions. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree Std.WP LeanBatfish.Smt
open LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] network snapshot

theorem mem_mkEdges_inv {inS : Nat → Bool} {e : Edge N.size Idx} (he : e ∈ mkEdges inS) :
    ∃ d : Fin N.size, ∃ l ∈ N.routers[d].bgpLinks, ∃ h : l.sender < N.size,
      edgeOk inS d.val l = true ∧ e = mkEdge d l h := by
  simp only [mkEdges, List.mem_flatMap, List.mem_filterMap] at he
  obtain ⟨d, _, l, hl, hh⟩ := he
  split at hh
  · rename_i h
    cases hh
    exact ⟨d, l, Array.mem_toList_iff.mp hl, h.1, h.2, rfl⟩
  · cases hh

theorem mem_mkRoots {r : Root N.size Idx} (hr : r ∈ mkRoots) :
    (r.own = [] ∧ r.concl = .conn) ∨ (isCoreB r.router.val = true ∧ r.own = [.conn] ∧ r.concl = .route) := by
  simp only [mkRoots, connRoots, coreRoots, List.mem_append, List.mem_map, List.mem_filter] at hr
  rcases hr with ⟨v, _, rfl⟩ | ⟨c, ⟨_, hc⟩, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hc, rfl, rfl⟩

/-- **The CB-graph.** -/
def G {p : Prefix} (hp : External p) {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ [])
    (hvc : TableOk) (hvc2 : TableOk2) : SystemCBGraph N.system (Announced N p S []) Idx {} where
  Inv v X := KeepsBlockP (blk p) (Pi S v.val) X
  Q := Q p
  roots := mkRoots
  edges := mkEdges (S.contains ·)
  edge_ne e he := by
    obtain ⟨d, l, _, h, hok, rfl⟩ := mem_mkEdges_inv he
    simp only [edgeOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    intro heq
    apply hok.1.1.2
    have := congrArg Fin.val heq
    simpa [mkEdge] using this
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := by
    obtain ⟨hnh, hin⟩ := adm_facts hx
    obtain ⟨st, hst, hup⟩ := update_ok N stepCheck_ok v Y x hnh
    show KeepsBlockP (blk p) (Pi S v.val) (N.system.update v Y x)
    rw [hup]
    exact step_keeps hp hvc hvc2 hst (states_keeps hY) hin
  root_update r hr Y x hx hY hown := by
    rcases mem_mkRoots hr with ⟨_, hc⟩ | ⟨hcore, hown', hc⟩
    · rw [hc]
      obtain ⟨hnh, _⟩ := adm_facts hx
      obtain ⟨st, hst, hup⟩ := update_ok N stepCheck_ok r.router Y x hnh
      show Q p r.router .conn (N.system.update r.router Y x)
      rw [hup]
      exact conn_after hst
    · rw [hc]
      exact core_update hp hvc hvc2 hcore hS hne Y x hx hY (hown .conn (by rw [hown']; simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨d, l, hl, h, hok, rfl⟩ := mem_mkEdges_inv he
    exact edge_update hp hvc hvc2 hl h hok Y x hx hY hsrc (hown .conn (by simp [mkEdge]))

/-- The edge routers, whose `route` predicates are the targets. -/
def targets : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun v => tierOf (configAt snapshot v.val).hostname == 0).map
    fun v => (v, .route)

theorem tier_edge {M : Network} {i : Fin M.size} {c : Nat} (h1 : M.routers[i].config = configAt snapshot c)
    (h2 : tier (configAt snapshot c).hostname = some (tierOf (configAt snapshot c).hostname))
    (h3 : IsEdge M i) : tierOf (configAt snapshot c).hostname = 0 := by
  unfold IsEdge hostOf at h3
  rw [h1, h2] at h3
  exact Option.some.inj h3

theorem connected_targets {inS : Nat → Bool} (hc : connCheck inS = true) :
    ∀ f ∈ targets, Connected mkRoots (mkEdges inS) f.1 f.2 := by
  intro f hf
  simp only [targets, List.mem_map, List.mem_filter, beq_iff_eq] at hf
  obtain ⟨v, ⟨_, hv⟩, rfl⟩ := hf
  simp only [connCheck, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hc
  rcases hc v (List.mem_finRange v) with h | h
  · exact absurd hv h
  · exact connected_of_reach2 h

theorem connCheck_S {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    connCheck (fun t => S.contains t) = true := by
  have hm : ∀ t ∈ S, t ∈ tenants := fun t ht => by
    have := hS t ht; simp only [tenants, List.mem_cons, List.not_mem_nil, or_false]; omega
  match S, hne, h2, hm with
  | [a], _, _, hm => exact (connCheck_ok a (hm a (by simp)) a (hm a (by simp))).1
  | [a, b], _, _, hm => exact (connCheck_ok a (hm a (by simp)) b (hm b (by simp))).2
  | _ :: _ :: _ :: _, _, h2, _ => simp at h2

/-- **Eventual stability from the CB-graph**, given the links' conditions. -/
theorem external_route_of (hvc : TableOk) (hvc2 : TableOk2) (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) := by
  refine (G hp hS hne hvc hvc2).eventuallyStable (fun _ => keepsBlockP_empty) targets
    (connected_targets (connCheck_S hS hne h2)) _ ?_
  intro Y hY hQ
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have ht := tier_edge (facts i).config (facts i).tierEq hi
    have hq := hQ (i, .route) (by
      simp only [targets, List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨i, ⟨List.mem_finRange i, ht⟩, rfl⟩)
    obtain ⟨m, hm, hmn, _⟩ := hq
    exact ⟨m, hm, hmn⟩
  · obtain ⟨hrb, hrn⟩ := hr
    have hP : Pi S i.val r := (Every.ofKeepsP (hY i)).2.2.1 r hrb (by simp [InBlock, blk, hrn])
    obtain ⟨⟨⟨_, _, a, ha, hext, _⟩, hten⟩, _⟩ := hP
    refine ⟨?_, fun t h1 h8 => ?_⟩
    · simp only [communitiesOf, ha, Option.map_some, Option.getD_some, cExt_eq]; exact hext
    · have htm : t ∈ tenants := by simp only [tenants, List.mem_cons, List.not_mem_nil, or_false]; omega
      obtain ⟨a', ha', hc⟩ := hten t htm
      rw [ha] at ha'; cases ha'
      simp only [communitiesOf, ha, Option.map_some, Option.getD_some, tenantTag_eq, hc,
        decide_eq_true_eq]

end FatTree.Exits.K40.Sol
