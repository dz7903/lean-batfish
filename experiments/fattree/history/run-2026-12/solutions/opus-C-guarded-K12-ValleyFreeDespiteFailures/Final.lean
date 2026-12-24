import experiments.fattree.runs.trial.CB

/-!
# The CB-graph of the network, and the requirement from it

`G` assembles the CB-graph (`SystemCBGraph`) from the conditions of `CB.lean`, given the
solver's conditions of the links (`hvc`). `requirement` concludes with
`SystemCBGraph.eventuallyStable_chains`: every target (the `best` predicate of every edge
router) ends six link-disjoint chains, so it stays connected whichever five links fail.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory
open LeanBatfish.Theory.IndexedCBGraph

set_option maxRecDepth 100000

theorem graph_parts :
    (∀ f ∈ targets, chainsOk roots edges 5 f.1 f.2 (certN network originIdx f) = true) ∧
    ∀ e ∈ edges, e.src ≠ e.dst := by
  have h := graphOk_eq
  unfold graphOk graphOkN at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1, h.2⟩

theorem roots_mem {r : Root network.size Idx} (hr : r ∈ roots) :
    (∃ v, r = { router := v, concl := .conn }) ∨
      r = { router := originIdx, own := [.conn], concl := .best } := by
  simp only [roots, rootsN, List.mem_append, List.mem_map, List.mem_singleton] at hr
  rcases hr with ⟨v, _, rfl⟩ | rfl
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr rfl

/-- **The CB-graph.** -/
def G (hvc : ∀ l ∈ T.links, T.Vc l) :
    SystemCBGraph network.system (FatTree.Quiet network) Idx {} where
  Inv v x := KeepsBlockP block (P v.val) x
  Q := Q
  roots := roots
  edges := edges
  edge_ne := graph_parts.2
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update hvc v Y x hx hY
  root_update r hr Y x hx _ hown := by
    rcases roots_mem hr with ⟨v, rfl⟩ | rfl
    · exact conn_update v Y x hx
    · exact origin_update Y x hx (hown .conn (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, l, hl, h, hd, rfl⟩ := edges_mem he
    exact edge_update hvc v l hl h hd Y x hx hY hsrc (hown .conn (by simp))

/-- The requirement follows from the invariants and the targets. -/
theorem requirement_of (Y : Fin network.size → RouterState)
    (hY : ∀ v : Fin network.size, KeepsBlockP block (P v.val) (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) :
    ValleyFreeDespiteFailures.Requirement network Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have hmem : (i, Idx.best) ∈ targets := by
      simp only [targets, targetsN, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        beq_iff_eq, Prod.mk.injEq, and_true]
      exact ⟨i, hi, rfl⟩
    obtain ⟨b, hb, hbn, _⟩ := hQ _ hmem
    exact ⟨b, hb, hbn⟩
  · exact valleyFree_of_iface allStrsOk_eq i (best_iface (hY i) hr.1 hr.2)

/-- The failed links, both ways, are among `F`, between distinct routers. -/
theorem failed_links {F : List (Fin network.size × Fin network.size)}
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) :
    ∀ x ∈ FatTree.bothWays network F, x.1 ≠ x.2 ∧ ∃ y ∈ F, sameLink x y = true := by
  intro x hx
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  obtain ⟨l, hl, hs⟩ := hF _ hij
  have hne : i ≠ j := by
    intro he
    obtain ⟨hidx, hok⟩ := router_facts i
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h13, _, _⟩ := routerOk_parts hok
    exact (h13 l hl).2.2.1 (by rw [hidx, hs, he])
  rcases hx with rfl | rfl
  · exact ⟨hne, ⟨i, j⟩, hij, by simp [sameLink]⟩
  · exact ⟨fun h => hne h.symm, ⟨i, j⟩, hij, by simp [sameLink]⟩

/-- **The property**, from the CB-graph, for any five failed links. -/
theorem requirement (hvc : ∀ l ∈ T.links, T.Vc l)
    (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (FatTree.bothWays network F) (FatTree.Quiet network)
      network.init (ValleyFreeDespiteFailures.Requirement network) :=
  (G hvc).eventuallyStable_chains (X := network.init) (fun _ => keepsBlockP_empty) targets 5
    (certN network originIdx) graph_parts.1 _
    (fun Y hY hQ => requirement_of Y hY hQ) (FatTree.bothWays network F) F hk (failed_links hF)

end FatTree.Guarded.K12.Trial
