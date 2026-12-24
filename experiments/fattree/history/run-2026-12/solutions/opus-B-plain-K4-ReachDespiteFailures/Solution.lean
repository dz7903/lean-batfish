import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Steps

/-!
# RF for the fat tree with 4 pods under `plain`, by a converges-before graph

The CB-graph (`CB.graph`, a `SystemCBGraph`) is described in `Graph.lean`; its verification
conditions are proved in `Steps.lean`. Each edge router's predicate `route` ends two
link-disjoint chains of CB-edges (certificates found by `findChains`, checked by `chainsOk`), so
it stays connected whichever link fails, and `SystemCBGraph.eventuallyStable_chains` concludes.
-/

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

namespace CB

theorem edge_ne' : ∀ e ∈ edgesL, e.src ≠ e.dst := by
  intro e he h
  obtain ⟨l, hl, hls, -⟩ := mem_edgesL he
  exact ((shape e.dst).2.2.2.2.2.2.1 l hl).2.1 (by rw [hls, h])

/-- The CB-graph. -/
def graph : SystemCBGraph network.system (FatTree.Quiet network) Idx
    (show network.system.State from {}) where
  Inv := Inv
  Q := Q
  roots := rootsL
  edges := edgesL
  edge_ne := edge_ne'
  inv_empty := fun _ => keepsBlock_empty
  inv_update := inv_update'
  root_update := by
    intro r hr Y x hx hY hown
    simp only [rootsL, List.mem_append, List.mem_map, List.mem_singleton] at hr
    rcases hr with ⟨v, -, rfl⟩ | rfl
    · exact conn_update v Y x hx
    · exact origin_update Y x hx hY (hown .conn (by simp))
  edge_update := fun e he Y x hx hY hQ hown => edge_update e he Y x hx hY hQ hown

/-- The edge routers' predicates `route`. -/
def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter fun i => FatTree.tier (FatTree.hostOf network i) == some 0).map
    (·, Idx.route)

/-- Two link-disjoint chains for each target. -/
def cert (f : Fin network.size × Idx) : List Chain := findChains rootsL edgesL 2 f.1 f.2

theorem cert_ok' : targets.all (fun f => chainsOk rootsL edgesL 1 f.1 f.2 (cert f)) = true := by
  native_decide

theorem cert_ok : ∀ f ∈ targets, chainsOk graph.roots graph.edges 1 f.1 f.2 (cert f) = true :=
  List.all_eq_true.mp cert_ok'

theorem requirement (Y : Fin network.size → RouterState) (_ : ∀ v, graph.Inv v (Y v))
    (hT : ∀ f ∈ targets, graph.Q f.1 f.2 (Y f.1)) :
    ReachDespiteFailures.Requirement network Y := by
  intro i hi
  have := hT (i, .route) (List.mem_map.mpr ⟨i, List.mem_filter.mpr
    ⟨List.mem_finRange i, by simpa [FatTree.IsEdge] using hi⟩, rfl⟩)
  obtain ⟨⟨r, hr, hrn, -⟩, -⟩ := this
  exact ⟨r, hr, hrn⟩

theorem failed_links (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) :
    ∀ x ∈ FatTree.bothWays network F, x.1 ≠ x.2 ∧ ∃ y ∈ F, sameLink x y = true := by
  intro x hx
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hx
  obtain ⟨⟨a, b⟩, hab, hx⟩ := hx
  have hne : a ≠ b := by
    obtain ⟨l, hl, hlb⟩ := hF (a, b) hab
    intro h
    exact ((shape a).2.2.2.2.2.2.1 l hl).2.1 (by rw [hlb, h])
  rcases hx with rfl | rfl
  · exact ⟨hne, (a, b), hab, by simp [sameLink]⟩
  · exact ⟨Ne.symm hne, (a, b), hab, by simp [sameLink]⟩

end CB

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  CB.graph.eventuallyStable_chains (X := network.init) (fun _ => keepsBlock_empty) CB.targets 1
    CB.cert CB.cert_ok _ CB.requirement (bothWays network F) F hk (CB.failed_links F hF)

end FatTree.Plain.K4
