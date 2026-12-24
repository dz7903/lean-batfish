import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.CB

/-!
# R. Every router reaches the destination (12 pods, policy `guarded`)

The proof is a converges-before graph (`SystemCBGraph`) of the network:

* the invariant (`Proof.Inv`): every router keeps the destination's routes within the interface
  of its role (`Proof.iface`, predicates on AS-path renderings and communities), through
  `KeepsBlockP`; every link's condition is proved by the SMT solver (`link_classes`, in
  `Links.lean`), and `edge0_0`'s origination by `route_vc` (`Origin.lean`);
* the CB-roots: every router gets its connected routes (*conn*), and `edge0_0` originates the
  destination once it has them;
* the CB-edges: over the links `edge0_0 → aggr0_*`, `aggr0_* → core*`, `core* → aggr*`,
  `aggr* → edge*` (where the solver proves that the link delivers a route), a router selects a
  route for the destination once its neighbor does and it has its connected routes (*sel*).

Every router's *sel* is connected to the roots (checked on the graph by `native_decide`), and
*sel* is the requirement: the router selects a BGP route for the destination.
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

namespace Proof

open LeanBatfish.Theory IndexedCBGraph

attribute [local irreducible] FatTree.Guarded.K12.network FatTree.Guarded.K12.snapshot

/-- The CB-roots: every router's connected routes, and `edge0_0`'s origination. -/
def roots : List (Root network.size Bool) :=
  (List.finRange network.size).map (fun v => { router := v, concl := false }) ++
    [{ router := e00F, own := [false], concl := true }]

/-- The CB-edge over a link of router `v`, where the table asks the link to deliver. -/
def edgesOf (v : Fin network.size) (l : BgpLink) : List (Edge network.size Bool) :=
  if h : l.sender < network.size then
    if delivers (roleOf l.sender) (roleOf v) then
      [{ src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true }]
    else []
  else []

def edges : List (Edge network.size Bool) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.flatMap (edgesOf v)

theorem mem_edges {e : Edge network.size Bool} (he : e ∈ edges) :
    ∃ v : Fin network.size, ∃ l ∈ network.routers[v].bgpLinks, ∃ h : l.sender < network.size,
      delivers (roleOf l.sender) (roleOf v) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true } := by
  simp only [edges, List.mem_flatMap, Array.mem_toList_iff] at he
  obtain ⟨v, -, l, hl, he⟩ := he
  unfold edgesOf at he
  split at he
  · rename_i h
    split at he
    · rename_i hd
      simp only [List.mem_singleton] at he
      exact ⟨v, l, hl, h, hd, he⟩
    · simp at he
  · simp at he

/-- **The CB-graph.** -/
def G : SystemCBGraph network.system (Quiet network) Bool {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := by
    intro e he
    obtain ⟨v, l, hl, h, -, rfl⟩ := mem_edges he
    intro heq
    exact (link_facts v hl).2.1 (congrArg Fin.val heq)
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := by
    intro v Y x hx hY
    subst hx
    obtain ⟨st, hst, heq⟩ := update_eq v Y
    rw [heq]
    exact step_keeps v hY hst
  root_update := by
    intro r hr Y x hx hY hown
    subst hx
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact conn_root v Y
    · exact sel_root Y hY (hown false (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    subst hx
    obtain ⟨v, l, hl, h, hd, rfl⟩ := mem_edges he
    exact sel_edge v hl h hd hY hsrc (hown false (by simp))

/-- The predicates the requirement needs: every router's *sel*. -/
def targets : List (Fin network.size × Bool) := (List.finRange network.size).map fun v => (v, true)

/-- Every router's *sel* is derived from the roots along the edges in 8 rounds. -/
theorem targets_closed :
    targets.all (fun f => decide (f ∈ closure roots edges 8)) = true := by
  native_decide

theorem targets_connected : ∀ f ∈ targets, Connected G.roots G.edges f.1 f.2 := by
  intro f hf
  have h := targets_closed
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact connected_of_mem_closure (h f hf)

end Proof

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  refine Proof.G.eventuallyStable (fun _ => keepsBlockP_empty) Proof.targets
    Proof.targets_connected _ ?_
  intro Y _ hQ i
  obtain ⟨y, hy, hyn, -⟩ := hQ (i, true) (by simp [Proof.targets])
  exact ⟨y, hy, hyn⟩

end FatTree.Guarded.K12
