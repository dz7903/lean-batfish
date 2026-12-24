import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Main

/-!
# R. Every router reaches the destination (12 pods, policy `plain`)

The proof builds a converges-before graph of the network (`SystemCBGraph`) and concludes with
`SystemCBGraph.eventuallyStable`. Each router has two converged predicates:

* `false` (`QConn`): its main RIB resolves the next hops of its sessions (and `edge0_0` holds
  its connected route for the destination). A CB-root for every router.
* `true` (`QReach`): it selects a BGP route for the destination, and every route it selects for
  it has an AS path no longer than its hop distance to `edge0_0`. A CB-root at `edge0_0`, and a
  CB-edge over each session from a neighbor one hop closer to `edge0_0`.

The invariant (`Inv`) says that every route for the destination a router holds is
`edge0_0`'s own, or a learned route whose AS path is consistent with the distances to
`edge0_0` (`GoodPath`). The verification conditions are in `Main.lean`; the facts about the
configurations they use are checked by computation in `Facts.lean`.
-/

namespace FatTree.Plain.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

set_option maxRecDepth 100000

/-- The converged predicates: `false` for `QConn`, `true` for `QReach`. -/
def Q (i : Fin network.size) (b : Bool) (x : RouterState) : Prop :=
  if b then QReach i x else QConn i x

def roots : List (Root network.size Bool) :=
  (List.finRange network.size).map (fun v => { router := v, concl := false }) ++
    [{ router := origin, own := [false], concl := true }]

/-- The CB-edges into router `v`: over each session from a neighbor one hop closer. -/
def parentEdges (v : Fin network.size) : List (Edge network.size Bool) :=
  (rt v).bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size ∧ dist l.sender + 1 = dist v ∧ v ≠ origin then
      some { src := ⟨l.sender, h.1⟩, prem := true, dst := v, own := [false], concl := true }
    else none

def edges : List (Edge network.size Bool) := (List.finRange network.size).flatMap parentEdges

theorem mem_edges {e : Edge network.size Bool} (he : e ∈ edges) :
    ∃ v l, l ∈ (rt v).bgpLinks ∧ ∃ h : l.sender < network.size, dist l.sender + 1 = dist v ∧
      v ≠ origin ∧
        e = { src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true } := by
  simp only [edges, parentEdges, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_filterMap, Array.mem_toList_iff] at he
  obtain ⟨v, l, hl, he⟩ := he
  split at he
  · rename_i h
    simp only [Option.some.injEq] at he
    exact ⟨v, l, hl, h.1, h.2.1, h.2.2, he.symm⟩
  · cases he

theorem mem_roots {r : Root network.size Bool} (hr : r ∈ roots) :
    (r.own = [] ∧ r.concl = false) ∨ (r.router = origin ∧ r.own = [false] ∧ r.concl = true) := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hr
  rcases hr with ⟨v, rfl⟩ | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph.** -/
def G : SystemCBGraph network.system (Quiet network) Bool ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, _, h, hd, _, rfl⟩ := mem_edges he
    intro heq
    have : l.sender = v.val := congrArg Fin.val heq
    rw [this] at hd
    omega
  inv_empty := inv_empty
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    exact inv_update v hY
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    rcases mem_roots hr with ⟨_, hc⟩ | ⟨hro, ho, hc⟩
    · show Q _ _ _
      rw [hc]
      exact conn_update r.router hY
    · show Q _ _ _
      rw [hc, hro]
      have := hown false (by rw [ho]; simp)
      rw [hro] at this
      exact reach_root hY this
  edge_update e he Y x hx hY hsrc hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨v, l, hl, h, hd, hv, rfl⟩ := mem_edges he
    exact reach_edge hl h hd hv hY hsrc (hown false (by simp))

/-- The predicates that the CB-roots and CB-edges derive in 10 rounds. -/
def derived : List (Fin network.size × Bool) := closure roots edges 10

theorem derived_ok : (List.finRange network.size).all (fun v => derived.contains (v, true)) = true := by
  native_decide

theorem connected_reach (v : Fin network.size) : Connected G.roots G.edges v true := by
  have h := List.all_eq_true.mp derived_ok v (List.mem_finRange v)
  exact connected_of_mem_closure (List.contains_iff_mem.mp h)

end FatTree.Plain.K12.Proof

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  refine Proof.G.eventuallyStable (X := network.init) (fun v => Proof.inv_empty v)
    ((List.finRange network.size).map fun v => (v, true)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact Proof.connected_reach v
  · intro Y _ hQ i
    have := hQ (i, true) (by simp)
    obtain ⟨⟨w, hw, hwn, _⟩, _⟩ := this
    exact ⟨w, hw, hwn⟩

end FatTree.Plain.K12
