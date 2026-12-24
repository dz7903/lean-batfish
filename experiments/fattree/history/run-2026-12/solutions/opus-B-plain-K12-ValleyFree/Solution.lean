import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.VCs

/-!
# V for the 12-pod fat tree under `plain`, by a converges-before graph

The CB-graph (`Trial.G`) has, for each router, two converged predicates (`Trial.Q`):

* `conn`: its main RIB resolves its BGP neighbors' addresses and holds its own routes for the
  destination. A root of every router.
* `best`: its best paths for the destination are shortest ones, of length `dist v`. A root at
  `edge0_0` (which needs its own `conn`), and an edge over every link from a router at
  distance `d` to one at distance `d + 1` (which needs the receiver's `conn`).

The invariant (`Trial.Inv`) says that a route of length `dist v` has the tiers of a shortest
path, which for an edge router is valley-free. Eventual stability comes from
`SystemCBGraph.eventuallyStable`.
-/

set_option maxRecDepth 100000

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

@[irreducible] def roots : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := e0, own := [.conn], concl := .best }]

/-- The edges into router `v`: from each neighbor one hop closer to `edge0_0`. -/
def edgesInto (v : Fin N.size) : List (Edge N.size Idx) :=
  (routerAt N v).bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if dist v = dist ⟨l.sender, h⟩ + 1 then
        some { src := ⟨l.sender, h⟩, prem := .best, dst := v, own := [.conn], concl := .best }
      else none
    else none

@[irreducible] def edges : List (Edge N.size Idx) := (List.finRange N.size).flatMap edgesInto

theorem mem_edges {e : Edge N.size Idx} (he : e ∈ edges) :
    ∃ l ∈ (routerAt N e.dst).bgpLinks, e.src.val = l.sender ∧ dist e.dst = dist e.src + 1 ∧
      e.prem = .best ∧ e.own = [.conn] ∧ e.concl = .best := by
  unfold edges at he
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  unfold edgesInto at he
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
  split at he
  · rename_i h
    split at he
    · rename_i hd
      obtain rfl := Option.some.inj he
      refine ⟨l, Array.mem_toList_iff.mp hl, rfl, ?_, rfl, rfl, rfl⟩
      exact hd
    · cases he
  · cases he

def G : SystemCBGraph N.system (Quiet N) Idx {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨_, _, _, hd, _⟩ := mem_edges he
    intro h; rw [h] at hd; omega
  inv_empty := inv_empty
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    exact inv_update v Y hY
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    unfold roots at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact conn_update v Y
    · simp only [List.mem_singleton] at hr
      subst hr
      exact root_update Y hY (hown .conn (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨l, hl, hs, hd, hp, ho, hc⟩ := mem_edges he
    rw [hp] at hsrc
    rw [hc]
    exact edge_update hl hs hd Y hY hsrc (hown .conn (by rw [ho]; simp))

@[irreducible] def targets : List (Fin N.size × Idx) := (List.finRange N.size).map fun v => (v, .best)

theorem closure_ok :
    (List.finRange N.size).all (fun v => decide ((v, Idx.best) ∈ closure roots edges 6)) = true := by
  native_decide

theorem connected_targets : ∀ f ∈ targets, Connected G.roots G.edges f.1 f.2 := by
  intro f hf
  obtain ⟨v, rfl⟩ : ∃ v, (v, Idx.best) = f := by simpa [targets] using hf
  have := closure_ok
  simp only [List.all_eq_true, decide_eq_true_eq] at this
  show Connected roots edges v .best
  exact connected_of_mem_closure (R := roots) (E := edges) (k := 6) (this v (List.mem_finRange v))

theorem edgeTiersB :
    (List.finRange N.size).all (fun i => tier (hostOf N i) != some 0 ||
      (T i == [0] || T i == [0, 1, 0] || T i == [0, 1, 2, 1, 0])) = true := by
  native_decide

theorem upThenDown_edge {i : Fin N.size} (hi : IsEdge N i) : UpThenDown (T i) := by
  have := edgeTiersB
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases (this i (List.mem_finRange i)).resolve_left (by simpa [IsEdge] using hi) with
    (h | h) | h <;> rw [h]
  · exact ⟨[0], [], by simp, by simp, by simp⟩
  · exact ⟨[0, 1], [0], by simp, by simp, by simp⟩
  · exact ⟨[0, 1, 2], [1, 0], by simp, by simp, by simp⟩

theorem requirement (Y : N.system.States) (hY : ∀ v, G.Inv v (Y v))
    (hQ : ∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) : EdgeValleyFree.Requirement N Y := by
  have hQ' : ∀ v, Q v .best (Y v) := fun v =>
    hQ (v, .best) (by unfold targets; exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
  refine ⟨fun i => ?_, fun i hi r hr => ?_⟩
  · obtain ⟨⟨y, hy, hyd, _⟩, _⟩ := hQ' i
    exact ⟨y, hy, hyd⟩
  · obtain ⟨hrb, hrd⟩ := hr
    have hlen := (hQ' i).2 r hrb hrd
    have hg := ((hY i).2.2 r hrb hrd).1
    unfold goodB at hg
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      beq_iff_eq] at hg
    exact ⟨T i, (hg.2.resolve_left (by omega)).1, upThenDown_edge hi⟩

end FatTree.Plain.Trial

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) :=
  Trial.G.eventuallyStable (X := Trial.N.init) (fun v => Trial.inv_empty v) Trial.targets
    Trial.connected_targets _ Trial.requirement

end FatTree.Plain.K12
