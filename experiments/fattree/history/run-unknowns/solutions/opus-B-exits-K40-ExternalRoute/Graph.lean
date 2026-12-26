import experiments.fattree.runs.trial.Progress

/-!
# The CB-graph

Roots: every router's `conn`, and every core's `route` (given its own `conn`). Edges: over every
session that `linkOpen` opens, from the sender's `route` to the receiver's `route` (given the
receiver's own `conn`). The targets, the edge routers' `route`, are connected (`edgeReached`).
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section
variable (N : Network) (S : List Nat)

def connRoots : List (Root N.size Ix) :=
  (List.finRange N.size).map fun v => { router := v, concl := Ix.conn }

def coreRoots : List (Root N.size Ix) :=
  ((List.finRange N.size).filter fun v => tierN N v == 2).map fun v =>
    { router := v, own := [Ix.conn], concl := Ix.route }

def rootsOf : List (Root N.size Ix) := connRoots N ++ coreRoots N

/-- The edge over session `l` of router `v`, if `linkOpen` opens it. -/
def edgeOf (v : Fin N.size) (l : BgpLink) : Option (Edge N.size Ix) :=
  if h : l.sender < N.size then
    if linkOpen N S v l then
      some { src := ⟨l.sender, h⟩, prem := Ix.route, dst := v, own := [Ix.conn], concl := Ix.route }
    else none
  else none

def edgesOf : List (Edge N.size Ix) :=
  (List.finRange N.size).flatMap fun v => N.routers[v].bgpLinks.toList.filterMap (edgeOf N S v)

def targetsOf : List (Fin N.size × Ix) :=
  ((List.finRange N.size).filter fun v => tierN N v == 0).map fun v => (v, Ix.route)

end

theorem mem_edgesOf {N : Network} {S : List Nat} {e : Edge N.size Ix} (he : e ∈ edgesOf N S) :
    ∃ l ∈ N.routers[e.dst].bgpLinks, ∃ hs : l.sender < N.size, linkOpen N S e.dst l = true ∧
      e = { src := ⟨l.sender, hs⟩, prem := Ix.route, dst := e.dst, own := [Ix.conn], concl := Ix.route } := by
  simp only [edgesOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Array.mem_toList_iff] at he
  obtain ⟨v, l, hl, he⟩ := he
  unfold edgeOf at he
  split at he
  · rename_i hs
    split at he
    · rename_i ho
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨l, hl, hs, ho, rfl⟩
    · cases he
  · cases he

theorem edgeOf_mem {N : Network} {S : List Nat} {v : Fin N.size} {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hs : l.sender < N.size) (ho : linkOpen N S v l = true) :
    { src := ⟨l.sender, hs⟩, prem := Ix.route, dst := v, own := [Ix.conn], concl := Ix.route } ∈
      edgesOf N S := by
  simp only [edgesOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Array.mem_toList_iff]
  exact ⟨v, l, hl, by simp [edgeOf, hs, ho]⟩

theorem linkOpen_tier {N : Network} {S : List Nat} {v : Fin N.size} {l : BgpLink}
    (ho : linkOpen N S v l = true) (hs : l.sender < N.size) :
    tierN N ⟨l.sender, hs⟩ = tierN N v + 1 := by
  unfold linkOpen at ho
  simp only [hs, ↓reduceDIte] at ho
  split at ho
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
    exact ho.1.1.1
  · cases ho

/-- The CB-graph, given that updates succeed. -/
def graph {N : Network} (hnet : netOk N = true) {p : Prefix} {S : List Nat} (hp : External p)
    (hok : ∀ v, routerOk N S v = true)
    (hstep : ∀ v Y x, Announced N p S [] v x → ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st) :
    SystemCBGraph N.system (Announced N p S []) Ix {} where
  Inv := Inv N p S
  Q v i x := Q N p v i x
  roots := rootsOf N
  edges := edgesOf N S
  edge_ne e he := by
    obtain ⟨l, hl, hs, ho, heq⟩ := mem_edgesOf he
    have hsrc : e.src = ⟨l.sender, hs⟩ := congrArg Edge.src heq
    intro h
    have := linkOpen_tier ho hs
    rw [hsrc] at h
    rw [h] at this
    omega
  inv_empty v := inv_empty N p S v
  inv_update v Y x hx hY := inv_update hnet hp hok v Y x hx hY
  root_update r hr Y x hx hY hown := by
    obtain ⟨st, hst⟩ := hstep r.router Y x hx
    simp only [rootsOf, connRoots, coreRoots, List.mem_append, List.mem_map, List.mem_finRange,
      true_and, List.mem_filter, beq_iff_eq] at hr
    rcases hr with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩
    · exact conn_update hnet hp hok v Y x hx hY hst
    · exact root_update hnet hp hok v hv Y x hx hY hst (hown .conn (by simp))
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨l, hl, hs, ho, heq⟩ := mem_edgesOf he
    obtain ⟨st, hst⟩ := hstep e.dst Y x hx
    have hc := hown .conn (by rw [heq]; simp)
    rw [heq] at hprem ⊢
    exact edge_update hnet hp hok e.dst hl hs ho Y x hx hY hst hc hprem

theorem connected_conn {N : Network} {S : List Nat} (v : Fin N.size) :
    Connected (rootsOf N) (edgesOf N S) v Ix.conn :=
  .root { router := v, concl := Ix.conn }
    (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)) (by simp)

theorem connected_core {N : Network} {S : List Nat} {v : Fin N.size} (hv : tierN N v = 2) :
    Connected (rootsOf N) (edgesOf N S) v Ix.route :=
  .root { router := v, own := [Ix.conn], concl := Ix.route }
    (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v,
      by simp [hv]⟩, rfl⟩))
    (fun j hj => by simp at hj; subst hj; exact connected_conn v)

theorem connected_edge {N : Network} {S : List Nat} {v : Fin N.size} {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hs : l.sender < N.size) (ho : linkOpen N S v l = true)
    (hsrc : Connected (rootsOf N) (edgesOf N S) ⟨l.sender, hs⟩ .route) :
    Connected (rootsOf N) (edgesOf N S) v Ix.route :=
  .edge { src := ⟨l.sender, hs⟩, prem := Ix.route, dst := v, own := [Ix.conn], concl := Ix.route }
    (edgeOf_mem hl hs ho) hsrc (fun j hj => by simp at hj; subst hj; exact connected_conn v)

theorem connected_aggr {N : Network} {S : List Nat} {a : Fin N.size} (h : aggrReached N S a = true) :
    Connected (rootsOf N) (edgesOf N S) a Ix.route := by
  simp only [aggrReached, Array.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨i, hi, ho, hc⟩ := h
  split at hc
  · rename_i hs
    simp only [beq_iff_eq] at hc
    exact connected_edge (Array.getElem_mem hi) hs ho (connected_core hc)
  · cases hc

theorem connected_target {N : Network} {S : List Nat} {v : Fin N.size} (h : edgeReached N S v = true) :
    Connected (rootsOf N) (edgesOf N S) v Ix.route := by
  simp only [edgeReached, Array.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨i, hi, ho, hc⟩ := h
  split at hc
  · rename_i hs
    exact connected_edge (Array.getElem_mem hi) hs ho (connected_aggr hc)
  · cases hc


theorem allOk_facts {N : Network} {S : List Nat} (h : allOk N S = true) :
    (∀ v, routerOk N S v = true) ∧ (∀ v, tierN N v = 0 → edgeReached N S v = true) := by
  simp only [allOk, List.all_eq_true] at h
  have h' : ∀ v, routerOk N S v = true ∧ (tierN N v ≠ 0 ∨ edgeReached N S v = true) := by
    intro v
    have := h v (List.mem_finRange v)
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    exact ⟨this.1.1, this.1.2⟩
  refine ⟨fun v => (h' v).1, fun v hv => ?_⟩
  rcases (h' v).2 with h'' | h''
  · exact absurd hv h''
  · exact h''

/-- **Eventual stability from the CB-graph**, given that updates succeed. -/
theorem stable_of {N : Network} (hnet : netOk N = true) {p : Prefix} {S : List Nat}
    (hp : External p) (hall : allOk N S = true)
    (hstep : ∀ v Y x, Announced N p S [] v x →
      ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st) :
    N.system.EventuallyStable (Announced N p S []) N.init (External.Requirement N p S) := by
  obtain ⟨hok, hreach⟩ := allOk_facts hall
  refine (graph hnet hp hok hstep).eventuallyStable (X := N.init) (fun v => inv_empty N p S v)
    (targetsOf N) ?_ _ ?_
  · intro f hf
    simp only [targetsOf, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      beq_iff_eq] at hf
    obtain ⟨v, hv, rfl⟩ := hf
    exact connected_target (hreach v hv)
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have hti : tierN N i = 0 := by
        unfold tierN; unfold IsEdge at hi; rw [hi]; rfl
      obtain ⟨r, hr, hrp, -⟩ := hQ (i, Ix.route) (by
        simp only [targetsOf, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          beq_iff_eq]
        exact ⟨i, hti, rfl⟩)
      exact ⟨r, hr, hrp⟩
    · exact good_req ((hY i).best r hr.1 hr.2)

end FatTree.Exits.K40.Sol
