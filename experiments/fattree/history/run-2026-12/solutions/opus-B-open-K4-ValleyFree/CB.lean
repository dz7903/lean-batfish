import experiments.fattree.runs.trial.Graph

/-!
# The CB-graph of the network, and the requirement from its converged predicates
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The CB-roots: `conn` at every router; `orig`, and `rt` given `orig`, at the origin. -/
def roots : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := o12, concl := .orig }, { router := o12, own := [.orig], concl := .rt }]

/-- The CB-edges: `rt` over every link that carries the destination, given `conn`. -/
def edges : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v =>
    ((List.finRange N.size).filter fun k => edgeB k.val v.val).map fun k =>
      { src := k, prem := .rt, dst := v, own := [.conn], concl := .rt }

/-- The targets: `rt` at every router. -/
def targets : List (Fin N.size × Idx) := (List.finRange N.size).map fun v => (v, .rt)

theorem edges_ne_ok : edges.all (fun e => e.src != e.dst) = true := by native_decide

theorem connected_ok : targets.all (fun f => connected roots edges f.1 f.2) = true := by
  native_decide

theorem mem_edges {e : Edge N.size Idx} (he : e ∈ edges) :
    edgeB e.src.val e.dst.val = true ∧ e.prem = .rt ∧ e.own = [.conn] ∧ e.concl = .rt := by
  simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and] at he
  obtain ⟨v, k, hk, rfl⟩ := he
  exact ⟨hk, rfl, rfl, rfl⟩

instance : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph.** -/
def G : SystemCBGraph N.system (Open N) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    have := List.all_eq_true.mp edges_ne_ok e he
    simpa using this
  inv_empty := inv_empty
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨v, rfl⟩ | rfl | rfl
    · exact conn_root v Y x hx hY
    · exact orig_root Y x hx hY
    · exact sel_root Y x hx hY (hown .orig (by simp))
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨hb, hp, ho, hc⟩ := mem_edges he
    rw [hp] at hprem
    rw [ho] at hown
    rw [hc]
    exact rt_edge e.src e.dst hb Y x hx hY hprem (hown .conn (by simp))

/-! ## The requirement -/

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : FatTree.UpThenDown l := by
  unfold upThenDownB at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hk.1, hk.2⟩

theorem valleyFree_of {i : Fin N.size} {r : Route} (h : valleyFreeB i r = true) :
    FatTree.ValleyFree N i r := by
  unfold valleyFreeB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

theorem requirement (Y : N.system.States) (hY : ∀ v, G.Inv v (Y v))
    (hQ : ∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) : ValleyFree.Requirement N Y := by
  intro i
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, hrn, _⟩ := hQ (i, .rt) (by simp [targets])
    exact ⟨r, hr, hrn⟩
  · rintro r ⟨hr, hrn⟩
    have hrU : r ∈ U i.val := (Every.ofKeeps (hY i).1).2.2.1 r hr (inBlock_iff.mpr hrn)
    have := List.all_eq_true.mp vf_ok i (List.mem_finRange i)
    have := Array.all_eq_true'.mp this r hrU
    simp only [blk_iff.mpr hrn, Bool.not_true, Bool.false_or] at this
    exact valleyFree_of this

end FatTree.Open.K4.Sol
