import experiments.fattree.runs.trial.Graph

/-!
# The CB-graph of the network, and the requirement from its predicates

`cbGraph` is the `SystemCBGraph` of the network: the invariant `Inv`, the predicates `Q`, the
roots and the edges (`Graph.lean`). Every router's `best` is connected (checked by
computation). The requirement follows from the invariant and the `best` predicates: a router
selects a route, and every route it selects is of its interface, so its AS path renders as
one of the literals of the interface, each valley-free at the router (`lits_vf`, checked by
computation on the literals and the topology).
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

theorem lt12 : 12 < N.size := by rw [size_eq]; decide

/-- `edge0_0`. -/
def e12 : Fin N.size := ⟨12, lt12⟩

def roots : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := e12, concl := .orig }, { router := e12, own := [.orig], concl := .best }]

def edges : List (Edge N.size Idx) :=
  tree.filterMap fun (u, v) =>
    if h : u < N.size ∧ v < N.size then
      some { src := ⟨u, h.1⟩, prem := .best, dst := ⟨v, h.2⟩, own := [.conn], concl := .best }
    else none

theorem edges_ne : ∀ e ∈ edges, e.src ≠ e.dst := by native_decide

theorem mem_edges {e : Edge N.size Idx} (he : e ∈ edges) :
    (e.src.val, e.dst.val) ∈ tree ∧ e.prem = .best ∧ e.own = [.conn] ∧ e.concl = .best := by
  simp only [edges, List.mem_filterMap] at he
  obtain ⟨⟨u, v⟩, hm, he⟩ := he
  split at he
  · cases he; exact ⟨hm, rfl, rfl, rfl⟩
  · cases he

/-- The CB-graph. -/
def cbGraph : SystemCBGraph N.system (FatTree.Quiet N) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := edges_ne
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := fun v Y x hx hY => inv_update v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    simp only [roots, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨v, _, rfl⟩ | rfl | rfl
    · exact root_conn v Y x hx
    · exact root_orig e12 rfl Y x hx
    · exact root_best e12 rfl Y x hx hY (hown .orig (by simp))
  edge_update := by
    intro e he Y x hx hY hprem hown
    obtain ⟨ht, hp, ho, hc⟩ := mem_edges he
    rw [hc]
    rw [hp] at hprem
    rw [ho] at hown
    exact edge_best e.src e.dst ht Y x hx hY hprem (hown .conn (by simp))

/-- The targets: every router's `best`. -/
def targets : List (Fin N.size × Idx) := (List.finRange N.size).map fun v => (v, .best)

theorem targets_connected : ∀ f ∈ targets, connected roots edges f.1 f.2 = true := by
  native_decide

/-! ## The requirement -/

/-- The AS paths of each interface, as their renderings. -/
def lits : Nat → List String
  | 12 => [""]
  | 0 | 1 => ["4200000200"]
  | 8 | 9 => ["4200000100 4200000200"]
  | 10 | 11 => ["4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 2 | 4 | 6 => ["4200100000 4200000100 4200000200", "4200100001 4200000100 4200000200"]
  | 3 | 5 | 7 => ["4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 13 => ["4200000100 4200000200", "4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 14 | 15 => ["64600 4200100000 4200000100 4200000200", "64600 4200100001 4200000100 4200000200",
      "64601 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "64601 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 16 | 17 => ["4200002100 4200002100 4200100000 4200000100 4200000200",
      "4200002100 4200002100 4200100001 4200000100 4200000200",
      "4200002101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200002101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 18 | 19 => ["4200003100 4200100000 4200000100 4200000200",
      "4200003100 4200100001 4200000100 4200000200",
      "4200003101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200003101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | _ => []

/-- Every literal of every interface is a valley-free path at its router. -/
theorem lits_vf : ∀ i : Fin N.size, (lits i.val).all (vfCheckS i) = true := by native_decide

theorem body_lits : ∀ (i : Nat) (a : BgpAttrs), i < 20 → Body i a → a.asPath.render ∈ lits i := by
  intro i a hi h
  iterate 20 (rcases i with _ | i; · simp_all [Body, lits])
  omega

theorem iface_lits (i : Fin N.size) (r : Route) (h : Iface i.val r) :
    r.asPath.render ∈ lits i.val := by
  have hi : i.val < 20 := size_eq ▸ i.isLt
  rcases h with ⟨_, _, a, ha, _, _, hb⟩ | ⟨h12, _, hbn⟩
  · have := body_lits i.val a hi hb
    simpa [Route.asPath, ha] using this
  · rw [h12]
    simp [Route.asPath, hbn, lits, AsPath.render]

theorem requirement (Y : Fin N.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) : FatTree.ValleyFree.Requirement N Y := by
  intro i
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, hbn, _⟩ := hQ (i, .best) (by simp [targets])
    exact ⟨b, hb, hbn⟩
  · intro r ⟨hr, hrn⟩
    have hfit := (Every.ofKeepsP (hY i)).2.2.1 r hr (inBlock_iff.mpr hrn)
    have hl := iface_lits i r hfit
    exact vf_of_render i r _ rfl (List.all_eq_true.mp (lits_vf i) _ hl)

/-- **The property is eventually stable**, by the CB-graph. -/
theorem valley_free_cb :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.ValleyFree.Requirement N) :=
  cbGraph.eventuallyStable (fun _ => keepsBlockP_empty) targets
    (fun f hf => Connected.of_connected (targets_connected f hf))
    _ requirement

end FatTree.Irregular.K4.Trial
