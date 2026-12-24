import experiments.fattree.runs.trial.Root

/-!
# The CB-graph of the network

Predicates `conn` (every router: its main RIB resolves its neighbors; a CB-root) and `best`
(a CB-root at `edge0_0`; CB-edges over the links that deliver: `edge0_0` → pod-0 aggregation
routers → `edge0_1` and the cores → the other aggregation routers → their edge routers).
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- `edge0_0`. -/
def i12 : Fin network.size := ⟨12, by rw [size_eq]; decide⟩

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    [{ router := i12, own := [.conn], concl := .best }]

/-- The CB-edge over the session `l` of router `v`, if the link delivers. -/
def edgeOf (v : Fin network.size) (l : BgpLink) : Option (Edge network.size Idx) :=
  if h : l.sender < network.size then
    if deliverable (roleOf l.sender) (roleOf v.val) then
      some { src := ⟨l.sender, h⟩, prem := .best, dst := v, own := [.conn], concl := .best }
    else none
  else none

def edges : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.filterMap (edgeOf v)

theorem mem_edges {e : Edge network.size Idx} (he : e ∈ edges) :
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
      deliverable (roleOf e.src.val) (roleOf e.dst.val) = true ∧ e.prem = .best ∧
      e.own = [.conn] ∧ e.concl = .best := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Array.mem_toList_iff] at he
  obtain ⟨v, l, hl, he⟩ := he
  unfold edgeOf at he
  split at he
  · split at he
    · rename_i h hd
      cases he
      exact ⟨l, hl, rfl, hd, rfl, rfl, rfl⟩
    · cases he
  · cases he

theorem mem_roots {r : Root network.size Idx} (hr : r ∈ roots) :
    (r.own = [] ∧ r.concl = .conn) ∨ (r.router = i12 ∧ r.own = [.conn] ∧ r.concl = .best) := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hr
  rcases hr with ⟨v, rfl⟩ | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩

/-- **The CB-graph.** -/
def graph : SystemCBGraph network.system (Quiet network) Idx {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨l, hl, hs, -⟩ := mem_edges he
    intro h
    exact (linkFacts e.dst hl).2.1 (by rw [hs, h])
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases mem_roots hr with ⟨-, hc⟩ | ⟨hrt, ho, hc⟩
    · rw [hc]
      obtain ⟨st, hst, heq⟩ := update_eq r.router Y hx
      have hx' : x = #[] := hx
      subst hx'
      rw [heq]
      exact conn_update r.router hst
    · rw [hc]
      have h12 : r.router.val = 12 := by rw [hrt]; rfl
      exact root_vc r.router h12 Y x hx hY (hown .conn (by rw [ho]; simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨l, hl, hs, hd, hp, ho, hc⟩ := mem_edges he
    rw [hc]
    rw [hp] at hsrc
    exact edge_vc e.dst e.src hl hs hd Y x hx hY hsrc (hown .conn (by rw [ho]; simp))

/-- The targets: the predicate `best` of every edge router. -/
def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter fun i => tier (hostOf network i) == some 0).map (·, .best)

/-- Two link-disjoint chains to each target, found by search and checked by `chainsOk`. -/
def cert (f : Fin network.size × Idx) : List Chain := findChains roots edges 2 f.1 f.2

theorem cert_ok : ∀ f ∈ targets, chainsOk roots edges 1 f.1 f.2 (cert f) = true := by
  native_decide

end FatTree.Guarded.K4.Proof
