import experiments.fattree.runs.trial.Conds
import experiments.fattree.spec.Properties.EdgeValleyFree

/-!
# The CB-graph of the fat tree

CB-roots: `conn` at every router (it needs nothing), and `route` at `edge0_0` (it needs
`edge0_0`'s own `conn`). CB-edges: `route` over every link from `u` to `v` where `u` is one hop
nearer `edge0_0` (`v` needs its own `conn`). Each router's `route` ends a chain from the root at
`edge0_0` along a shortest path (`cert`, checked by `chainsOk`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] network

def connRoots : List (Root n Idx) :=
  (List.finRange n).map fun v => { router := v, own := [], concl := .conn }

def originRoot : Root n Idx := { router := oF, own := [.conn], concl := .route }

def roots : List (Root n Idx) := connRoots ++ [originRoot]

/-- The CB-edges into router `v`. -/
def edgesOf (v : Fin n) : List (Edge n Idx) :=
  if v.1 = o then [] else
  (network.routers[v]).bgpLinks.toList.filterMap fun l =>
    if h : l.sender < n then
      if dist l.sender + 1 = dist v then
        some { src := ⟨l.sender, h⟩, prem := .route, dst := v, own := [.conn], concl := .route }
      else none
    else none

def edges : List (Edge n Idx) := (List.finRange n).flatMap edgesOf

theorem mem_edges {e : Edge n Idx} (he : e ∈ edges) :
    ∃ v : Fin n, v.1 ≠ o ∧ ∃ l ∈ (network.routers[v]).bgpLinks, ∃ h : l.sender < n,
      dist l.sender + 1 = dist v ∧
      e = { src := ⟨l.sender, h⟩, prem := .route, dst := v, own := [.conn], concl := .route } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, he⟩ := he
  unfold edgesOf at he
  split at he
  · simp at he
  · rename_i hvo
    obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp he
    split at hle
    · rename_i hlt
      split at hle
      · rename_i hd
        exact ⟨v, hvo, l, Array.mem_toList_iff.mp hl, hlt, hd, (Option.some.inj hle).symm⟩
      · cases hle
    · cases hle

theorem mem_roots {r : Root n Idx} (hr : r ∈ roots) :
    (r.own = [] ∧ r.concl = .conn) ∨ r = originRoot := by
  simp only [roots, connRoots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hr
  rcases hr with ⟨v, rfl⟩ | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr rfl

/-- **The CB-graph.** -/
def graph : SystemCBGraph network.system (FatTree.Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, _, l, hl, hlt, _, rfl⟩ := mem_edges he
    intro h
    exact (linkFacts ((facts v).links l hl)).ne (congrArg Fin.val h)
  inv_empty := inv_empty
  inv_update := inv_update
  root_update r hr Y x hx hY hown := by
    unfold FatTree.Quiet at hx
    subst hx
    rcases mem_roots hr with ⟨_, hc⟩ | rfl
    · rw [hc]
      exact conn_update hY r.router
    · exact origin_update hY (hown .conn (by simp [originRoot]))
  edge_update e he Y x hx hY hprem hown := by
    unfold FatTree.Quiet at hx
    subst hx
    obtain ⟨v, hvo, l, hl, hlt, hd, rfl⟩ := mem_edges he
    exact route_update hY v hvo hl hlt hd hprem (hown .conn (by simp))

/-! ## The certificate -/

/-- The parent of router `v` on a shortest path to `edge0_0`. -/
def parent (v : Nat) : Option Nat :=
  (nbrs v).find? fun u => dist u + 1 == dist v

/-- The positions of the edges along a shortest path from `edge0_0` to `v`. -/
def pathEdges : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, v =>
    if v = o then [] else
    match parent v with
    | some u =>
      pathEdges fuel u ++ [(edges.findIdx? fun e => e.src.1 == u && e.dst.1 == v).getD 0]
    | none => []

def targets : List (Fin n × Idx) := (List.finRange n).map fun v => (v, .route)

def cert (f : Fin n × Idx) : List Chain := [{ root := n, edges := pathEdges 10 f.1 }]

theorem cert_ok : targets.all (fun f => chainsOk roots edges 0 f.1 f.2 (cert f)) = true := by
  native_decide

end FatTree.Plain.K20.Sol
