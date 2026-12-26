import experiments.fattree.runs.trial.Block

/-!
# The converges-before graph

Two converged predicates per router (`Idx`):

* `conn`: its main RIB resolves the addresses of all its BGP neighbors (a CB-root at every
  router: its connected routes);
* `route`: it selects a route for the prefix, active in its main RIB.

The CB-roots of `route` are the cores, which receive the WAN's announcement; its CB-edges are
the links going down that are open to the tenants `S` (`mkEdges`). Both kinds need the
router's own `conn`, to resolve the next hop of what it learns.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree Std.WP LeanBatfish.Smt
open LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] network snapshot

inductive Idx where
  | conn
  | route
  deriving DecidableEq, Repr

/-- The converged predicates. -/
def Q (p : Prefix) : Fin N.size → Idx → RouterState → Prop
  | v, .conn, X => ∀ ip ∈ nbrIps N.routers[v], Bgp.resolvable (Rib.ofRoutes X.main) ip = true
  | _, .route, X => ∃ m ∈ X.bgpBest, m.network = p ∧ (Rib.ofRoutes X.main).isActive m = true

/-- Whether the link `l` of router `d` is a CB-edge for the tenants `inS`: it goes down and is not
closed to any of them. -/
def edgeOk (inS : Nat → Bool) (d : Nat) (l : BgpLink) : Bool :=
  decide (l.sender < N.size) && l.sender != d &&
  decide (tierOf (configAt snapshot d).hostname < tierOf (configAt snapshot l.sender).hostname) &&
  (closedOf l.sender d).all (fun t => tenants.contains t && !inS t)

def mkEdge (d : Fin N.size) (l : BgpLink) (h : l.sender < N.size) : Edge N.size Idx :=
  { src := ⟨l.sender, h⟩, prem := .route, dst := d, own := [.conn], concl := .route }

def mkEdges (inS : Nat → Bool) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun d => N.routers[d].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size ∧ edgeOk inS d.val l = true then some (mkEdge d l h.1) else none

def connRoots : List (Root N.size Idx) :=
  (List.finRange N.size).map fun v => { router := v, own := [], concl := .conn }

def coreRoots : List (Root N.size Idx) :=
  ((List.finRange N.size).filter fun c => isCoreB c.val).map fun c =>
    { router := c, own := [.conn], concl := .route }

def mkRoots : List (Root N.size Idx) := connRoots ++ coreRoots

/-! ## Connectivity, by computation -/

/-- Router `v` has a CB-edge from an aggregation router that has one from a core. -/
def reach2 (inS : Nat → Bool) (v : Fin N.size) : Bool :=
  N.routers[v].bgpLinks.toList.any fun l =>
    if h : l.sender < N.size ∧ edgeOk inS v.val l = true then
      N.routers[(⟨l.sender, h.1⟩ : Fin N.size)].bgpLinks.toList.any fun l2 =>
        edgeOk inS l.sender l2 && isCoreB l2.sender
    else false

def connCheck (inS : Nat → Bool) : Bool :=
  (List.finRange N.size).all fun v => tierOf (configAt snapshot v.val).hostname != 0 || reach2 inS v

theorem connCheck_ok : ∀ a ∈ tenants, ∀ b ∈ tenants,
    connCheck (fun t => [a].contains t) = true ∧ connCheck (fun t => [a, b].contains t) = true := by
  native_decide

theorem conn_root (inS : Nat → Bool) (v : Fin N.size) : Connected mkRoots (mkEdges inS) v .conn := by
  have := Connected.root (R := mkRoots) (E := mkEdges inS) { router := v, own := [], concl := .conn }
    (List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)) (by simp)
  exact this

theorem core_root (inS : Nat → Bool) (c : Fin N.size) (hc : isCoreB c.val = true) :
    Connected mkRoots (mkEdges inS) c .route := by
  have := Connected.root (R := mkRoots) (E := mkEdges inS) { router := c, own := [.conn], concl := .route }
    (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, hc⟩, rfl⟩))
    (by intro j hj; simp at hj; subst hj; exact conn_root inS c)
  exact this

theorem mem_mkEdges {inS : Nat → Bool} {d : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[d].bgpLinks)
    (h : l.sender < N.size) (he : edgeOk inS d.val l = true) : mkEdge d l h ∈ mkEdges inS := by
  simp only [mkEdges, List.mem_flatMap, List.mem_filterMap]
  exact ⟨d, List.mem_finRange d, l, Array.mem_toList_iff.mpr hl, by simp [h, he]⟩

theorem edge_conn {inS : Nat → Bool} {d : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[d].bgpLinks)
    (h : l.sender < N.size) (he : edgeOk inS d.val l = true)
    (hs : Connected mkRoots (mkEdges inS) ⟨l.sender, h⟩ .route) :
    Connected mkRoots (mkEdges inS) d .route :=
  Connected.edge (mkEdge d l h) (mem_mkEdges hl h he) hs
    (by intro j hj; simp [mkEdge] at hj; subst hj; exact conn_root inS d)

theorem connected_of_reach2 {inS : Nat → Bool} {v : Fin N.size} (h : reach2 inS v = true) :
    Connected mkRoots (mkEdges inS) v .route := by
  simp only [reach2, List.any_eq_true] at h
  obtain ⟨l, hl, hh⟩ := h
  split at hh
  · rename_i hc
    obtain ⟨l2, hl2, hh2⟩ := List.any_eq_true.mp hh
    simp only [Bool.and_eq_true] at hh2
    have hl2' := Array.mem_toList_iff.mp hl2
    have h2 : l2.sender < N.size := by
      have := hh2.1; simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1
    refine edge_conn (Array.mem_toList_iff.mp hl) hc.1 hc.2 ?_
    exact edge_conn hl2' h2 hh2.1 (core_root inS ⟨l2.sender, h2⟩ hh2.2)
  · cases hh

end FatTree.Exits.K40.Sol
