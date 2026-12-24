import experiments.fattree.runs.trial.Facts

/-!
# The converges-before graph: its predicates, roots, edges and chain certificates

* `conn` of a router: its main RIB resolves the addresses of its BGP neighbors (and, at the
  origin, holds its connected route for the destination). A CB-root that needs nothing.
* `lvl d` of a router: its best paths and main-RIB routes for the destination have AS paths of
  at most `d` ASes, and it has a best path for the destination.

The CB-root of the origin gives `lvl 0`; a CB-edge goes over every link from a router at
distance `d` to one at distance `d + 1`, from `lvl d` to `lvl (d + 1)`, with the receiver's
`conn`. Every edge router ends 6 link-disjoint chains, so any 5 failed links leave one.
-/

namespace FatTree.Plain.K12.Sol

set_option maxRecDepth 100000

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

inductive Pred where
  | conn
  | lvl (d : Nat)
  deriving DecidableEq, Hashable, Repr

/-- The origin, as a router of the network. -/
def e00F : Fin network.size := ⟨e00, by native_decide⟩

def cbRoots : List (Root network.size Pred) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := e00F, own := [.conn], concl := .lvl 0 }]

def mkEdge (u v : Fin network.size) : Edge network.size Pred :=
  { src := u, prem := .lvl (dist u.val), dst := v, own := [.conn], concl := .lvl (dist v.val) }

/-- The CB-edges over the links of router `v`. -/
def edgesTo (v : Fin network.size) : List (Edge network.size Pred) :=
  (network.routers[v.val]!).bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if dist v.val = dist l.sender + 1 then some (mkEdge ⟨l.sender, h⟩ v) else none
    else none

def cbEdges : List (Edge network.size Pred) := (List.finRange network.size).flatMap edgesTo

/-- Whether router `i` is an edge router (`FatTree.IsEdge`). -/
def isEdgeB (i : Fin network.size) : Bool := FatTree.tier (FatTree.hostOf network i) == some 0

/-- The predicates the requirement needs: `lvl` of every edge router. -/
def targets : List (Fin network.size × Pred) :=
  ((List.finRange network.size).filter isEdgeB).map fun i => (i, .lvl (dist i.val))

/-- The chain certificates, found by the library's (untrusted) search. -/
def cert (f : Fin network.size × Pred) : List Chain := findChains cbRoots cbEdges 6 f.1 f.2

/-- Every target ends 6 pairwise link-disjoint chains. -/
theorem chains_ok : ∀ f ∈ targets, chainsOk cbRoots cbEdges 5 f.1 f.2 (cert f) = true := by
  have h : targets.all (fun f => chainsOk cbRoots cbEdges 5 f.1 f.2 (cert f)) = true := by
    native_decide
  simpa using h

end FatTree.Plain.K12.Sol
