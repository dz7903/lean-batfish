import experiments.fattree.runs.trial.Defs
import LeanBatfishLib.CBGraph.System

/-!
# The CB-graph's roots, edges and chain certificates (structure only)

Predicates: 0 is `conn` (the router resolves its neighbours' addresses), 1 is `sel` (it selects
a route for the prefix). Roots: `conn` at every router, needing nothing; `sel` at each core
outside `W`, needing its own `conn`. Edges: `sel` goes down each link from a core to an
aggregation router and from an aggregation router to an edge router that is open to the
tenants (`b2`, `b7`: whether tenants 2 and 7, the only ones links are closed to, are among
them), needing the receiver's own `conn`.
-/

namespace FatTree.Exits.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The link from `u` to `v` is open to the tenants. -/
def openB (b2 b7 : Bool) (u v : Nat) : Bool :=
  (closed u v).all fun t => if t = 2 then !b2 else if t = 7 then !b7 else true

def rootsG (W : List (Fin network.size)) : List (Root network.size Nat) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := 0 }) ++
  ((List.finRange network.size).filter fun v => tierOf v.val == 2 && !W.contains v).map
    fun v => { router := v, own := [0], concl := 1 }

def edgesG (b2 b7 : Bool) : List (Edge network.size Nat) :=
  (List.finRange network.size).flatMap fun v => network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if tierOf v.val < tierOf l.sender && openB b2 b7 l.sender v.val then
        some { src := ⟨l.sender, h⟩, prem := 1, dst := v, own := [0], concl := 1 }
      else none
    else none

/-- The predicates the requirement needs: `sel` at every edge router. -/
def targets : List (Fin network.size × Nat) :=
  ((List.finRange network.size).filter fun v => tierOf v.val == 0).map fun v => (v, 1)

/-- Chain certificates, found by search (only the check is trusted). -/
def cert (W : List (Fin network.size)) (b2 b7 : Bool) (k : Nat) (f : Fin network.size × Nat) :
    List Chain :=
  findChains (rootsG W) (edgesG b2 b7) (k + 1) f.1 f.2

/-- With every announcement, two link-disjoint chains to each edge router's `sel`. -/
theorem chains_noW : ∀ b2 b7 : Bool, ∀ f ∈ targets,
    chainsOk (rootsG []) (edgesG b2 b7) 1 f.1 f.2 (cert [] b2 b7 1 f) = true := by native_decide

/-- With one core's announcement missing, a chain to each edge router's `sel`. -/
theorem chains_oneW : ∀ w : Fin network.size, ∀ b2 b7 : Bool, ∀ f ∈ targets,
    chainsOk (rootsG [w]) (edgesG b2 b7) 0 f.1 f.2 (cert [w] b2 b7 0 f) = true := by native_decide

end FatTree.Exits.K4.Sol
