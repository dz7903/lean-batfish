import experiments.fattree.runs.trial.Table

/-!
# The CB-graph: roots, edges and chains
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
open IndexedCBGraph

/-- The converged predicates of a router: `conn`, its main RIB resolves its neighbors'
addresses (and `edge0_0` holds its servers' subnet); `sel`, it selected a route for the
destination that it sends on. -/
inductive Idx
  | conn | sel
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- `edge0_0`. -/
def e00 : Nat := 300

/-- Every router reaches `conn` in any update; `edge0_0` reaches `sel` once it has `conn`. -/
def rootsOf (N : Network) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
    (if h : e00 < N.size then [{ router := ⟨e00, h⟩, own := [.conn], concl := .sel }] else [])

/-- The edges into a router: from each neighbor it should learn the destination from. -/
def edgesToOf (N : Network) (v : Fin N.size) : List (Edge N.size Idx) :=
  N.routers[v.1]!.bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if isEdgeLink (roleIn N l.sender) (roleIn N v) then
        some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none
    else none

def edgesOf (N : Network) : List (Edge N.size Idx) := (List.finRange N.size).flatMap (edgesToOf N)

/-- The edge routers, with `sel`. -/
def targetsOf (N : Network) : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun i => FatTree.tier (FatTree.hostOf N i) == some 0).map (·, .sel)

/-- The chains, found by search (not trusted: `chainsOk` checks them). -/
def certOf (N : Network) (f : Fin N.size × Idx) : List Chain :=
  findChains (rootsOf N) (edgesOf N) 10 f.1 f.2

theorem chains_ok : ∀ f ∈ targetsOf network,
    chainsOk (rootsOf network) (edgesOf network) 9 f.1 f.2 (certOf network f) = true := by
  native_decide

end FatTree.Guarded.K20.Trial
