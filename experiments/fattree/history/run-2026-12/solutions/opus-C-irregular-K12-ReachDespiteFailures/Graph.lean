import experiments.fattree.runs.trial.Defs

/-!
# The CB-graph's roots and edges

Two converged predicates per router (`Idx`): `nh`, its main RIB resolves the next hops of its
BGP neighbors; `sel`, it selects a BGP route for the destination. Every router's `nh` is a root
(its connected routes enter its main RIB at every update); `edge0_0`'s `sel` is a root (it
originates the destination from its main RIB); `sel` passes over each link that `delivers`.
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

inductive Idx | nh | sel
  deriving DecidableEq, Repr, Hashable

set_option maxRecDepth 100000

/-- `edge0_0`. -/

def e00 : Fin network.size := ⟨108, by native_decide⟩

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .nh }) ++
    [{ router := e00, own := [.nh], concl := .sel }]

def edgesOf (v : Fin network.size) : List (Edge network.size Idx) :=
  (network.routers[v.1]'v.2).bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if delivers (role l.sender) (role v) then
        some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.nh], concl := .sel }
      else none
    else none

def edges : List (Edge network.size Idx) := (List.finRange network.size).flatMap edgesOf

/-- The edge routers, whose `sel` the property needs. -/
def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter fun i => FatTree.tier (FatTree.hostOf network i) == some 0).map
    (·, .sel)

def cert (f : Fin network.size × Idx) : List Chain := findChains roots edges 6 f.1 f.2

end FatTree.Irregular.K12.Proof

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

set_option maxRecDepth 100000

/-- Every edge router's `sel` ends 6 pairwise link-disjoint chains of the CB-graph. -/
theorem chains_ok : (targets.all fun f => chainsOk roots edges 5 f.1 f.2 (cert f)) = true := by
  native_decide

end FatTree.Irregular.K12.Proof
