import experiments.fattree.runs.trial.Defs

/-!
# The converges-before graph: its roots, edges and targets

Two predicates per router (`Pred`): `conn`, its main RIB resolves the addresses of its BGP
neighbors (and at `edge0_0`, holds the destination's connected route); `sel`, it selects a
route for the destination in its interface. Every router gets `conn` from a root; `edge0_0`
gets `sel` from a root that needs its `conn`; the other routers get `sel` over the links that
deliver a route (`deliverKind`), each edge needing the receiver's `conn`.
-/

namespace FatTree.Irregular.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] FatTree.Irregular.K12.network LeanBatfish.Model.Network.ofSnapshot
  FatTree.Irregular.K12.snapshot LeanBatfish.Staged.configAt role

/-- The predicates of a router. -/
inductive Pred where
  | conn
  | sel
  deriving DecidableEq, Repr, Hashable, Inhabited

theorem e0_lt : 108 < network.size := by native_decide

/-- `edge0_0`. -/
def e0 : Fin network.size := ⟨108, e0_lt⟩

/-- The CB-roots. -/
def roots : List (Root network.size Pred) :=
  { router := e0, own := [.conn], concl := .sel } ::
    (List.finRange network.size).map fun v => { router := v, concl := .conn }

/-- The CB-edge over link `l` of router `v`, if it delivers a route. -/
def edgeOf (v : Fin network.size) (l : BgpLink) : Option (Edge network.size Pred) :=
  if h : l.sender < network.size ∧ deliverKind (role l.sender) (role v) = true then
    some { src := ⟨l.sender, h.1⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
  else none

/-- The CB-edges. -/
def edges : List (Edge network.size Pred) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.filterMap (edgeOf v)

/-- The targets: `sel` at every edge router. -/
def targets : List (Fin network.size × Pred) :=
  (List.finRange network.size).filterMap fun i =>
    if FatTree.tier (FatTree.hostOf network i) = some 0 then some (i, .sel) else none

/-- Six link-disjoint chains to each target, found by search (not trusted). -/
def cert (f : Fin network.size × Pred) : List Chain := findChains roots edges 6 f.1 f.2

end FatTree.Irregular.K12.VF
