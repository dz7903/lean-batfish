import experiments.fattree.spec.exits.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib

/-!
# The CB-graph for `external_route` (4 pods)

Index `conn`: the router's main RIB resolves the next hops of its sessions.
Index `has`: the router's best paths contain a route for `p` active in its main RIB.
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

inductive Idx
  | conn
  | has
  deriving DecidableEq, Repr

/-- The tier of router `v`. -/
abbrev tierOf (v : Fin network.size) : Option Nat := tier (hostOf network v)

/-- The router with hostname `h` (or router 0). -/
def byName (h : String) : Fin network.size :=
  ((List.finRange network.size).find? (fun i => hostOf network i == h)).getD ⟨0, by native_decide⟩

/-- Links from cores to aggregation routers open to every tenant. -/
def coreAggr : List (String × String) :=
  [("core0", "aggr0_0"), ("core0", "aggr1_0"), ("core0", "aggr2_0"), ("core0", "aggr3_0"),
   ("core2", "aggr0_1"), ("core2", "aggr1_1"), ("core2", "aggr2_1"), ("core2", "aggr3_1")]

/-- Links from aggregation routers to edge routers. -/
def aggrEdge : List (String × String) :=
  (List.range 4).flatMap fun p => (List.range 2).flatMap fun i => (List.range 2).map fun x =>
    (s!"aggr{p}_{i}", s!"edge{p}_{x}")

def cbRoots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
  ((List.finRange network.size).filter (fun v => tierOf v == some 2)).map
    (fun v => { router := v, own := [.conn], concl := .has })

def cbEdges : List (Edge network.size Idx) :=
  (coreAggr ++ aggrEdge).map fun (a, b) =>
    { src := byName a, prem := .has, dst := byName b, own := [.conn], concl := .has }

def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter (fun v => tierOf v == some 0)).map (·, .has)

theorem targets_connected :
    targets.all (fun f => connected cbRoots cbEdges f.1 f.2) = true := by native_decide

end FatTree.Exits.K4

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

end FatTree.Exits.K4
