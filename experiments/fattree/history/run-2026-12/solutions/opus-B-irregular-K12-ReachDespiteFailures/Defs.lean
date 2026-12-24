import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.runs.trial.Graph

/-!
# Computed data for the CB-graph of `FatTree.Irregular.K12.network`

* `UT`: for each router, the routes for the destination it may ever hold, as a fixpoint of
  origination, export and import (`stepU`); it is not trusted: `blockRouterCheck` checks that
  it is closed;
* the CB-roots and CB-edges, and the chain certificates (found by `findChains`, checked by
  `chainsOk`).
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

def addNew (acc : Array Route) (xs : Array Route) : Array Route :=
  xs.foldl (fun a x => if a.contains x then a else a.push x) acc

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- One round of the fixpoint. -/
def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let cur := U.getD i #[]
    let base := r.base.filter (blk ·.network)
    let redis := match r.bgp with
      | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => cur.flatMap fun x =>
              if blk x.network then optR (Bgp.redistribute r.config p pol mech x) else #[]
          | none => #[]
      | none => #[]
    let recv := r.bgpLinks.flatMap fun l =>
      match N.routers[l.sender]? with
      | some k => (U.getD l.sender #[]).flatMap fun x =>
          if !blk x.network then #[] else
          let e1 := (optR (Bgp.exportRoute k.config l.session.reverse x)).flatMap fun e =>
            optR (Bgp.importRoute r.config l.session e)
          let e2 := if x.isBgpRoute then #[] else
            (optR (Bgp.exportMainRibRoute k.config l.session.reverse x (attrOf k))).flatMap
              fun e => optR (Bgp.importRoute r.config l.session e)
          e1 ++ e2
      | none => #[]
    addNew cur (base ++ redis ++ recv)

def fixU (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n+1, U => let V := stepU N U; if V.map (·.size) == U.map (·.size) then U else fixU N n V

/-- The routes for the destination each router may hold. -/
def UT : Array (Array Route) := fixU network 20 (Array.replicate network.size #[])

def U (i : Nat) : Array Route := UT.getD i #[]

/-- The index of edge0_0. -/
def e00 : Nat := (network.routers.findIdx? (·.config.hostname == "edge0_0")).getD 0

theorem e00_lt : e00 < network.size := by native_decide

def e00F : Fin network.size := ⟨e00, e00_lt⟩

def edgesOf : List (Edge network.size Idx) := edgesOfN network (edgeCheckN network U e00)

def rootsOf : List (Root network.size Idx) := rootsOfN network e00F

def targets : List (Fin network.size × Idx) := targetsOfN network

def certs : Fin network.size × Idx → List Chain :=
  let S := Search.make rootsOf edgesOf
  fun f => S.findChains 6 f.1 f.2

end FatTree.Irregular.K12.Proof
