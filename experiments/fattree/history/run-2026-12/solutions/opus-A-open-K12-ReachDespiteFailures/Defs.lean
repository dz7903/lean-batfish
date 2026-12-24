import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import LeanBatfishLib

/-! Computed data for the proof: the routes for the destination each router may hold. -/

namespace FatTree.Open.K12.Sol

open LeanBatfish LeanBatfish.Model

/-- The block: the destination prefix only. -/
def blk (n : Prefix) : Bool := n == FatTree.dst

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

def optArr : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- One round of the closure. -/
def round (U : Array (Array Route)) : Array (Array Route) :=
  network.routers.map fun r =>
    let Ui := U.getD r.index #[]
    -- redistribution
    let red : Array Route := match r.bgp with
      | none => #[]
      | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | none => acc
        | some pol => Ui.foldl (fun a x => a ++ optArr (Bgp.redistribute r.config p pol mech x)) acc
    let recv : Array Route := r.bgpLinks.foldl (init := #[]) fun acc l =>
      match network.routers[l.sender]? with
      | none => acc
      | some k =>
        (U.getD l.sender #[]).foldl (init := acc) fun a x =>
          let imp (e : EvalM (Option Route)) : Array Route := match e with
            | .ok (some y) => optArr (Bgp.importRoute r.config l.session y)
            | _ => #[]
          let a := a ++ imp (Bgp.exportRoute k.config l.session.reverse x)
          if x.isBgpRoute then a else
            a ++ imp (Bgp.exportMainRibRoute k.config l.session.reverse x fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?)
    addNew Ui ((red ++ recv).filter (fun y => blk y.network))

def init0 : Array (Array Route) :=
  network.routers.map fun r => r.base.filter (fun y => blk y.network)

def iterN : Nat → Array (Array Route)
  | 0 => init0
  | n + 1 => round (iterN n)

def Utab : Array (Array Route) := iterN 8

def U (i : Nat) : Array Route := Utab.getD i #[]

end FatTree.Open.K12.Sol

namespace FatTree.Open.K12.Sol

/-- The index of a router by its hostname. -/
def idx (s : String) : Nat := ((network.find? s).map (·.val)).getD 0

def oIdx : Nat := idx "edge0_0"

/-- For the edge router `i`, six link-disjoint paths from `edge0_0` to it, one through each
aggregation plane. -/
def pathsOf (i : Nat) : List (List Nat) :=
  match ((List.range 12).flatMap fun p => (List.range 6).map fun x => (p, x)).find?
      (fun (p, x) => idx s!"edge{p}_{x}" == i) with
  | none => []
  | some (p, _) => (List.range 6).map fun j =>
    if p = 0 then [oIdx, idx s!"aggr0_{j}", i]
    else [oIdx, idx s!"aggr0_{j}", idx s!"core{6 * j}", idx s!"aggr{p}_{j}", i]

end FatTree.Open.K12.Sol
