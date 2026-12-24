import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import LeanBatfishLib

/-!
# The routes for the destination each router may hold

`U v` is a finite list of routes, closed under what the routers originate, send and import
for the destination (`FatTree.dst`). It is computed by iteration and checked by
`Network.blockRouterCheck`.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model

def block (n : Prefix) : Bool := n == FatTree.dst

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

def optList : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- One round of the closure. -/
def grow (U : Array (Array Route)) : Array (Array Route) :=
  (List.range network.size).toArray.map fun i =>
    let r := network.routers[i]!
    let Ui := U[i]!
    let own := r.base.filter (block ·.network)
    let redis : Array Route := match r.bgp with
      | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => (Ui.filter (block ·.network)).flatMap fun x =>
              optList (Bgp.redistribute r.config p pol mech x)
          | none => #[]
      | none => #[]
    let recv : Array Route := r.bgpLinks.flatMap fun l =>
      let k := network.routers[l.sender]!
      (U[l.sender]!.filter (block ·.network)).flatMap fun x =>
        let e1 := match Bgp.exportRoute k.config l.session.reverse x with
          | .ok (some y) => optList (Bgp.importRoute r.config l.session y)
          | _ => #[]
        let e2 := if x.isBgpRoute then #[] else
          match Bgp.exportMainRibRoute k.config l.session.reverse x (fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?) with
          | .ok (some y) => optList (Bgp.importRoute r.config l.session y)
          | _ => #[]
        e1 ++ e2
    addNew (addNew (addNew Ui own) redis) recv

def iter : Nat → Array (Array Route)
  | 0 => (List.range network.size).toArray.map fun _ => #[]
  | n + 1 => grow (iter n)

def Utab : Array (Array Route) := iter 12

def U (i : Nat) : Array Route := Utab[i]!

def menu (_ : Nat) (_ : Ip) : Array Route := #[]

end FatTree.Open.K4.Sol
