import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# The routes for the destination a router may hold

`possible N` over-approximates, for each router, the routes for `FatTree.dst` it may ever hold
in its main and BGP RIBs: a fixpoint of origination and of export then import over each
session. It is only computed; `Network.blockRouterCheck` checks it.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

/-- The block: the destination only. -/
def block (n : Prefix) : Bool := n == dst

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

def optArr : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- What router `r` gets from routes `xs` of router `k` over link `l`. -/
def recvFrom (r k : Router) (l : BgpLink) (xs : Array Route) : Array Route :=
  let s := l.session.reverse
  xs.foldl (init := #[]) fun acc x =>
    if !block x.network then acc else
    let viaRib := match Bgp.exportRoute k.config s x with
      | .ok (some y) => optArr (Bgp.importRoute r.config l.session y)
      | _ => #[]
    let viaMain := if x.isBgpRoute then #[] else
      match Bgp.exportMainRibRoute k.config s x (fun g =>
          (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
            gr.attributePolicy.bind k.config.routingPolicies.find?) with
      | .ok (some y) => optArr (Bgp.importRoute r.config l.session y)
      | _ => #[]
    acc ++ viaRib ++ viaMain

/-- What router `r` originates from routes `xs` of its own. -/
def originate (r : Router) (xs : Array Route) : Array Route :=
  match r.bgp with
  | none => #[]
  | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => xs.foldl (init := acc) fun acc x =>
        if block x.network then acc ++ optArr (Bgp.redistribute r.config p pol mech x) else acc
    | none => acc

/-- One round: what each router gets from the routes its neighbors newly hold (`D`). -/
def round (N : Network) (U D : Array (Array Route)) : Array (Array Route) × Array (Array Route) :=
  let res := N.routers.mapIdx fun i r =>
    let mine := U.getD i #[]
    let fromLinks := r.bgpLinks.foldl (init := originate r (D.getD i #[])) fun acc l =>
      match N.routers[l.sender]? with
      | some k => acc ++ recvFrom r k l (D.getD l.sender #[])
      | none => acc
    let fresh := fromLinks.foldl (fun a y => if mine.contains y || a.contains y then a else a.push y) #[]
    (mine ++ fresh, fresh)
  (res.map (·.1), res.map (·.2))

def initU (N : Network) : Array (Array Route) :=
  N.routers.map fun r => addNew #[] (r.base.filter (block ·.network))

def iter (N : Network) : Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, U, _ => U
  | n + 1, U, D => if D.all (·.isEmpty) then U else
    let (U', D') := round N U D
    iter N n U' D'

def possible (N : Network) : Array (Array Route) := iter N 30 (initU N) (initU N)

end FatTree.Trial
