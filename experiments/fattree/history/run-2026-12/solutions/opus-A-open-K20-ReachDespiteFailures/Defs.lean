import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the proof

`UA`: for each router, a finite list of routes for the destination that over-approximates
what the router can ever hold for it: the closure, from what `edge0_0` holds, of export
followed by import over every session (mirroring `sendFitsB`).
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model

/-- The block of the destination. -/
def dstB (p : Prefix) : Bool := p == FatTree.dst

def addImp (c : Configuration) (s' : Bgp.Session) (acc : Array Route) :
    EvalM (Option Route) → Array Route
  | .ok (some y) => match Bgp.importRoute c s' y with
    | .ok (some z) => if acc.contains z then acc else acc.push z
    | _ => acc
  | _ => acc

def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    r.bgpLinks.foldl (init := U.getD i #[]) fun acc l =>
      match N.routers[l.sender]? with
      | none => acc
      | some k => (U.getD l.sender #[]).foldl (init := acc) fun acc x =>
        let acc := addImp r.config l.session acc (Bgp.exportRoute k.config l.session.reverse x)
        if x.isBgpRoute then acc else
        addImp r.config l.session acc (Bgp.exportMainRibRoute k.config l.session.reverse x fun g =>
          (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
            gr.attributePolicy.bind k.config.routingPolicies.find?)

/-- What `edge0_0` (router 300) holds for the destination: its connected route and what it
redistributes of it. -/
def origin (N : Network) : Array Route :=
  let r := N.routers[300]!
  match r.bgp with
  | none => #[]
  | some p => match p.redistributionPolicy.bind r.config.routingPolicies.find? with
    | none => #[]
    | some pol => (r.base.filter (dstB ·.network)) ++ (r.base.filterMap fun x =>
       match Bgp.redistribute r.config p pol .redistribute x with
       | .ok (some y) => if dstB y.network then some y else none
       | _ => none)

def U0 (N : Network) : Array (Array Route) := (Array.replicate N.size #[]).set! 300 (origin N)

def iter (N : Network) : Nat → Array (Array Route)
  | 0 => U0 N
  | n+1 => stepU N (iter N n)

def UA : Array (Array Route) := iter network 6

def U (i : Nat) : Array Route := UA.getD i #[]

end FatTree.Open.K20.Trial
