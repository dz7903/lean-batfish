import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib
import experiments.fattree.runs.trial.Lemmas

/-!
# Computed data for the proof: the routes each router may hold for the destination

`U i` over-approximates the routes for `FatTree.dst` that router `i` may ever hold: the closure
of its own routes under redistribution and export/import over every session.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model

/-- The block of the destination. -/
def blk (n : Prefix) : Bool := n == FatTree.dst

def optArr (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => #[y]
  | _ => #[]

def importOf (c : Configuration) (s : Bgp.Session) (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => optArr (Bgp.importRoute c s y)
  | _ => #[]

/-- One step of the closure. -/
def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r =>
    let cur := U.getD r.index #[]
    let base := r.base.filter (blk ·.network)
    let orig : Array Route := match r.bgp with
      | some p => ((bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => cur.flatMap fun x =>
              if blk x.network then optArr (Bgp.redistribute r.config p pol mech x) else #[]
          | none => #[])
      | none => #[]
    let recv : Array Route := r.bgpLinks.flatMap fun l =>
      match N.routers[l.sender]? with
      | some k => (U.getD l.sender #[]).flatMap fun x =>
          if blk x.network then
            let s := l.session.reverse
            importOf r.config l.session (Bgp.exportRoute k.config s x) ++
              (if x.isBgpRoute then #[] else importOf r.config l.session
                (Bgp.exportMainRibRoute k.config s x fun g =>
                  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                    gr.attributePolicy.bind k.config.routingPolicies.find?))
          else #[]
      | none => #[]
    dedup (cur ++ base ++ orig ++ recv)

def iterU (N : Network) : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | n + 1 => stepU N (iterU N n)

end FatTree.Open.K12.Trial

namespace FatTree.Open.K12.Trial
open LeanBatfish LeanBatfish.Model

/-- The closure, reached after 6 steps. -/
def Ufin : Array (Array Route) := iterU FatTree.Open.K12.network 7

def U (i : Nat) : Array Route := Ufin.getD i #[]

def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" ||
    match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false


abbrev N : Network := FatTree.Open.K12.network

/-- The level of a router in the liveness argument, by its hostname. -/
def lvlHost (h : String) : Nat :=
  if h == "edge0_0" then 0
  else if h.startsWith "aggr0_" then 1
  else if h.startsWith "core" then 2
  else if h.startsWith "edge0_" then 2
  else if h.startsWith "aggr" then 3
  else 4

def lvl (i : Nat) : Nat := lvlHost ((N.routers.getD i default).config.hostname)

/-- The index of `edge0_0`. -/
def root : Nat := 108

def wanB (r : Router) : Bool :=
  r.externalPeers.all fun (_, s) =>
    match s.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | some pol => refusesFirst r.config pol FatTree.dst
    | none => false

def baseB (r : Router) : Bool :=
  r.base.all fun b => b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.nonForwarding

def prefB (us : Array Route) : Bool :=
  us.all fun a => us.all fun b =>
    !(blk a.network && blk b.network && !a.nonRouting && !b.nonRouting) ||
      Rib.mainPreference a == Rib.mainPreference b

def shapeB (r : Router) : Bool :=
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
  r.announcements.isEmpty && r.config.keepsAdmin &&
  r.externalPeers.all (fun e => decide (1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))) &&
  r.bgpLinks.all (fun l => decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)))

def rootB (r : Router) : Bool :=
  match r.bgp with
  | some p => r.base.any fun b => blk b.network &&
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech b with
          | .ok (some y) => blk y.network
          | _ => false
        | none => false
  | none => false

/-- What router `r` makes of route `x` of `k`, sent over its link `l`: `k` keeps it for export,
exports it, `r` imports it, and its next hop is on a connected subnet of `r`. -/
def passB (r k : Router) (l : BgpLink) (x : Route) : Bool :=
  (!x.nonRouting || (k.config.exportBgpFromBgpRib && (x.bgp.map (·.receivedFrom)) == some .self)) &&
  match Bgp.exportRoute k.config l.session.reverse x with
  | .ok (some e) => match Bgp.importRoute r.config l.session e with
    | .ok (some z) => blk z.network && match z.nextHop with
      | .ip nh => r.base.any fun b => b.network == Prefix.make nh b.network.len
      | _ => false
    | _ => false
  | _ => false

def linkB (M : Network) (r : Router) (l : BgpLink) : Bool :=
  decide (lvl l.sender < lvl r.index) &&
  match M.routers[l.sender]? with
  | some k => !l.session.reverse.additionalPaths &&
      (U l.sender).all fun x => !blk x.network || (!x.nonRouting && x.admin == 0) || passB r k l x
  | none => false

def parentB (M : Network) (r : Router) : Bool := r.index == root || r.bgpLinks.any (linkB M r)

def rootOk (M : Network) : Bool := match M.routers[root]? with | some r => rootB r | none => false

def allChecks (M : Network) : Bool :=
  M.stepCheck &&
  M.routers.all (M.blockRouterCheck blk U (fun _ _ => #[])) &&
  Ufin.all (·.all fun r => !blk r.network || fromOriginB r) &&
  (List.range M.size).all (fun i => (M.routers.getD i default).index == i) &&
  M.routers.all wanB && M.routers.all baseB && Ufin.all prefB && M.routers.all shapeB &&
  rootOk M &&
  M.routers.all (parentB M) &&
  (List.range M.size).all (fun i => lvl i < 5)

end FatTree.Open.K12.Trial
