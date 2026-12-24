import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ReachOrigin
import LeanBatfishLib

/-!
# Computed data for the proof of `FatTree.Open.K12.reach`

The block of networks the invariant tracks (the destination), the routes
each router may hold in it (`U`, a fixpoint computed by evaluation), and the checks that
`native_decide` settles.
-/

namespace FatTree.Open.K12.Proof

open LeanBatfish LeanBatfish.Model

/-- The block: the destination. -/
def block (p : Prefix) : Bool := p == dst


def emptyMenu : Nat → Ip → Array Route := fun _ _ => #[]

def addAll (acc : Array Route) (xs : Array Route) : Array Route :=
  xs.foldl (init := acc) fun acc x => if acc.contains x then acc else acc.push x

def optRoute : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

section
variable (N : Network)

/-- What router `r` may get in the block, given the routes `U` of all routers. -/
def growRouter (U : Array (Array Route)) (r : Router) : Array Route :=
  let own := U.getD r.index #[]
  let inb := own.filter (block ·.network)
  let base := r.base.filter (block ·.network)
  let redist : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => inb.flatMap fun x => optRoute (Bgp.redistribute r.config p pol mech x)
        | none => #[]
    | none => #[]
  let recv : Array Route := r.bgpLinks.flatMap fun l =>
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      ((U.getD l.sender #[]).filter (block ·.network)).flatMap fun x =>
        let ex := optRoute (Bgp.exportRoute k.config s x) ++
          (if x.isBgpRoute then #[] else optRoute (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?))
        ex.flatMap fun y => optRoute (Bgp.importRoute r.config l.session y)
    | none => #[]
  addAll own ((base ++ redist ++ recv).filter (block ·.network))

def growAll (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map (growRouter N U)

def fixU : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => let V := growAll N U; if V.map (·.size) == U.map (·.size) then U else fixU n V

/-- The routes in the block each router may hold. -/
def Utab : Array (Array Route) := fixU N 30 (N.routers.map fun _ => #[])

end

section
variable (N : Network) (Ut : Array (Array Route))

/-- The routes in the block router `i` may hold, from the table `Ut`. -/
def U (i : Nat) : Array Route := Ut.getD i #[]

/-! ## Checks -/

/-- The route `r` was originated by `edge0_0`, as a computation. -/
def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" ||
    match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false

/-- The import policy of session `s` first rejects the networks of a route-filter list that
contains the destination. -/
def wanRejectB (c : Configuration) (s : Bgp.Session) : Bool :=
  match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | some pol =>
    match pol.statements.toList with
    | [.ifThen (.matchPrefixSet (.named name)) ts _] =>
      (match ts.toList with
       | [.traceable inner] =>
         (match inner.toList with
          | [.static .returnFalse] => true
          | _ => false)
       | _ => false) &&
      (match c.routeFilterLists.find? name with
       | some l => l.permits dst
       | none => false)
    | _ => false
  | none => false

/-- The protocol of a route learned over a session. -/
abbrev learnedProto (s : Bgp.Session) : RoutingProtocol := if s.isEbgp then .bgp else .ibgp

/-- The checks on one router. -/
def routerCheck (i : Nat) (r : Router) : Bool :=
  r.index == i &&
  N.blockRouterCheck block (U Ut) emptyMenu r &&
  r.externalPeers.all (fun e => wanRejectB r.config e.2) &&
  r.config.keepsAdmin && r.announcements.isEmpty &&
  (match r.bgp with
   | some p => p.aggregates.isEmpty
   | none => false) &&
  r.bgpLinks.all (fun l => 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
  r.externalPeers.all (fun e => 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.isis.isNone && r.ospf.isNone &&
  r.base.all (fun c => c.nonRouting == false) &&
  r.base.all (fun c => c.nonForwarding == false) &&
  r.bgpLinks.all (fun l => decide (l.sender < N.size) &&
    r.base.any (fun c => c.admin == 0 && c.metric == 0 &&
      c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩)) &&
  (U Ut i).all (fun x => x.network != dst || fromOriginB x)

/-- The routes of the destination router `i` may select and send on. -/
def G (i : Nat) : Array Route :=
  (U Ut i).filter fun r => r.network == dst && (r.protocol == .bgp || r.protocol == .ibgp)

/-- Over link `l` of router `v`, every route of `G` of the sender gets through, with the
sender's address as next hop. -/
def linkOk (v : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | some k =>
    k.bgp.isSome && !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    (G Ut l.sender).all fun r =>
      match Bgp.exportRoute k.config l.session.reverse r with
      | .ok (some e) =>
        match Bgp.importRoute v.config l.session e with
        | .ok (some z) => decide (z.nextHop = .ip l.session.remoteIp)
        | _ => false
      | _ => false
  | none => false

end

/-- The index of `edge0_0`. -/
def e00 : Nat := 108

/-- `edge0_0` originates the destination from its connected route. -/
def originCheck (r : Router) : Bool :=
  r.config.hostname == "edge0_0" &&
  r.base.any (fun c => c.network == dst && c.admin == 0 && c.metric == 0) &&
  r.base.all fun y => y.network != dst ||
    match r.bgp with
    | some p => (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech y with
          | .ok (some z) => z.network == dst
          | _ => false
        | none => false
    | none => false

end FatTree.Open.K12.Proof
