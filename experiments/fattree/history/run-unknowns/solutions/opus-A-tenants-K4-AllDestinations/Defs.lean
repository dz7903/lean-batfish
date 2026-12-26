import experiments.fattree.spec.tenants.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.StepOkX
import LeanBatfishLib

/-!
# Computed facts about the 4-pod fat tree

For a destination `d`: the routes each router can hold for `d` (`U`, a closure), and the
checks the proof runs on them.
-/

namespace FatTree.Tenants.K4.Trial

open LeanBatfish LeanBatfish.Model

/-! ## The routes for `d` each router can hold -/

def okOpt : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def addAll (U : Array Route) (xs : Array Route) : Array Route :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) U

def genPolicy (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- One round of the closure. -/
def round (N : Network) (d : Prefix) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r =>
    let Ur := U.getD r.index #[]
    let base := r.base.filter (·.network == d)
    let orig : Array Route := match r.bgp with
      | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => Ur.flatMap fun x => okOpt (Bgp.redistribute r.config p pol mech x)
          | none => #[]
      | none => #[]
    let recv := r.bgpLinks.flatMap fun l =>
      match N.routers[l.sender]? with
      | some k => (U.getD l.sender #[]).flatMap fun x =>
          let s := l.session.reverse
          let e1 := okOpt (Bgp.exportRoute k.config s x)
          let e2 := if x.isBgpRoute then #[] else
            okOpt (Bgp.exportMainRibRoute k.config s x (genPolicy k))
          (e1 ++ e2).flatMap fun e => okOpt (Bgp.importRoute r.config l.session e)
      | none => #[]
    addAll Ur (base ++ orig ++ recv)

def closure (N : Network) (d : Prefix) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n+1, U => let U' := round N d U; if U' == U then U else closure N d n U'

def Utab (d : Prefix) : Array (Array Route) :=
  closure network d 50 (Array.replicate network.size #[])

def U (d : Prefix) (k : Nat) : Array Route := (Utab d).getD k #[]

/-- The table, as a function. -/
def Uof (T : Array (Array Route)) (k : Nat) : Array Route := T.getD k #[]

def blk (d : Prefix) : Prefix → Bool := fun q => q == d

def noMenu : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Checks independent of the destination -/

/-- What `bgpCandidates_admin` needs, with distance 20. -/
def adminB (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  r.bgp.any (fun p => p.aggregates.isEmpty) &&
  r.bgpLinks.all fun l => decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

/-- Checks on each router that do not depend on the destination. -/
def routerB (i : Nat) (r : Router) : Bool :=
  r.index == i && fwdRouterB r && adminB r && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.bgpLinks.all fun l => decide (l.sender < network.size) && l.session.reverse.advertiseInactive &&
    !l.session.reverse.additionalPaths

def globalB : Bool :=
  network.stepCheckX && (List.finRange network.size).all fun i => routerB i network.routers[i]

/-! ## Checks for a destination -/

/-- The next hop of a route resolves through a base route of router `r`. -/
def nhB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate ||
      r.base.any fun b => !b.nonRouting && b.network == Prefix.make nh b.network.len
  | _ => true

/-- Every route for `d` that router `l.sender` may hold as a best path, sent over `l` to `r`, is
imported with a next hop that resolves. -/
def passes (T : Array (Array Route)) (d : Prefix) (r : Router) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | some k => (Uof T l.sender).all fun u => !(u.network == d) || (!u.nonRouting && decide (u.admin < 20)) ||
      match Bgp.exportRoute k.config l.session.reverse u with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => nhB r z
        | _ => false
      | _ => false
  | none => false

/-- The router originates `d`: it has a base route for `d`, and every main-RIB route for `d` it
may hold is redistributed into BGP. -/
def originB (T : Array (Array Route)) (d : Prefix) (r : Router) : Bool :=
  r.base.any (fun b => !b.nonRouting && b.network == d) &&
  match r.bgp with
  | some p => (Uof T r.index).all fun u => !(u.network == d) || u.nonRouting ||
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => !(okOpt (Bgp.redistribute r.config p pol mech u)).isEmpty
        | none => false
  | none => false

/-- Router `i` gets a route for `d`, through a chain of providers of length at most `fuel`. -/
def goodB (T : Array (Array Route)) (d : Prefix) : Nat → Nat → Bool
  | 0, i => match network.routers[i]? with
    | some r => originB T d r
    | none => false
  | fuel + 1, i => match network.routers[i]? with
    | some r => originB T d r || r.bgpLinks.any fun l => passes T d r l && goodB T d fuel l.sender
    | none => false

def destT (T : Array (Array Route)) (d : Prefix) : Bool :=
  network.routers.all (fun r => network.blockRouterCheck (blk d) (Uof T) noMenu r) &&
  (List.finRange network.size).all fun i =>
    !(FatTree.tier (FatTree.hostOf network i) == some 0) || goodB T d 5 i

def destB (d : Prefix) : Bool := destT (Utab d) d

end FatTree.Tenants.K4.Trial
