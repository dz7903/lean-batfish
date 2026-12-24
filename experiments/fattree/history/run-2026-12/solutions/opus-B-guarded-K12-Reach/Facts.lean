import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Generic

/-!
# Facts about the network, checked by computation

Stated for any network `N`, universe `U` and origin `o` (`AllFacts`); `allFacts_true`
evaluates them once on the fat tree.
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- Nothing comes from outside: no menus. -/
def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-- Some origination policy of the router redistributes `x`. -/
def redistOk (r : Router) (p : BgpProcess) (x : Route) : Bool :=
  (bgpOrigination r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => match Bgp.redistribute r.config p pol mech x with
      | .ok (some _) => true
      | _ => false
    | none => false

/-- What every router satisfies. -/
def routerFacts (N : Network) (U : Nat → Array Route) (r : Router) : Bool :=
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty
    | none => false) &&
  r.config.exportBgpFromBgpRib && r.config.keepsAdmin && r.announcements.isEmpty &&
  r.externalPeers.isEmpty &&
  r.bgpLinks.all (fun l => decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))) &&
  (peerIps r).all (coversB r.base) &&
  fwdRouterB r && N.blockRouterCheck dstBlock U menu0 r

/-- What the origin satisfies: it has a connected route for the destination, redistributes
every routing route for it it can hold, and every best-like route for it it can hold is its
own. -/
def originFacts (N : Network) (U : Nat → Array Route) (o : Nat) : Bool :=
  match N.routers[o]? with
  | some r => match r.bgp with
    | some p => r.base.any (fun c => dstBlock c.network && !c.nonRouting) &&
        (U o).all (fun x => !dstBlock x.network || x.nonRouting || redistOk r p x) &&
        (U o).all (fun x => !dstBlock x.network || !bestLike x ||
          (x.bgp.map (·.receivedFrom)) == some .self)
    | none => false
  | none => false

def indexFacts (N : Network) : Bool :=
  (List.range N.size).all fun i => (N.routers[i]?.map (·.index)) == some i

/-- Every router's `reach` is derived from the roots along the edges, in 8 rounds. -/
def connFacts (N : Network) (U : Nat → Array Route) (o : Nat) : Bool :=
  (List.finRange N.size).all fun v => decide ((v, Idx.reach) ∈ closure (cbRoots N o) (cbEdges N U) 8)

def allFacts (N : Network) (U : Nat → Array Route) (o : Nat) : Bool :=
  N.stepCheck && N.routers.all (routerFacts N U) && originFacts N U o && indexFacts N &&
    connFacts N U o

theorem allFacts_true : allFacts network U e00 = true := by native_decide

end FatTree.Guarded.K12
