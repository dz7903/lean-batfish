import experiments.fattree.runs.trial.Inv

/-!
# Computed checks for liveness
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model FatTree

/-- The routing routes a router may offer its main RIB for the destination all have the same
preference. -/
def keyOkB (r : Router) (Ui : Array Route) : Bool :=
  let L := (r.base ++ Ui).filter (fun y => blk y.network && !y.nonRouting)
  L.all fun y => L.all fun y' => Rib.mainPreference y == Rib.mainPreference y'

/-- Every route for the destination is routing, or originated by the router itself. -/
def selfOkB (r : Router) (Ui : Array Route) : Bool :=
  Ui.all fun x => !blk x.network || !x.nonRouting ||
    (r.config.exportBgpFromBgpRib && (x.bgp.map (·.receivedFrom)) == some .self)

/-- The router's main RIB is made of its base routes and its BGP best paths. -/
def shapeOkB (r : Router) : Bool :=
  r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
    (r.bgp.map fun p => !(Bgp.ribSettings p).multipath).getD false

/-- Router `j` imports, from router `k`, every route for the destination `k` may hold, and the
next hop resolves through one of `j`'s base routes. -/
def linkOkB (N : Network) (j : Router) (k : Nat) : Bool :=
  match j.bgpLinks.find? (·.sender == k), N.routers[k]? with
  | some l, some kr => !l.session.reverse.additionalPaths && (U k).all fun x => !blk x.network || (!x.nonRouting && x.admin < 20) ||
      match Bgp.exportRoute kr.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute j.config l.session e with
        | .ok (some z) => match z.nextHop with
          | .ip nh => j.base.any fun c => !c.nonRouting && c.network == Prefix.make nh c.network.len
          | _ => true
        | _ => false
      | _ => false
  | _, _ => false

/-- Router `r` redistributes every routing route for the destination it may hold in its main
RIB, and its base has one. -/
def originOkB (r : Router) (Ui : Array Route) : Bool :=
  r.base.any (fun c => blk c.network && !c.nonRouting) &&
  match r.bgp with
  | some p => Ui.all fun y => !blk y.network || y.nonRouting ||
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech y with
          | .ok (some _) => true
          | _ => false
        | none => false
  | none => false

/-- The router each router learns the destination from (`edge0_0`, router 12, originates it). -/
def parentTab : Array Nat := #[12, 12, 8, 10, 8, 10, 8, 10, 0, 0, 1, 1, 12, 0, 2, 2, 4, 4, 6, 6]

/-- The depth of each router in the tree of `parentTab`. -/
def depthTab : Array Nat := #[1, 1, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 0, 2, 4, 4, 4, 4, 4, 4]

def origin : Nat := 12

/-- Every BGP candidate that routes has distance at least 20. -/
def adminOkB (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty && (r.bgp.map (·.aggregates.isEmpty)).getD false &&
  r.externalPeers.all (fun e => decide (20 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))) &&
  r.bgpLinks.all (fun l => decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)))

def liveCheckB (N : Network) (i : Nat) : Bool :=
  match N.routers[i]? with
  | none => false
  | some r =>
    keyOkB r (U i) && selfOkB r (U i) && shapeOkB r && adminOkB r &&
    (if i == origin then originOkB r (U i)
     else linkOkB N r (parentTab.getD i 0) &&
       decide (depthTab.getD (parentTab.getD i 0) 0 < depthTab.getD i 0))

end FatTree.Open.K4.Proof
