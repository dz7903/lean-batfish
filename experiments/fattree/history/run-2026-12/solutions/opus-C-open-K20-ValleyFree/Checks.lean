import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Decode
import experiments.fattree.runs.trial.Lemmas

/-!
# Facts about the topology and the configurations, by computation

None of these checks mentions a route of the interfaces: they are about the routers, their
sessions, their configured (connected, local) routes, and the residuals of their policies for
the destination.
-/

namespace FatTree.Open.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The index of `edge0_0`. -/
def originIdx : Nat := 300

def tierOfRole : Role → Nat
  | .origin | .podEdge | .edge => 0
  | .podAggr | .aggr => 1
  | .core => 2

/-- The bridge to the snapshot's configurations. -/
def chkCfg (k : Nat) (r : Router) : Bool :=
  decide (k < snapshot.configs.size) && uniqueHost snapshot (snapshot.configs[k]!.hostname) &&
  r.config.hostname == (configAt snapshot k).hostname && r.index == k

/-- Roles and tiers. -/
def chkRole (k : Nat) (r : Router) : Bool :=
  FatTree.tier r.config.hostname == some (tierOfRole (role k)) &&
  (role k == .origin) == (k == originIdx)

/-- Configured routes. -/
def chkBase (k : Nat) (r : Router) : Bool :=
  r.base.all (fun y => !blk y.network || (k == originIdx && y.bgp.isNone && !y.generated))

/-- Generated routes, OSPF and IS-IS: outside the block. -/
def chkLocal (r : Router) : Bool :=
  r.conditionalStatics.all (outsideB blk ·.network) &&
  r.vrf.generatedRoutes.all (outsideB blk ·.network) &&
  r.ospfLocal.all (outsideB blk ·.network) &&
  r.isisLocal1.all (outsideB blk ·.network) &&
  r.isisLocal2.all (outsideB blk ·.network) &&
  r.ospf.isNone && r.isis.isNone &&
  r.announcements.all (outsideB blk ·.network)

/-- The peers outside the network: their routes for the destination are refused. -/
def chkExt (r : Router) : Bool :=
  r.externalPeers.all (fun (_, s) => rejectsNet FatTree.dst r.config s)

/-- One BGP session. -/
def chkLink (k : Nat) (r : Router) (l : BgpLink) : Bool :=
  decide (l.sender < network.size) && decide (l.sender ≠ k) &&
  !l.session.reverse.additionalPaths &&
  l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
  r.base.any fun y => !y.nonRouting && !y.nonForwarding && y.admin == 0 && y.metric == 0 &&
    y.network == Prefix.make l.session.remoteIp y.network.len

/-- The BGP sessions. -/
def chkLinks (k : Nat) (r : Router) : Bool := r.bgpLinks.all (chkLink k r)

/-- The origination of the destination. -/
def chkOrig (k : Nat) (c : Configuration) (name : Option String) : Bool :=
  match name.bind c.routingPolicies.find? with
  | some pol => if k == originIdx then decide (resolvePolicy (ciOf c) pol = treeO)
      else redistRejects c pol
  | none => true

/-- The BGP process. -/
def chkProc (k : Nat) (r : Router) : Bool :=
  match r.bgp with
  | some p =>
    p.aggregates.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath &&
    (bgpOrigination r.config p).all fun (name, _) => chkOrig k r.config name
  | none => false

/-- `edge0_0`'s connected route for the destination. -/
def connRoute (y : Route) : Bool :=
  y.network == FatTree.dst && y.protocol == .connected && y.bgp.isNone && !y.nonRouting &&
    y.admin == 0 && y.metric == 0 && !y.generated

def chkConn (k : Nat) (r : Router) : Bool :=
  r.config.exportBgpFromBgpRib &&
  (k != originIdx || (r.base.any connRoute &&
    match r.bgp with
    | some p => (p.redistributionPolicy.bind r.config.routingPolicies.find?).isSome
    | none => false))

/-- The checks of router `k`. -/
def routerOk (k : Nat) : Bool :=
  let r := network.routers[k]!
  chkCfg k r && chkRole k r && chkBase k r && chkLocal r && chkExt r && chkLinks k r &&
    chkProc k r && chkConn k r

theorem size_eq : network.size = 500 := by native_decide

theorem routers_ok : (List.range 500).all routerOk = true := by native_decide

theorem routerOk_of (v : Fin network.size) : routerOk v = true := by
  have := List.all_eq_true.mp routers_ok v (List.mem_range.mpr (size_eq ▸ v.isLt))
  exact this

theorem step_check : network.stepCheck = true := by native_decide

/-- The regexes of the interfaces. -/
theorem regexes_ok :
    (reE.dropEmpty.repFree && reE.dropEmpty.anchorsSafe && reA.dropEmpty.repFree &&
      reA.dropEmpty.anchorsSafe && reCA.dropEmpty.repFree && reCA.dropEmpty.anchorsSafe &&
      reBCA.dropEmpty.repFree && reBCA.dropEmpty.anchorsSafe) = true := by native_decide

/-- The interfaces of the roles other than `origin` hold no route with an empty AS path. -/
theorem regexes_nonempty :
    (!reE.find "" && !reA.find "" && !reCA.find "" && !reBCA.find "") = true := by native_decide

theorem regexes_ds :
    (Cre.incl (findCre reE) dsCre && Cre.incl (findCre reA) dsCre &&
      Cre.incl (findCre reCA) dsCre && Cre.incl (findCre reBCA) dsCre) = true := by native_decide

def allowE : Nat → Option (List Nat) | 1 => some [0] | _ => none
def allowA : Nat → Option (List Nat) | 2 => some [1, 0] | 5 => some [1, 1, 1, 1, 0] | _ => none
def allowCA : Nat → Option (List Nat)
  | 3 => some [2, 1, 0] | 6 => some [2, 1, 1, 1, 1, 0] | _ => none
def allowBCA : Nat → Option (List Nat)
  | 4 => some [1, 2, 1, 0] | 7 => some [1, 2, 1, 1, 1, 1, 0] | _ => none

theorem check_E : checkAll reE 1 1 allowE = true := by native_decide
theorem check_A_core : checkAll reA 2 5 allowA = true := by native_decide
theorem check_A_edge : checkAll reA 0 5 allowA = true := by native_decide
theorem check_CA : checkAll reCA 1 6 allowCA = true := by native_decide
theorem check_BCA : checkAll reBCA 0 7 allowBCA = true := by native_decide

end FatTree.Open.K20.Proof
