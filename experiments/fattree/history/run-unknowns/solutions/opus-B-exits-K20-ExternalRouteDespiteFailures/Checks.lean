import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Prefixes

/-! # Facts about the network, by computation -/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model

/-- Every edge router ends four disjoint paths, for every list of tenants. -/
theorem allCerts_ok : allCerts = true := by native_decide

/-- No router has a session with itself. -/
theorem no_self : ((List.finRange n).all fun j =>
    (routerAt network j).bgpLinks.all (·.sender != j.val)) = true := by
  native_decide

/-- What crosses a link from a good route of its sender: a good route of the receiver, one
tier down, or nothing. -/
def linkOk (S : List Nat) (k j : Fin n) (l : BgpLink) : Bool :=
  match crossAbs S (tierOf k) j l with
  | none => false
  | some none => true
  | some (some κ2) => isDown k j && agreeK κ2 (kap S (tierOf j)) &&
      !asBlocked (tierOf j) l.session.remoteAs && asBlocked (tierOf j) l.session.localAs

def linksOk : Bool := links.all fun (k, j, l) => allS.all fun S => linkOk S k j l

theorem linksOk_ok : linksOk = true := by native_decide

/-- The sessions of the links: eBGP, sending standard communities, any AS path. -/
def sessOk (l : BgpLink) : Bool :=
  let s := l.session.reverse
  s.isEbgp && s.localEnd.af.capabilities.sendCommunity &&
    !s.localEnd.af.capabilities.sendExtendedCommunity &&
    s.localEnd.af.capabilities.allowRemoteAsOut == .always &&
    !s.additionalPaths && s.localEnd.peer.generatedRoutes.isEmpty

/-- The membership of `Kc` in an announcement of the WAN for the tenants `S`. -/
def kapW (S : List Nat) (c : Community) : Bool := (S.map tenantTag).contains c

/-- The checks on one router. -/
def routerOk (v : Fin n) : Bool :=
  let r := routerAt network v
  !Policy.useOutputAttributesFor r.config && r.config.routeFilterLists.all (rflOk ·.2) &&
  r.config.exportBgpFromBgpRib && r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone &&
  fwdRouterB r && r.bgpLinks.all sessOk &&
  -- The neighbors' and peers' addresses are on connected subnets.
  r.bgpLinks.all (fun l => r.base.any fun b => !b.nonRouting &&
    b.network == Prefix.make l.session.remoteIp b.network.len) &&
  r.externalPeers.all (fun e => r.base.any fun b => !b.nonRouting &&
    b.network == Prefix.make e.1 b.network.len) &&
  -- The base routes are in the fabric.
  r.base.all (fun b => fabricBlocks.any (·.containsPrefix b.network)) &&
  -- Only cores have peers outside, and what they import is good.
  (r.externalPeers.isEmpty || (isCoreB v && r.externalPeers.all fun (_, s) =>
    decide (4200000000 ≤ s.localAs) && allS.all fun S =>
      match absImport r.config s.localEnd.af.importPolicy (kapW S) with
      | some (some κ2) => agreeK κ2 (kap S 2)
      | _ => false))

theorem routers_ok : ((List.finRange n).all routerOk) = true := by native_decide


end FatTree.Exits.K20.Trial
