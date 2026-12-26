import experiments.fattree.runs.trial.Wan

/-!
# Facts about the fat tree with 4 pods, by evaluation
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree

theorem size_eq : N.size = 20 := by native_decide

theorem stepCheck_ok : LeanBatfish.NF2.Model.Network.stepCheck N = true := by native_decide

theorem fwd_ok : ∀ i : Fin N.size, fwdRouterB N.routers[i] = true := by native_decide

theorem index_eq : ∀ i : Fin N.size, N.routers[i].index = i.val := by native_decide

/-- What every router is like. -/
def routerShape (r : Router) : Bool :=
  !useOutputAttributesFor r.config && r.announcements.isEmpty && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.base.all (fun b => fabricBlocks.any (·.containsPrefix b.network)) &&
  r.config.exportBgpFromBgpRib &&
  (match r.config.routeFilterLists.find? "FABRIC" with
    | some l => fabricList l
    | none => true)

theorem shape_ok : ∀ i : Fin N.size, routerShape N.routers[i] = true := by native_decide

/-- What every BGP session is like. -/
def linkShape (l : BgpLink) : Bool :=
  decide (l.sender < 20) && l.session.reverse.localEnd.af.capabilities.sendCommunity &&
  l.session.reverse.isEbgp && !l.session.reverse.additionalPaths &&
  l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
  l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut == .always && l.session.isEbgp

theorem links_ok : ∀ i : Fin N.size, N.routers[i].bgpLinks.all linkShape = true := by native_decide

theorem sess_ok : ∀ ms ∈ masks, ∀ i : Fin N.size, N.routers[i].bgpLinks.all (sessCheck ms i) = true := by
  native_decide

theorem wan_ok : ∀ ms ∈ masks, ∀ i : Fin N.size, N.routers[i].externalPeers.all (wanCheck ms i) = true := by
  native_decide

theorem external_cores : ∀ i : Fin N.size, N.routers[i].externalPeers.isEmpty = false → roleOf i = 2 := by
  native_decide


/-- In what `Kc` says, the first entries for the tenants and the external mark are theirs. -/
theorem Kc_find : ∀ ms ∈ masks, ∀ role ∈ [0, 1, 2],
    ((Kc ms role).find? (·.1 == externalTag)).map (·.2) = some true ∧
    ∀ t ∈ List.range 8, ((Kc ms role).find? (·.1 == tenantTag (t + 1))).map (·.2) = some (ms.getD t false) := by
  native_decide

theorem roleOf_mem (i : Nat) : roleOf i ∈ [0, 1, 2] := by
  unfold roleOf; split
  · simp
  · split <;> simp


theorem Kc_find2 : ∀ ms ∈ masks, ∀ role ∈ [0, 1, 2],
    ((Kc ms role).find? (·.1 == Bgp.noExport)).map (·.2) = some false ∧
    ((Kc ms role).find? (·.1 == Bgp.noAdvertise)).map (·.2) = some false := by
  native_decide

theorem core_iff : ∀ i : Fin N.size, (tier (hostOf N i) == some 2) = (roleOf i == 2) := by native_decide

theorem edge_iff : ∀ i : Fin N.size, (tier (hostOf N i) == some 0) = (roleOf i == 0) := by native_decide

theorem core_peers : ∀ i : Fin N.size, roleOf i = 2 → N.routers[i].externalPeers.isEmpty = false := by
  native_decide

/-- The base route on the link to a peer at `ip`. -/
def baseFor (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => !b.nonRouting && b.network == Prefix.make ip b.network.len

theorem wan_base : ∀ i : Fin N.size, N.routers[i].externalPeers.all
    (fun e => decide (4200000000 ≤ e.2.localAs) && baseFor N.routers[i] e.1) = true := by native_decide

theorem link_base : ∀ i : Fin N.size, N.routers[i].bgpLinks.all
    (fun l => baseFor N.routers[i] l.session.reverse.localIp) = true := by native_decide

/-- Every router below the cores has a live link from the tier above. -/
theorem live_links : ∀ i : Fin N.size, roleOf i ≠ 2 → N.routers[i].bgpLinks.any
    (fun l => roleOf l.sender == roleOf i + 1 && masks.all fun ms => liveCheck ms i l) = true := by
  native_decide

end FatTreeProof
