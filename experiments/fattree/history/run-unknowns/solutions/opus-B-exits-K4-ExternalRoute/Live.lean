import experiments.fattree.runs.trial.VC

/-!
# Facts for the CB-roots and CB-edges
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning FatTree.Abs FatTree.Comm

/-! ## The prefix list `FABRIC` refuses external prefixes -/

theorem wildcard_and {a w m : UInt32} (h : (a ||| m) = (w ||| m)) : (a &&& ~~~m) = (w &&& ~~~m) := by
  have h2 : (a ||| m) &&& ~~~m = (w ||| m) &&& ~~~m := by rw [h]
  simp only [← UInt32.toBitVec_inj, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
    BitVec.and_or_distrib_right] at h2 ⊢
  simpa using h2

/-- A line of a prefix list that permits only prefixes inside a block of the fabric. -/
def lineInFabric (line : RouteFilterLine) : Bool :=
  line.action != .permit || fabricBlocks.any fun q =>
    line.ipWildcard.wildcardMask == ~~~(netmask q.len) &&
      (line.ipWildcard.ip.bits &&& netmask q.len) == q.addr.bits && decide (q.len.val ≤ line.lengthRange.lo)

def fabricOk (c : Configuration) : Bool :=
  match c.routeFilterLists.find? "FABRIC" with
  | some l => l.lines.all lineInFabric
  | none => true

theorem fabric_ok : (List.finRange network.size).all (fun v => fabricOk network.routers[v].config) = true := by
  native_decide

theorem fabOf_false {p : Prefix} (hp : External p) (v : Fin network.size) :
    fabOf network.routers[v].config p = false := by
  have h := List.all_eq_true.mp fabric_ok v (List.mem_finRange v)
  unfold fabricOk at h
  unfold fabOf
  split
  · rename_i l hl
    rw [hl] at h
    simp only [Array.all_eq_true'] at h
    unfold RouteFilterList.permits
    split
    · rename_i line hline
      have hmem := Array.mem_of_find?_eq_some hline
      have hm := Array.find?_some hline
      simp only [Bool.and_eq_true] at hm
      have hin := h line hmem
      simp only [lineInFabric, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hin
      rcases hin with hne | ⟨q, hq, ⟨hmask, hip⟩, hlen⟩
      · cases hact : line.action <;> simp_all
      · exfalso
        have hc := hp q hq
        have hw := wildcard_and (show (p.addr.bits ||| line.ipWildcard.wildcardMask) =
          (line.ipWildcard.ip.bits ||| line.ipWildcard.wildcardMask) by
            simpa [IpWildcard.containsIp] using hm.1)
        rw [hmask] at hw
        simp only [UInt32.not_not] at hw
        have hl2 := hm.2
        simp only [SubRange.contains, Bool.and_eq_true, decide_eq_true_eq] at hl2
        simp only [Prefix.containsPrefix, Prefix.containsIp] at hc
        have h1 : decide (q.len ≤ p.len) = true := by
          simp only [decide_eq_true_eq, Fin.le_def]; omega
        rw [h1, hw, hip] at hc
        simp at hc
    · rfl
  · rfl

/-! ## Routes that get through -/

theorem import_live {c : Configuration} {s : Bgp.Session} {x : Route} {P : List Community}
    {named : List (String × Bool)}
    (hn : ∀ nm b l, named.lookup nm = some b → c.routeFilterLists.find? nm = some l →
      l.permits x.network = b)
    (hP : ∀ z ∈ T, x.communities.contains z = P.contains z)
    (hout : useOutputAttributesFor c = false) (hb : x.bgp.isSome = true)
    (has : Bgp.AsPath.containsAs x.asPath s.localAs = false) {ip : Ip} (hnh : x.nextHopIp? = some ip)
    {pi : RoutingPolicy} (hpi : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pi)
    {L : Option (Array Community)} (habs : absProcess (absIn c P named) pi = some (true, L))
    {o : Option Route} (him : Bgp.importRoute c s x = .ok o) :
    ∃ y, o = some y ∧ y.network = x.network ∧ y.nextHop = .ip ip := by
  unfold Bgp.importRoute at him
  cases hbx : x.bgp with
  | none => rw [hbx] at hb; cases hb
  | some attrs =>
    simp only [hbx] at him
    have has' : Bgp.AsPath.containsAs attrs.asPath s.localAs = false := by
      simpa [Route.asPath, hbx] using has
    rw [if_neg (by simp [has'])] at him
    simp only [hnh, hpi] at him
    obtain ⟨o', ho, him⟩ := bind_ok him
    have hs := process_sound (ctxOk_of rfl (by simp [Bgp.policyContext, hout]) rfl
      (fun z hz => hP z hz) hn) (by simp) ho habs
    have onet := process_network ho
    simp only [pure, Except.pure, Except.ok.injEq] at him
    rw [hs.1] at him
    simp only [if_true] at him
    exact ⟨_, him.symm, onet, by rw [hs.2.2.2.2.1]⟩

theorem preExport_some {s : Bgp.Session} {r : Route} (hb : r.bgp.isSome = true)
    (hebgp : s.isEbgp = true) (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hne : r.communities.contains Bgp.noExport = false)
    (hna : r.communities.contains Bgp.noAdvertise = false) :
    ∃ pre, Bgp.preExport s r = some pre := by
  cases hbr : r.bgp with
  | none => rw [hbr] at hb; cases hb
  | some attrs =>
    have hne' : attrs.communities.contains Bgp.noExport = false := by
      simpa [Route.communities, hbr] using hne
    have hna' : attrs.communities.contains Bgp.noAdvertise = false := by
      simpa [Route.communities, hbr] using hna
    unfold Bgp.preExport Bgp.preExport.reflectedClusterList
    simp [hbr, hebgp, hmode, hne', hna', Bgp.allowAsPathOut, guard, failure]

theorem export_live {c : Configuration} {s : Bgp.Session} {r0 : Route} {P : List Community}
    (hP : ∀ x ∈ T, r0.communities.contains x = P.contains x)
    (hout : useOutputAttributesFor c = false) (hb : r0.bgp.isSome = true)
    (hebgp : s.isEbgp = true) (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hne : r0.communities.contains Bgp.noExport = false)
    (hna : r0.communities.contains Bgp.noAdvertise = false) {pe : RoutingPolicy}
    (hpe : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pe)
    {L : Option (Array Community)} (habs : absProcess (absIn c P) pe = some (true, L))
    {o : Option Route} (hex : Bgp.exportRoute c s r0 = .ok o) : ∃ x, o = some x := by
  obtain ⟨pre, hpre⟩ := preExport_some hb hebgp hmode hne hna
  obtain ⟨_, _, pb, _, _, _⟩ := preExport_facts hpre
  unfold Bgp.exportRoute at hex
  simp only [hpre, hpe] at hex
  obtain ⟨o', ho, hex⟩ := bind_ok hex
  have hs := process_sound (ctxOk_of rfl (by simp [Bgp.policyContext, hout]) rfl
    (fun y hy => hP y hy)) pb ho habs
  rw [hs.1] at hex
  simp only [Bool.not_true, Bool.false_eq_true, if_false, pure, Except.pure, Except.ok.injEq] at hex
  exact ⟨_, hex.symm⟩

/-- A router sends, over a session without add-path that advertises inactive routes, the export
of each best path. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hai : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hai, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Exits.K4
