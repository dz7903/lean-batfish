import experiments.fattree.runs.trial.Edge
import experiments.fattree.runs.trial.LocalBest

/-! # The CB-root at `edge0_0`: it selects the route it originates -/

namespace FatTree.Plain.K12.Proof

set_option maxRecDepth 100000

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

theorem size_gt : 108 < network.size := by
  have := allFacts_parts.2.1
  omega

def e00 : Fin network.size := ⟨108, size_gt⟩

def e00BaseOf (r : Router) : Bool :=
  r.base.any fun c => c.network == FatTree.dst && c.bgp.isNone && c.protocol == .connected &&
    !c.nonRouting && c.admin == 0 && c.metric == 0 && !c.generated

theorem e00Base_ok : e00BaseOf (network.routers[e00.val]'e00.isLt) = true := by native_decide

theorem e00_base : ∃ c ∈ (network.routers[e00.val]'e00.isLt).base, c.network = FatTree.dst ∧
    c.bgp = none ∧ c.protocol = .connected ∧ c.nonRouting = false ∧ c.admin = 0 ∧ c.metric = 0 ∧
    c.generated = false := by
  have h := e00Base_ok
  unfold e00BaseOf at h
  obtain ⟨c, hc, hcc⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hcc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hcc
  exact ⟨c, hc, h1, h2, h3, h4, h5, h6, h7⟩

theorem nonRouting_of_mem_mainRib {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at hy
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

set_option maxHeartbeats 2000000 in
theorem redistPolicy (p : BgpProcess) (hp : (network.routers[e00.val]'e00.isLt).bgp = some p) :
    p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
      p.independentNetworkPolicy = none := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -⟩ := facts_parts e00
  have hexp := exportFromRib e00
  rw [hp] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have h2 := h.2
  unfold bgpOrigination at h2
  rw [if_pos hexp] at h2
  simp only [originList, List.cons.injEq, Prod.mk.injEq, and_true] at h2
  exact ⟨h2.1, h2.2⟩

set_option maxHeartbeats 4000000 in
/-- What `edge0_0` originates: routes of its interface, received from itself. -/
theorem originated_ok {p : BgpProcess} (hp : (network.routers[e00.val]'e00.isLt).bgp = some p)
    {old : RouterState} (hold : Every (FitsP blk (P e00)) old.main) {o : Route}
    (ho : o ∈ old.main) {name : Option String} {mech : OriginMechanism}
    (hmem : (name, mech) ∈ (if (network.routers[e00.val]'e00.isLt).config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]))
    {pol : RoutingPolicy}
    (hpol : name.bind (network.routers[e00.val]'e00.isLt).config.routingPolicies.find? = some pol)
    {z : Route} (hz : Bgp.redistribute (network.routers[e00.val]'e00.isLt).config p pol mech o =
      .ok (some z)) (hzn : z.network = FatTree.dst) :
    Iface .e00 z ∧ ∃ a, z.bgp = some a ∧ a.receivedFrom = .self := by
  obtain ⟨h1, h2⟩ := redistPolicy p hp
  rw [if_pos (exportFromRib e00), h1, h2] at hmem
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [config_eq e00, show e00.val = 108 from rfl] at hpol hz
    simp only [Option.bind_some] at hpol
    rw [polE00_eq] at hpol
    cases hpol
    cases hob : o.isBgpRoute with
    | true => rw [redistribute_bgpRoute hob] at hz; cases hz
    | false =>
      have hon : o.network = FatTree.dst := by
        rw [← hzn, LeanBatfish.Reasoning.redistribute_network hz]
      have hoI : Iface .e00 o := by
        have := hold o ho (inBlock_iff.mpr hon)
        have hr : role e00.val = .e00 := (role_e00_iff e00).mpr rfl
        unfold P at this
        rw [hr] at this
        exact this
      have hb : o.bgp = none := by
        cases h : o.bgp with
        | none => rfl
        | some a =>
          have := (hoI.2 a h).1
          simp [Route.isBgpRoute, h, this] at hob
      obtain ⟨hg, hm⟩ := hoI.1 hb
      exact of_triple (origin_vc _ p useOutput_e00 o hon hb hg hm) hz z rfl
  · simp at hpol

set_option maxHeartbeats 8000000 in
/-- **The CB-root at `edge0_0`**: once its main RIB holds its connected routes, an update of
`edge0_0` selects the route it originates for the destination. -/
theorem e00_root (Y : network.system.States) (x : Input) (hx : FatTree.Quiet network e00 x)
    (hY : ∀ w, Inv w (Y w)) (hown : ConnQ e00 (Y e00)) :
    DstQ e00 (network.system.update e00 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step e00 Y hx
  have hinv := inv_update e00 Y x hx hY
  rw [heq] at hinv ⊢
  have hidx := (facts_parts e00).1
  have hρ : role e00.val = .e00 := (role_e00_iff e00).mpr rfl
  obtain ⟨p, hp, -, -⟩ := bgp_some e00
  have hc := blockRouter e00
  obtain ⟨c0, hc0, hc0n, hc0b, hc0p, hc0nr, hc0a, hc0m, hc0g⟩ := e00_base
  have hc0main : c0 ∈ (Y e00).main := (hown c0 hc0 hc0nr hc0a hc0m).1
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hst
  rw [hidx, states_eq Y e00] at hbgp
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest =
      (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y e00).main) (Y e00).bgp cands).2 :=
    congrArg Prod.snd hres
  have hold : KeepsBlockP blk (P (network.routers[e00.val]'e00.isLt).index) (Y e00) := by
    rw [hidx]; exact hY e00
  have hfit := bgpCandidates_blockP hp hcands hc.bgp hold
    (by intro a ha; have hx' : x = #[] := hx; rw [hx'] at ha; simp at ha)
    (fun l _ => states_inv hY _)
  have hIface : ∀ c ∈ cands, c.network = FatTree.dst → Iface .e00 c := by
    intro c hc' hcn
    have := hfit c hc' (inBlock_iff.mpr hcn)
    unfold P at this; rw [hidx, hρ] at this; exact this
  -- The route `edge0_0` originates is a candidate.
  have hc2 := hcands
  unfold Router.bgpCandidates at hc2
  obtain ⟨originated, horig, hc2⟩ := bind_ok hc2
  obtain ⟨_, _, hc2⟩ := bind_ok hc2
  obtain ⟨_, _, hc2⟩ := bind_ok hc2
  obtain ⟨_, _, hc2⟩ := bind_ok hc2
  obtain ⟨_, _, hc2⟩ := bind_ok hc2
  simp only [pure, Except.pure, Except.ok.injEq] at hc2
  obtain ⟨h1, -⟩ := redistPolicy p hp
  have hcfg := config_eq e00
  have hfind : (network.routers[e00.val]'e00.isLt).config.routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~" = some polLit := by
    rw [hcfg]; exact polE00_eq
  obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok
    (origin_some (network.routers[e00.val]'e00.isLt).config p (by rw [hcfg]; exact useOutput_e00)
      c0 hc0n hc0b hc0g hc0p)
  have hxmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if (network.routers[e00.val]'e00.isLt).config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hxmem
  have hzs' := hzs
  simp only [h1, Option.bind_some, hfind] at hzs'
  have hzmem : z ∈ originated := by
    refine collect_mem horig hxmem hzs ?_
    exact collect_mem hzs' (x := c0) (zs := #[z]) (Array.mem_toList_iff.mpr hc0main)
      (by rw [hcfg] at ho ⊢; simp [ho, bind, Except.bind, pure, Except.pure]) (by simp)
  -- `localBest` keeps a route for the destination, and so does `evictSameSource`.
  obtain ⟨o', ho', ho'n⟩ := localBest_has p hzmem
  rw [hzn] at ho'n
  have ho'ok : Iface .e00 o' ∧ ∃ a, o'.bgp = some a ∧ a.receivedFrom = .self := by
    obtain ⟨⟨name, mech⟩, hnm, ws, hws, ho'ws⟩ := LeanBatfish.Reasoning.mem_collect horig (mem_localBest ho')
    simp only [] at hws
    split at hws
    · simp [pure, Except.pure] at hws; subst hws; simp at ho'ws
    · rename_i pol hpol
      obtain ⟨x', hx', vs, hvs, ho'vs⟩ := LeanBatfish.Reasoning.mem_collect hws ho'ws
      exact originated_ok hp (Every.ofKeepsP (hY e00)).1 (Array.mem_toList_iff.mp hx') hnm hpol
        (mem_ret_toArray hvs ho'vs) ho'n
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ ho'))
  rw [hc2] at hy
  unfold sourceKey at hyk
  simp only [Prod.mk.injEq] at hyk
  have hyn : y.network = FatTree.dst := hyk.1.trans ho'n
  obtain ⟨ao, hao, haof⟩ := ho'ok.2
  let S : Route → Prop := fun r => ∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧ a.weight = 32768
  have hSy : S y := by
    have h2 := hyk.2.1
    rw [hao] at h2
    cases hyb : y.bgp with
    | none => rw [hyb] at h2; cases h2
    | some ay =>
      rw [hyb] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      rcases ((hIface y hy hyn).2 ay hyb).2.2.2.2 with h | h
      · exact ⟨ay, hyb, h.1, h.2.1⟩
      · exact absurd (h2.trans haof) h.2.2.2.2.1
  -- The originated route beats the others: a higher weight.
  have hSall : ∀ b ∈ st.bgpBest, b.network = FatTree.dst → S b := by
    rw [hbest]
    refine selectBgp_dominant ⟨y, hy, hyn, hSy⟩ ?_
    intro c hc hcn hnS s _ _ hSs igp arr
    obtain ⟨as, has, -, hws⟩ := hSs
    have hcw : (c.bgp.getD {}).weight = 0 ∧ (c.bgp.getD {}).isTrackableLocal = false := by
      cases hcb : c.bgp with
      | none => exact ⟨rfl, rfl⟩
      | some ac =>
        rcases ((hIface c hc hcn).2 ac hcb).2.2.2.2 with h | h
        · exact absurd ⟨ac, hcb, h.1, h.2.1⟩ hnS
        · simp [h.1, BgpAttrs.isTrackableLocal, h.2.2.2.2.2.1]
    have hb : Bgp.Beats s c := Or.inl (by rw [has, hcw.1]; simp [hws])
    have hpc := Bgp.prefCmp_of_beats hb
    refine ⟨?_, ?_⟩
    · rw [Bgp.comparePreference_eq_prefCmp _ igp arr c s (by simp [hcw.2]) (by omega)]
      exact hpc.1
    · rw [Bgp.comparePreference_eq_prefCmp _ igp arr s c (by simp [hcw.2]) (by omega)]
      exact hpc.2
  have hlen0 : ∀ b, S b → len b ≤ 0 := by
    intro b ⟨a, ha, hr, _⟩
    have : a.asPath = #[] := (LeanBatfish.AsPath.render_eq_empty_iff _).mp hr
    simp [len, ha, this, AsPath.length]
  refine ⟨?_, fun b hb hbn => by rw [hρ]; exact hlen0 b (hSall b hb hbn), ?_⟩
  · intro r' hr' hr'n
    have hI : Iface .e00 r' := by
      have := (Every.ofKeepsP hinv).1 r' hr' (inBlock_iff.mpr hr'n)
      unfold P at this; rw [hρ] at this; exact this
    cases hrb : r'.bgp with
    | none => exact Or.inl rfl
    | some a =>
      exfalso
      rw [hmain] at hr'
      rcases (hI.2 a hrb).2.2.2.2 with h | h
      · have := nonRouting_of_mem_mainRib hr'
        rw [h.2.2.2] at this; cases this
      · simp only [Array.append_assoc] at hr'
        have hnb := not_beaten_of_mem_mainRib hr' (Array.mem_append_left _ hc0) hc0nr
          (hc0n.trans hr'n.symm)
        simp [Rib.morePreferred, Rib.mainPreference, hc0a, h.2.2.2.1] at hnb
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y e00).main) (old := (Y e00).bgp) hy
    rw [← hbest] at hb
    rw [hyn] at hbn
    obtain ⟨a, ha, hr, hw⟩ := hSall b hb hbn
    refine ⟨b, hb, hbn, ⟨a, ha⟩, Or.inr ?_⟩
    have hbI : Iface .e00 b := by
      have := (Every.ofKeepsP hinv).2.2.1 b hb (inBlock_iff.mpr hbn)
      unfold P at this; rw [hρ] at this; exact this
    rcases (hbI.2 a ha).2.2.2.2 with h | h
    · simp [ha, h.2.2.1]
    · have : a.asPath = #[] := (LeanBatfish.AsPath.render_eq_empty_iff _).mp hr
      have h2 := h.2.2.1
      rw [this] at h2
      simp [AsPath.length] at h2

end FatTree.Plain.K12.Proof
