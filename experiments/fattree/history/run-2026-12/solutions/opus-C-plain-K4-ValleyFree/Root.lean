import experiments.fattree.runs.trial.Edge

/-!
# The CB-root of `edge0_0`: it selects its own route once it holds its connected route
-/

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- A route the router originates for the destination leaves a candidate from the same source,
and every originated route for the destination satisfies `R`. -/
theorem originated_cands {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands) {R : Route → Prop}
    (hR : ∀ name mech, (name, mech) ∈ bgpOrigination r.config p →
      ∀ pol, name.bind r.config.routingPolicies.find? = some pol → ∀ x ∈ old.main, ∀ y,
      Bgp.redistribute r.config p pol mech x = .ok (some y) → y.network = dst → R y)
    {name : Option String} {mech : OriginMechanism} (hm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) (hzn : z.network = dst) :
    ∃ y ∈ cands, ∃ z1, R z1 ∧ sourceKey y = sourceKey z1 := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hm
  -- `z` is originated.
  obtain ⟨zs, hzs⟩ := collect_each horig hm'
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hzo : z ∈ originated := by
    refine collect_mem horig hm' hzs (collect_mem hzs' (Array.mem_toList_iff.mpr hx)
      (zs := #[z]) (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp))
  obtain ⟨z1, hz1, hz1n⟩ := localBest_nonempty (p := p) hzo
  have hR1 : R z1 := by
    obtain ⟨⟨name', mech'⟩, hmem', zs', hf', hz1'⟩ := LeanBatfish.Reasoning.mem_collect horig (mem_localBest hz1)
    simp only [] at hf'
    split at hf'
    · simp [pure, Except.pure] at hf'; subst hf'; simp at hz1'
    · rename_i pol' hpol'
      obtain ⟨x', hx', ws, hws, hz1''⟩ := LeanBatfish.Reasoning.mem_collect hf' hz1'
      exact hR name' mech' hmem' pol' hpol' x' (Array.mem_toList_iff.mp hx') z1
        (mem_ret_toArray hws hz1'') (hz1n.trans hzn)
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ _) (Array.mem_append_left _ (Array.mem_append_left _ hz1))
  exact ⟨y, hy, z1, hR1, hyk⟩

theorem local_isBgp {r : Route} (h : Local r) : ∃ a, r.bgp = some a ∧ a.weight = 32768 ∧
    a.receivedFrom = .self ∧ r.nonRouting = true := by
  obtain ⟨a, hb, _, _, hnr, hw, _, _, _, _, hrf⟩ := h
  exact ⟨a, hb, hw, hrf, hnr⟩

/-- `edge0_0`'s own route beats every other candidate of its interface, on weight. -/
theorem local_beats (st : Bgp.RibSettings) {c s : Route} (hc : P 0 c) (hnc : ¬ Local c)
    (hs : Local s) (igp arr : Route → Nat) :
    Bgp.comparePreference st igp arr c s < 0 ∧ Bgp.comparePreference st igp arr s c > 0 := by
  obtain ⟨a, hsb, hsw, _, _⟩ := local_isBgp hs
  have hcw : (c.bgp.getD {}).weight = 0 ∧ (c.bgp.getD {}).isTrackableLocal = false := by
    rcases hc with ⟨hb, _⟩ | h | ⟨b, hb, _, _, _, _, hw, _, hm, _⟩
    · simp [hb, BgpAttrs.isTrackableLocal]
    · exact absurd h hnc
    · simp [hb, hw, hm, BgpAttrs.isTrackableLocal]
  have hbeat : Bgp.Beats s c := Or.inl (by simp [hsb, hsw, hcw.1])
  have hb := Bgp.prefCmp_of_beats hbeat
  refine ⟨?_, ?_⟩
  · rw [Bgp.comparePreference_eq_prefCmp st igp arr c s (by simp [hcw.2]) (by omega)]; exact hb.1
  · rw [Bgp.comparePreference_eq_prefCmp st igp arr s c (by simp [hcw.2]) (by omega)]; exact hb.2

/-- **The CB-root of `edge0_0`**: once it holds its connected route for the destination, its
update selects its own route. -/
theorem qs_root12 (v : Fin network.size) (hv : v.val = 12) (Y : network.system.States)
    (x : Input) (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) (hc : Qc v (Y v)) :
    Qs v (network.system.update v Y x) := by
  have hx' : x = #[] := hx
  have hinv := inv_update v Y x hx hY
  obtain ⟨st, p, heq, hst, hp, hm, hagg, hmain, cands, hcands, hbest⟩ := upd v Y x hx
  rw [heq] at hinv ⊢
  have hr0 : role v.val = 0 := by rw [hv]; rfl
  let Q12 : Route → Prop := fun y => P 0 y ∧ ∀ a, y.bgp = some a → a.receivedFrom = .self → Local y
  have hfits : Every (FitsP block Q12) cands := by
    refine bgpCandidates_fits (Q := Q12) (Pold := P (role v.val))
      (Pk := fun k => P (role k)) (M := fun _ _ => False)
      hcands (all_empty (Array.eq_empty_of_size_eq_zero (quiet_parts v).2.2.2.2.2.2.2.2.2.1))
      (all_empty hagg) ?_ ?_ ?_ ?_ ?_ ?_ (by simp [hx']) ?_ ?_
    · intro name mech hmem pol hpol y hy hin z hz _
      have hl := origination_local v hp hmem hpol hy hin hz
      exact ⟨Or.inr (Or.inl hl), fun _ _ _ => hl⟩
    · intro ip' s hmem
      have := Array.eq_empty_of_size_eq_zero (quiet_parts v).2.2.2.2.2.2.2.2.2.2.1
      rw [this] at hmem; simp at hmem
    · intro l' hl' k _
      exact (link_parts v l' (Array.mem_toList_iff.mpr hl')).2.2.1
    · intro l' hl' k _
      exact all_empty (Array.eq_empty_of_size_eq_zero
        (link_parts v l' (Array.mem_toList_iff.mpr hl')).2.2.2.1)
    · intro l' hl' k hk y hy hin
      refine (send_P v hl' hk y hy hin).mono fun z hz => ⟨hr0 ▸ hz.1, fun a ha hrf => ?_⟩
      obtain ⟨_, _, a', ha', hrf'⟩ := hz
      rw [ha] at ha'; cases ha'
      rw [hrf] at hrf'; cases hrf'
    · exact (Every.ofKeepsP (hY v).1).1
    · intro l' _; exact (Every.ofKeepsP (states_inv hY l'.sender).1).1
    · intro l' _; exact (Every.ofKeepsP (states_inv hY l'.sender).1).2.2.1
  -- Its own route is a candidate.
  obtain ⟨c, hcm, hcn, hcb, hcg, hcc⟩ := hc.2 hv
  have ho := orig12_parts v hv
  rw [hp] at ho
  simp only [Option.map_some, Option.some.injEq] at ho
  have hmem : (some "~BGP_REDISTRIBUTION_POLICY:default~", OriginMechanism.redistribute) ∈
      bgpOrigination network.routers[v].config p := by rw [ho]; simp
  have hc12 : network.routers[v].config = configAt snapshot 12 := by rw [config_eq v, hv]
  obtain ⟨pol, hpol⟩ : ∃ pol, (some "~BGP_REDISTRIBUTION_POLICY:default~").bind
      network.routers[v].config.routingPolicies.find? = some pol := by
    rw [hc12]; exact Option.isSome_iff_exists.mp pol12_some
  have hpol12 : pol = pol12 := by
    rw [hc12] at hpol
    simp only [Option.bind_some] at hpol
    simp [pol12, hpol]
  obtain ⟨o, horig, z, hoz, hzl⟩ := of_triple_ok (orig12 p c hcb hcg hcc hcn)
  subst hoz
  have hz : Bgp.redistribute network.routers[v].config p pol .redistribute c = .ok (some z) := by
    rw [hc12, hpol12]; exact horig
  have hzn : z.network = dst := (LeanBatfish.Reasoning.redistribute_network hz).trans hcn
  obtain ⟨y, hy, z1, hz1, hyk⟩ := originated_cands hcands (R := fun y => Local y ∧ y.network = dst)
    (fun name mech hm pol hpol x hx y hy _ => by
      have hxP : P (role v.val) x := (Every.ofKeepsP (hY v).1).1 x hx (inBlock_iff.mpr (by
        rw [← LeanBatfish.Reasoning.redistribute_network hy]; assumption))
      exact ⟨origination_local v hp hm hpol hxP (inBlock_iff.mpr (by
        rw [← LeanBatfish.Reasoning.redistribute_network hy]; assumption)) hy, by assumption⟩)
    hmem hpol hcm hz hzn
  simp only [sourceKey, Prod.mk.injEq] at hyk
  obtain ⟨hyn, hyrf, _⟩ := hyk
  obtain ⟨a1, ha1, _, hrf1, _⟩ := local_isBgp hz1.1
  rw [ha1] at hyrf
  have hyl : Local y := by
    cases hyb : y.bgp with
    | none => rw [hyb] at hyrf; cases hyrf
    | some ay =>
      rw [hyb] at hyrf
      simp only [Option.map_some, Option.some.injEq] at hyrf
      exact (hfits y hy (inBlock_iff.mpr (hyn.trans hz1.2))).2 ay hyb (hyrf.trans hrf1)
  have hyn' : y.network = dst := hyn.trans hz1.2
  have hsel : ∀ b ∈ st.bgpBest, b.network = dst → Local b := by
    rw [hbest]
    refine selectBgp_dominant ⟨y, hy, hyn', hyl⟩ fun c hc hcn hnc s _ _ hs igp arr => ?_
    exact local_beats _ (hfits c hc (inBlock_iff.mpr hcn)).1 hnc hs igp arr
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hbest] at hb
  have hbl := hsel b hb (hbn.trans hyn')
  obtain ⟨ab, hab, _, habrf, _⟩ := local_isBgp hbl
  refine ⟨fun y' hy' hin => ?_, fun y' hy' hin => by rw [hr0]; exact hsel y' hy' (inBlock_iff.mp hin),
    b, hb, hbn.trans hyn', Or.inr ⟨ab, hab, habrf⟩⟩
  rcases main_mem v hmain hy' (inBlock_iff.mp hin) with ⟨_, h1, h2, _⟩ | ⟨h1, h2⟩
  · rw [hr0]; exact Or.inr ⟨rfl, h1, h2⟩
  · obtain ⟨_, _, _, _, hnr⟩ := local_isBgp (hsel y' h1 (inBlock_iff.mp hin))
    rw [h2] at hnr; cases hnr

end FatTree.Plain.K4.Trial
