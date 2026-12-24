import experiments.fattree.runs.trial.Cands

/-! The verification conditions of the CB-graph. -/

namespace FatTreeRF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

theorem inv_empty' {C : Ctx} {N : Network} (v : Fin N.size) : Inv C N v {} := by
  simp [Inv]

theorem inv_update' {C : Ctx} {N : Network} (hc : AllFacts C N) (hs : N.stepCheck = true)
    (v : Fin N.size) (Y : Fin N.size → RouterState) (hY : ∀ w, Inv C N w (Y w)) :
    Inv C N v (N.system.update v Y #[]) := by
  have info := stepInfo hc hs v Y
  generalize N.system.update v Y #[] = st at info
  obtain ⟨p, cands, hp, hcands, hsel⟩ := info.cands
  have h1 : st.bgp = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).1 :=
    congrArg Prod.fst hsel
  have h2 : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 :=
    congrArg Prod.snd hsel
  have hb : ∀ z ∈ st.bgp, z.network = FatTree.dst → GoodAt C N v z := fun z hz hzd =>
    (cand_dst hc Y hY v hp hcands (mem_selectBgp (Or.inl (h1 ▸ hz))) hzd).1
  have hbb : ∀ z ∈ st.bgpBest, z.network = FatTree.dst → GoodAt C N v z := fun z hz hzd =>
    (cand_dst hc Y hY v hp hcands (mem_selectBgp (Or.inr (h2 ▸ hz))) hzd).1
  refine ⟨hb, hbb, fun z hz hzd => ?_⟩
  obtain ⟨rs, hm, _, hrs⟩ := info.main
  rw [hm] at hz
  rcases hrs z (mem_mainRib hz) with h | h | h
  · exact Or.inr h
  · exact Or.inl (hb z h hzd)
  · exact Or.inl (hbb z h hzd)

theorem root_conn {C : Ctx} {N : Network} (hc : AllFacts C N) (hs : N.stepCheck = true)
    (v : Fin N.size) (Y : Fin N.size → RouterState) :
    Q C N v .conn (N.system.update v Y #[]) := by
  have info := stepInfo hc hs v Y
  generalize N.system.update v Y #[] = st at info
  obtain ⟨rs, hm, hbase, _⟩ := info.main
  exact ⟨⟨rs, hm⟩, fun b hb hz => hm ▸ mem_mainRib_zero (hbase b hb) hz⟩

/-- A route redistributed from the old main RIB gives a candidate of its network. -/
theorem originated_cand {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ originationPolicies r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x y : Route} (hx : x ∈ old.main) (hred : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ z ∈ cands, z.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hy : y ∈ originated := by
    obtain ⟨ws, hws⟩ := collect_each horig (x := (name, mech)) hnm
    refine collect_mem horig hnm hws ?_
    simp only [] at hws
    split at hws
    · rename_i hnone; rw [hpol] at hnone; cases hnone
    rename_i pol' hpol'
    rw [hpol] at hpol'; cases hpol'
    exact collect_mem hws (Array.mem_toList_iff.mpr hx) (zs := #[y])
      (by simp [hred, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨z1, hz1, hz1n⟩ := localBest_network (p := p) hy
  obtain ⟨z, hz, hzk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hz1))
  refine ⟨z, hz, ?_⟩
  have := congrArg Prod.fst hzk
  simp only [sourceKey] at this
  rw [this, hz1n]

theorem root_sel {C : Ctx} {N : Network} (hc : AllFacts C N) (hs : N.stepCheck = true)
    (v : Fin N.size) (hv : v.val = C.e0) (Y : Fin N.size → RouterState)
    (hY : ∀ w, Inv C N w (Y w)) (hown : Q C N v .conn (Y v)) :
    Q C N v .sel (N.system.update v Y #[]) := by
  have info := stepInfo hc hs v Y
  generalize N.system.update v Y #[] = st at info
  obtain ⟨p, cands, hp, hcands, hsel⟩ := info.cands
  have h2 : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 :=
    congrArg Prod.snd hsel
  obtain ⟨p', hp', hf⟩ := hc.router v
  rw [hp] at hp'; cases hp'
  have hr := hf.e0 hv
  unfold redistB at hr
  simp only [Bool.and_eq_true, Array.any_eq_true'] at hr
  obtain ⟨x, hxb, ⟨hxd, hxz⟩, hxr⟩ := hr.2
  split at hxr
  next pol hpol =>
    split at hxr
    next y hred =>
      have hyd : y.network = FatTree.dst := by simpa using hxr
      have hxm := hown.2 x hxb hxz
      have hnm : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
          originationPolicies N.routers[v].config p := by
        unfold originationPolicies; split <;> simp
      obtain ⟨z, hz, hzn⟩ := originated_cand hcands hnm hpol hxm hred
      refine ⟨?_, fun r hr hrd => ?_⟩
      · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hz
        exact ⟨b, h2 ▸ hb, hbn.trans (hzn.trans hyd)⟩
      · have := (cand_dst hc Y hY v hp hcands (mem_selectBgp (Or.inr (h2 ▸ hr))) hrd).2.1 hv
        rw [this]; simp
    all_goals simp at hxr
  all_goals simp at hxr

end FatTreeRF
