import experiments.fattree.runs.trial.Roots

/-! What `edge0_0` originates for the destination. -/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph LeanBatfish.Reasoning

theorem set_keeps_networks {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hnet : acc[i].network = r.network) :
    (∀ z ∈ acc, ∃ y ∈ acc.set! i r, y.network = z.network) ∧
      ∃ y ∈ acc.set! i r, y.network = r.network := by
  simp only [Array.set!_eq_setIfInBounds]
  have hr : r ∈ acc.setIfInBounds i r := by
    rw [Array.mem_iff_getElem]
    exact ⟨i, by simpa using hi, by simp [Array.getElem_setIfInBounds hi]⟩
  refine ⟨fun z hz => ?_, ⟨r, hr, rfl⟩⟩
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
  by_cases hij : i = j
  · subst hij; exact ⟨r, hr, hnet.symm⟩
  · refine ⟨(acc.setIfInBounds i r)[j]'(by simpa using hj), Array.getElem_mem _, ?_⟩
    rw [Array.getElem_setIfInBounds_ne hj hij]

def lbStep (p : BgpProcess) (acc : Array Route) (r : Route) : Array Route :=
  match Array.findIdx? (fun o => o.network == r.network &&
      (Option.map (fun x => x.originMechanism) o.bgp).getD OriginMechanism.learned ==
        (Option.map (fun x => x.originMechanism) r.bgp).getD OriginMechanism.learned) acc with
  | none => acc.push r
  | some i => if localBest.less p ((Option.map (fun x => x.originMechanism) r.bgp).getD
      OriginMechanism.learned) r acc[i]! = true then acc.set! i r else acc

theorem localBest_eq (p : BgpProcess) (rs : Array Route) :
    localBest p rs = rs.foldl (lbStep p) #[] := rfl

theorem lbStep_keeps (p : BgpProcess) (acc : Array Route) (r : Route) :
    (∀ z ∈ acc, ∃ y ∈ lbStep p acc r, y.network = z.network) ∧
      ∃ y ∈ lbStep p acc r, y.network = r.network := by
  unfold lbStep
  split
  · exact ⟨fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hfind
    obtain ⟨hi, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfind
    have hnet : acc[i].network = r.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
    split
    · exact set_keeps_networks hi hnet
    · exact ⟨fun z hz => ⟨z, hz, rfl⟩, ⟨acc[i], Array.getElem_mem _, hnet⟩⟩

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
  rw [localBest_eq]
  have := Array.foldl_induction (as := rs)
    (motive := fun k acc => ∀ j (hj : j < k) (hk : j < rs.size), ∃ y ∈ acc, y.network = rs[j].network)
    (init := #[]) (by intro j hj; omega) (f := lbStep p) (by
      intro i b ih j hj hk
      have hstep := lbStep_keeps p b rs[i]
      by_cases hji : j = i.val
      · subst hji; exact hstep.2
      · obtain ⟨z, hz, hzn⟩ := ih j (by omega) hk
        obtain ⟨y, hy, hyn⟩ := hstep.1 z hz
        exact ⟨y, hy, hyn.trans hzn⟩)
  exact this j hj hj

theorem cands_of_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x b : Route}
    (hx : x ∈ old.main) (hb : Bgp.redistribute r.config p pol mech x = .ok (some b)) :
    ∃ y ∈ cands, y.network = b.network := by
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
  obtain ⟨zs, hzs⟩ := collect_each horig hm'
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hbz : b ∈ zs := collect_mem hzs' (Array.mem_toList_iff.mpr hx) (zs := #[b])
    (by simp [hb, bind, Except.bind, pure, Except.pure]) (by simp)
  have hbo : b ∈ originated := collect_mem horig hm' hzs hbz
  obtain ⟨y, hy, hyn⟩ := localBest_network (p := p) hbo
  obtain ⟨y', hy', hy'k⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have : y'.network = y.network := congrArg Prod.fst hy'k
  rw [this, hyn]

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [Policy.process_protocol ho]; rfl
    · cases h

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol ≠ .connected := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals first
    | (subst h; simp; done)
    | (rename_i ho _; subst h; rw [Policy.process_protocol ho]; split <;> simp)

theorem cands_protocol {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) {y : Route} (hy : y ∈ cands) :
    y.protocol ≠ .connected := by
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, hx, hr⟩ | ⟨a, ha, _⟩ |
      ⟨l, hl, k, hk, xs, hxs, x, hx, hi⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hyy⟩
  · rw [redistribute_protocol hr]; simp
  · rw [hann] at ha; simp at ha
  · exact importRoute_protocol hi
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hyy
    rw [hagg] at ha; simp at ha

def redistOk (r : Router) (p : BgpProcess) (y : Route) : Bool :=
  (bgpOrigination r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => (optRoute (Bgp.redistribute r.config p pol mech y)).isSome
    | none => false

theorem optRoute_some {e : EvalM (Option Route)} {y : Route} (h : optRoute e = some y) :
    e = .ok (some y) := by
  unfold optRoute at h
  split at h <;> simp_all

theorem redistOk_spec {r : Router} {p : BgpProcess} {y : Route} (h : redistOk r p y = true) :
    ∃ name mech pol b, (name, mech) ∈ bgpOrigination r.config p ∧
      name.bind r.config.routingPolicies.find? = some pol ∧
      Bgp.redistribute r.config p pol mech y = .ok (some b) := by
  unfold redistOk at h
  obtain ⟨⟨name, mech⟩, hm, h⟩ := List.any_eq_true.mp h
  simp only [] at h
  split at h
  · rename_i pol hpol
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
    exact ⟨name, mech, pol, b, hm, hpol, optRoute_some hb⟩
  · cases h

theorem f_origin_bgp : ∀ i : Fin network.size, i.val = origin →
    network.routers[i].announcements = #[] ∧
    (network.routers[i].bgp.map (·.aggregates.isEmpty)) = some true := by native_decide

theorem f_origin_redist : ∀ i : Fin network.size, i.val = origin → ∀ y ∈ UD i.val,
    blockD y.network = true → y.nonRouting = false →
    (network.routers[i].bgp.map fun p => redistOk network.routers[i] p y) = some true := by
  native_decide

theorem f_origin_self : ∀ i : Fin network.size, i.val = origin → ∀ y ∈ UD i.val,
    blockD y.network = true → y.protocol ≠ .connected →
    y.bgp.map (·.receivedFrom) = some .self := by native_decide

theorem states_self (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y network.routers[v].index = Y v := by
  rw [f_index]; simp [Network.states, v.isLt]

theorem root_sel {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    (v : Fin network.size) (hv : v.val = origin) (hown : Q v .connD (Y v)) :
    Q v .sel (network.system.update v Y #[]) := by
  obtain ⟨y, hy, hyn, hyr⟩ := hown
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  have hinv := inv_step hY hst
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [states_self] at hbgp
  obtain ⟨hann, hagg⟩ := f_origin_bgp v hv
  obtain ⟨p, hp, hagg'⟩ := Option.map_eq_some_iff.mp hagg
  have hagg'' : p.aggregates = #[] := by simpa using hagg'
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hyb : blockD y.network = true := by simp [blockD, hyn]
  have hyU := memD_main (hY v) hy hyb
  have hred := f_origin_redist v hv y hyU hyb hyr
  rw [hp] at hred
  obtain ⟨name, mech, pol, b, hm, hpol, hb⟩ := redistOk_spec (by simpa using hred)
  obtain ⟨c, hcm, hcn⟩ := cands_of_originated hc hm hpol hy hb
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := Y v |>.bgp) hcm
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 :=
    congrArg Prod.snd hsel
  rw [← hbest] at hb'
  have hnet : b'.network = FatTree.dst := by
    rw [hb'n, hcn, redistribute_network hb, hyn]
  have hprot : b'.protocol ≠ .connected := by
    refine cands_protocol hc hann hagg'' (mem_selectBgp (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) (Or.inr ?_))
    rw [← hbest]; exact hb'
  have hb'U := memD_best hinv hb' (by simp [blockD, hnet])
  exact ⟨b', hb', hnet, hprot, Or.inr (f_origin_self v hv b' hb'U (by simp [blockD, hnet]) hprot)⟩

end FatTree.Irregular.K4.Trial
