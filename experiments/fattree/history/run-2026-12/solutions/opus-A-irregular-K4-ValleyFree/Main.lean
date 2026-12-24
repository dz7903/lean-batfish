import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Theory

/-! The proof, for the fat tree with 4 pods under the policy `irregular`. -/

namespace FatTree.Irregular.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

abbrev N : Network := network

/-! ## The computed checks -/

theorem h_step : network.stepCheck = true := by native_decide
theorem h_block : blockCheck = true := by native_decide
theorem h_index : indexCheck = true := by native_decide
theorem h_parent : parentCheck = true := by native_decide
theorem h_conn : connCheck = true := by native_decide
theorem h_vf : vfCheck = true := by native_decide
theorem h_bgp : bgpCheck = true := by native_decide
theorem h_origin : originCheck = true := by native_decide
theorem h_size : network.size = 20 := by native_decide

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  have := h_index
  simp only [indexCheck, List.all_eq_true, beq_iff_eq] at this
  exact this i (List.mem_finRange i)

theorem index_eq' (i : Fin network.size) : network.routers[i.val].index = i.val := index_eq i

theorem base_mem_rs {base a b c d e : Array Route} {x : Route} (h : x ∈ base) :
    x ∈ base ++ a ++ b ++ c ++ d ++ e := by simp [h]

theorem states_eq (Y : network.system.States) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  exact dif_pos i.isLt

theorem states_lt (Y : network.system.States) {k : Nat} (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  exact dif_pos hk

/-! ## Small lemmas on the checks -/

theorem okSome_ok {m : EvalM (Option Route)} {f : Route → Bool} (h : okSome m f = true) :
    ∃ y, m = .ok (some y) ∧ f y = true := by
  unfold okSome at h
  split at h
  · exact ⟨_, rfl, h⟩
  · cases h

theorem okSomeT_ok {m : EvalM (Option Route)} {f : Route → Bool} (h : okSomeT m f = true)
    {y : Route} (hy : m = .ok (some y)) : f y = true := by
  unfold okSomeT at h
  rw [hy] at h
  exact h

theorem nhOk_ip {r : Router} {z : Route} (h : nhOk r z = true) :
    ∃ nh, z.nextHop = .ip nh ∧ ∃ l ∈ r.bgpLinks, l.session.remoteIp = nh := by
  unfold nhOk at h
  split at h
  · rename_i nh hnh
    simp only [Array.any_eq_true, beq_iff_eq] at h
    obtain ⟨j, hj, he⟩ := h
    exact ⟨nh, hnh, _, Array.getElem_mem hj, he⟩
  · cases h

theorem upDownB_sound {l : List Nat} (h : upDownB l = true) : FatTree.UpThenDown l := by
  simp only [upDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

/-! ## The invariant: what routers may hold for the destination and for link subnets -/

def Inv (k : Nat) (x : RouterState) : Prop :=
  KeepsBlock blk (U k) x ∧ KeepsBlock blk2 (U2 k) x

theorem keeps_states {b : Prefix → Bool} {V : Nat → Array Route} (Y : Fin network.size → RouterState)
    (h : ∀ k : Fin network.size, KeepsBlock b (V k) (Y k)) (m : Nat) :
    KeepsBlock b (V m) (network.states Y m) := by
  unfold Network.states
  split
  · exact h _
  · exact keepsBlock_empty

theorem router_check (i : Fin network.size) :
    network.blockRouterCheck blk U menu network.routers[i] = true ∧
    network.blockRouterCheck blk2 U2 menu network.routers[i] = true := by
  have := h_block
  simp only [blockCheck, Bool.and_eq_true, Array.all_eq_true'] at this
  exact ⟨this.1 _ (Array.getElem_mem _), this.2 _ (Array.getElem_mem _)⟩

theorem inv_update (i : Fin network.size) (Y : network.system.States) (x : Input) (hx : x = #[])
    (hY : ∀ k : Fin network.size, Inv k (Y k)) :
    ∃ st, network.routers[i].step network.routers (network.states Y) x = .ok st ∧
      network.system.update i Y x = st ∧ Inv i st := by
  subst hx
  obtain ⟨st, hst, hup⟩ := update_ok network h_step i Y #[] (by simp)
  refine ⟨st, hst, hup, ?_⟩
  have hidx := index_eq i
  have hc := router_check i
  constructor
  · have := step_block (U := U) (menu := menu) hst hc.1
      (by rw [hidx]; exact keeps_states Y (fun k => (hY k).1) _) (by simp)
      (fun l _ => keeps_states Y (fun k => (hY k).1) _)
      (fun l _ => keeps_states Y (fun k => (hY k).1) _)
      (fun l _ => keeps_states Y (fun k => (hY k).1) _)
    rwa [hidx] at this
  · have := step_block (U := U2) (menu := menu) hst hc.2
      (by rw [hidx]; exact keeps_states Y (fun k => (hY k).2) _) (by simp)
      (fun l _ => keeps_states Y (fun k => (hY k).2) _)
      (fun l _ => keeps_states Y (fun k => (hY k).2) _)
      (fun l _ => keeps_states Y (fun k => (hY k).2) _)
    rwa [hidx] at this

theorem inv_run (ψ : Schedule network.size) (env : network.system.Env)
    (henv : ∀ t i, FatTree.Quiet network i (env t i)) :
    ∀ t (i : Fin network.size), Inv i (network.system.run ψ env network.init t i) :=
  network.system.run_invariant_adm (FatTree.Quiet network) (fun i x => Inv i x) network.init
    (fun _ => ⟨keepsBlock_empty, keepsBlock_empty⟩)
    (fun i Y x hx hY => by
      obtain ⟨st, _, hup, hinv⟩ := inv_update i Y x hx hY
      rw [hup]; exact hinv) ψ env henv

theorem origin_parts :
    originRouter.index = origin ∧ originCfg.exportBgpFromBgpRib = true ∧
    (∃ c ∈ originRouter.base, c.network = FatTree.dst ∧ c.admin = 0 ∧ c.metric = 0 ∧
      c.nonRouting = false) ∧
    originRouter.bgp = some originP ∧
    originP.redistributionPolicy.bind originCfg.routingPolicies.find? = some originPol ∧
    (∀ m ∈ dsts, m.admin = 0 → m.metric = 0 →
      okSome (Bgp.redistribute originCfg originP originPol .redistribute m)
        (fun y => y.bgp.isSome) = true) ∧
    (∀ nm ∈ bgpOrigination originCfg originP,
      ((nm.1.bind originCfg.routingPolicies.find?).map fun pol => dsts.all fun m =>
        okSomeT (Bgp.redistribute originCfg originP pol nm.2 m) fun y => y.bgp.isSome).getD true
        = true) ∧
    (∀ c ∈ dsts, c.bgp.isSome = false → ∀ s ∈ dsts, s.bgp.isSome = true →
      hlocB (Bgp.ribSettings originP) c s = true ∧ hlocB (Bgp.ribSettings originP) s c = true ∧
      Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0) := by
  have := h_origin
  simp only [originCheck, Bool.and_eq_true, beq_iff_eq, Array.any_eq_true', Array.all_eq_true',
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := this
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, h7, ?_⟩
  · obtain ⟨c, hc, ⟨⟨⟨a, b⟩, d⟩, e⟩⟩ := h3
    exact ⟨c, hc, a, b, d, by simpa using e⟩
  · unfold originP; cases h : originRouter.bgp with
    | none => rw [h] at h4; cases h4
    | some p => rfl
  · unfold originPol; cases h : originP.redistributionPolicy.bind originCfg.routingPolicies.find? with
    | none => rw [h] at h5; cases h5
    | some p => rfl
  · intro m hm ha hme
    rcases h6 m hm with (h | h) | h
    · simp [ha] at h
    · simp [hme] at h
    · exact h
  · intro c hc hcb s hs hsb
    rcases h8 c hc with h | h
    · rw [hcb] at h; cases h
    · rcases h s hs with h | h
      · simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at h hsb
        exact absurd h hsb
      · exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem originRouter_eq (i : Fin network.size) (h : i.val = origin) :
    network.routers[i] = originRouter := by
  obtain ⟨iv, hiv⟩ := i
  simp only at h
  subst h
  unfold originRouter
  simp [Array.getD, hiv]

/-! ## After its first update, a router resolves its neighbors, and the origin has its subnet -/

def R0 (i : Fin network.size) (x : RouterState) : Prop :=
  ∀ l ∈ network.routers[i].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true

def O0 (x : RouterState) : Prop :=
  ∃ m ∈ x.main, m.network = FatTree.dst ∧ m.admin = 0 ∧ m.metric = 0

theorem conn_of (i : Fin network.size) :
    network.routers[i].bgp.isSome = true ∧
    (∀ l ∈ network.routers[i].bgpLinks, ∃ c ∈ network.routers[i].base, c.nonRouting = false ∧
      c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩) ∧
    (∀ y ∈ U2 i, blk2 y.network = true → y.nonForwarding = false) := by
  have := h_conn
  simp only [connCheck, Array.all_eq_true', Bool.and_eq_true] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this _ (Array.getElem_mem (i := i.val) i.isLt)
  refine ⟨h1, fun l hl => ?_, fun y hy hb => ?_⟩
  · have := h2 l hl
    simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨c, hc, h, h'⟩ := this
    exact ⟨c, hc, h, h'⟩
  · rw [index_eq'] at h3
    have := h3 y hy
    simp only [hb, beq_self_eq_true, Bool.true_or, Bool.or_eq_true, beq_iff_eq] at this
    simpa using this

theorem base_update (i : Fin network.size) (Y : network.system.States)
    (hY : ∀ k : Fin network.size, Inv k (Y k)) :
    R0 i (network.system.update i Y #[]) ∧
      (i.val = origin → O0 (network.system.update i Y #[])) := by
  obtain ⟨st, hst, hup, hinv⟩ := inv_update i Y #[] rfl hY
  rw [hup]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨_, hlinks, hfwd⟩ := conn_of i
  refine ⟨fun l hl => ?_, fun hi => ?_⟩
  · obtain ⟨c, hc, hnr, hnet⟩ := hlinks l hl
    obtain ⟨y, hy, hyn⟩ : ∃ y ∈ st.main, y.network = c.network := by
      rw [hmain]; exact mainRib_nonempty ⟨c, base_mem_rs hc, rfl, hnr⟩
    have hyf : blk2 y.network = true := by
      rw [hyn, hnet]; rfl
    have hyU : y ∈ U2 i := (Every.ofKeeps hinv.2).1 y hy hyf
    rw [hmain]
    rw [hmain] at hy
    exact resolvable_mainRib hy (hfwd y hyU hyf) (by decide : 31 < 33) (by rw [hyn, hnet])
  · obtain ⟨_, _, ⟨c, hc, hcn, hca, hcm, hnr⟩, _⟩ := origin_parts
    rw [← originRouter_eq i hi] at hc
    have hmp : ∃ y ∈ st.main, y.network = c.network ∧
        Rib.morePreferred (Rib.mainPreference c) (Rib.mainPreference y) = false := by
      rw [hmain]; unfold mainRib
      exact bestBy_least (Array.mem_filter.mpr ⟨base_mem_rs hc, by simp [hnr]⟩)
    obtain ⟨y, hy, hyn, hm⟩ := hmp
    refine ⟨y, hy, hyn.trans hcn, ?_⟩
    simp only [Rib.morePreferred, Rib.mainPreference, hca, hcm, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, Bool.and_eq_false_iff] at hm
    have ha : y.admin = 0 := by omega
    refine ⟨ha, ?_⟩
    rw [ha] at hm
    simp at hm
    omega


/-! ## Liveness: a router selects a BGP route for the destination -/

def L1 (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, b.network = FatTree.dst ∧ b.bgp.isSome = true

open LeanBatfish.Reasoning in
/-- `exports_mem` for sessions that advertise inactive routes. -/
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

theorem l1_step (i : Fin network.size) (hi : i.val ≠ origin) (Y : network.system.States)
    (hY : ∀ k : Fin network.size, Inv k (Y k)) (hR : R0 i (Y i))
    (hpar : ∀ k : Fin network.size, lvl.getD k.val 0 < lvl.getD i.val 0 → L1 (Y k)) :
    L1 (network.system.update i Y #[]) := by
  obtain ⟨st, hst, hup, hinv⟩ := inv_update i Y #[] rfl hY
  rw [hup]
  obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts hst
  have hpc := h_parent
  simp only [parentCheck, Array.all_eq_true', Bool.or_eq_true, beq_iff_eq,
    Array.any_eq_true'] at hpc
  rcases hpc _ (Array.getElem_mem (i := i.val) i.isLt) with h | ⟨l, hl, hpl⟩
  · exact absurd (by rw [← index_eq' i]; exact h) hi
  simp only [parentOk, Bool.and_eq_true, decide_eq_true_eq] at hpl
  obtain ⟨hlvl, hlc⟩ := hpl
  unfold linkCheck at hlc
  split at hlc
  · cases hlc
  rename_i k hk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at hlc
  obtain ⟨⟨⟨hkb, hai⟩, hap⟩, hall⟩ := hlc
  have hsl : l.sender < network.size := by
    rcases Array.getElem?_eq_some_iff.mp hk with ⟨h, _⟩
    exact h
  let j : Fin network.size := ⟨l.sender, hsl⟩
  obtain ⟨b, hb, hbn, hbb⟩ := hpar j (by rw [index_eq'] at hlvl; exact hlvl)
  have hbU : b ∈ U l.sender := (Every.ofKeeps (hY j).1).2.2.1 b hb (by simp [InBlock, blk, hbn])
  have hcheck := hall b hbU
  simp only [hbn, bne_self_eq_false, Bool.false_eq_true, false_or] at hcheck
  rcases hcheck with hcheck | hcheck
  · simp [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none] at hcheck hbb
    exact absurd hcheck hbb
  obtain ⟨e, he, hz⟩ := okSome_ok hcheck
  obtain ⟨z, hz, hzz⟩ := okSome_ok hz
  simp only [Bool.and_eq_true, beq_iff_eq] at hzz
  obtain ⟨hzn, hzh⟩ := hzz
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hkb
  obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp (conn_of i).1
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hpr hbgpStep
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hxs' : k.exports (Y j) l.session.reverse = .ok xs := by
    rw [← states_lt Y hsl]; exact hxs
  have hex := exports_mem' hxs' hp hap hai hb he
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[i].index).main) z =
      true := by
    obtain ⟨nh, hnh, l', hl', hip⟩ := nhOk_ip hzh
    unfold resolvedIn
    rw [hnh]
    simp only [Bool.or_eq_true]
    right
    rw [index_eq, states_eq, ← hip]
    exact hR l' hl'
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl k hk xs hxs e hex z hz hres
  have hyn : y.network = FatTree.dst := by
    simp only [sourceKey, Prod.mk.injEq] at hyk
    rw [hyk.1, hzn]
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings pr)
    (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
    (old := (network.states Y network.routers[i].index).bgp) hy
  have hbest : st.bgpBest = _ := congrArg Prod.snd hsel
  rw [← hbest] at hb'
  refine ⟨b', hb', hb'n.trans hyn, ?_⟩
  have hb'U : b' ∈ U i := (Every.ofKeeps hinv.1).2.2.1 b' hb' (by simp [InBlock, blk, hb'n, hyn])
  have := h_bgp
  simp only [bgpCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Array.all_eq_true', bne_iff_ne, ne_eq] at this
  rcases this i.val i.isLt with h | h
  · exact absurd h hi
  · rcases h b' hb'U with h | h
    · exact absurd (hb'n.trans hyn) h
    · exact h

/-! ## The origin -/

theorem fold_keeps {f : Array Route → Route → Array Route}
    (hf : ∀ acc r, (∀ z ∈ acc, ∃ z' ∈ f acc r, z'.network = z.network) ∧
      ∃ z' ∈ f acc r, z'.network = r.network) :
    ∀ (l : List Route) (acc : Array Route) (n : Prefix),
      ((∃ z ∈ acc, z.network = n) ∨ ∃ z ∈ l, z.network = n) → ∃ z ∈ l.foldl f acc, z.network = n := by
  intro l
  induction l with
  | nil => intro acc n h; simpa using h
  | cons a as ih =>
    intro acc n h
    simp only [List.foldl_cons]
    apply ih
    rcases h with ⟨z, hz, hzn⟩ | ⟨z, hz, hzn⟩
    · obtain ⟨z', hz', h'⟩ := (hf acc a).1 z hz
      exact Or.inl ⟨z', hz', h'.trans hzn⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · obtain ⟨z', hz', h'⟩ := (hf acc z).2
        exact Or.inl ⟨z', hz', h'.trans hzn⟩
      · exact Or.inr ⟨z, hz, hzn⟩

theorem localBest_nonempty (p : BgpProcess) {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = y.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine fold_keeps ?_ _ _ _ (Or.inr ⟨y, Array.mem_toList_iff.mpr hy, rfl⟩)
  intro acc r
  dsimp only
  split
  · refine ⟨fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i h
    obtain ⟨hi, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hnet : acc[i].network = r.network := hpi.1
    split
    · rw [Array.set!_eq_setIfInBounds]
      refine ⟨fun z hz => ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        refine ⟨(acc.setIfInBounds i r)[j]'(by simpa using hj), Array.getElem_mem _, ?_⟩
        rw [Array.getElem_setIfInBounds hj]
        split
        · rename_i hij; subst hij; exact hnet.symm
        · rfl
      · refine ⟨(acc.setIfInBounds i r)[i]'(by simpa using hi), Array.getElem_mem _, ?_⟩
        rw [Array.getElem_setIfInBounds hi]
        simp
    · exact ⟨fun z hz => ⟨z, hz, rfl⟩, ⟨acc[i], Array.getElem_mem _, hnet⟩⟩


theorem isSome_of_map_eq {α β : Type} {f : α → β} {a b : Option α} (h : a.map f = b.map f)
    (hb : b.isSome = true) : a.isSome = true := by
  cases a <;> cases b <;> simp_all

open LeanBatfish.Reasoning in
theorem l1_origin (i : Fin network.size) (hi : i.val = origin) (Y : network.system.States)
    (hY : ∀ k : Fin network.size, Inv k (Y k)) (hO : O0 (Y i)) :
    L1 (network.system.update i Y #[]) := by
  obtain ⟨st, hst, hup, hinv⟩ := inv_update i Y #[] rfl hY
  rw [hup]
  obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts hst
  obtain ⟨hidx, hexp, _, hbgp, hpol, hred, horig, hdom⟩ := origin_parts
  have hr : network.routers[i] = originRouter := originRouter_eq i hi
  have hblk := (router_check i).1
  rw [hr] at hbgpStep hblk
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at hblk
  have hold : network.states Y originRouter.index = Y i := by
    rw [hidx, ← hi, states_eq]
  rw [hold] at hbgpStep
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hbgp hbgpStep
  have hfit : Every (Fits blk (U originRouter.index)) cands :=
    bgpCandidates_block hbgp hcands hblk.2 (by rw [hidx, ← hi]; exact (hY i).1) (by simp)
      (fun l _ => keeps_states Y (fun k => (hY k).1) _)
  rw [hidx] at hfit
  have hdsts : ∀ c ∈ cands, c.network = FatTree.dst → c ∈ dsts := by
    intro c hc hcn
    exact Array.mem_filter.mpr ⟨hfit c hc (by simp [InBlock, blk, hcn]), by simp [hcn]⟩
  -- The origin's subnet, redistributed.
  obtain ⟨m, hm, hmn, hma, hmm⟩ := hO
  have hmd : m ∈ dsts := by
    refine Array.mem_filter.mpr ⟨?_, by simp [hmn]⟩
    have := (Every.ofKeeps (hY i).1).1 m hm (by simp [InBlock, blk, hmn])
    rwa [hi] at this
  obtain ⟨y, hy, hyb⟩ := okSome_ok (hred m hmd hma hmm)
  have hcands' := hcands
  unfold Router.bgpCandidates at hcands'
  obtain ⟨originated, horigd, h⟩ := bind_ok hcands'
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  have hpols : (originP.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if originRouter.config.exportBgpFromBgpRib then
        [(originP.redistributionPolicy, OriginMechanism.redistribute),
          (originP.independentNetworkPolicy, OriginMechanism.network)]
      else [(originP.redistributionPolicy, OriginMechanism.redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horigd hpols
  have hzs' := hzs
  simp only [originCfg] at hpol
  simp only [hpol] at hzs'
  have hyo : y ∈ originated := by
    refine collect_mem horigd hpols hzs ?_
    refine collect_mem hzs' (x := m) (zs := #[y]) (Array.mem_toList_iff.mpr hm) ?_ (by simp)
    simp only [originCfg] at hy
    simp [hy, bind, Except.bind, pure, Except.pure]
  obtain ⟨y2, hy2, hy2n⟩ := localBest_nonempty originP hyo
  -- What the origin redistributes for the destination is a BGP route.
  have hy2b : y2.bgp.isSome = true := by
    have hy2o := mem_localBest hy2
    obtain ⟨nm, hnm, ws, hws, hyw⟩ := mem_collect horigd hy2o
    obtain ⟨name, mech⟩ := nm
    simp only [] at hws
    split at hws
    · simp [pure, Except.pure] at hws; subst hws; simp at hyw
    · rename_i pol hpol'
      obtain ⟨x, hx, vs, hvs, hyv⟩ := mem_collect hws hyw
      have hx' := mem_ret_toArray hvs hyv
      have hxn : x.network = FatTree.dst := by
        rw [← redistribute_network hx', hy2n, redistribute_network hy, hmn]
      have hxd : x ∈ dsts := by
        refine Array.mem_filter.mpr ⟨?_, by simp [hxn]⟩
        have := (Every.ofKeeps (hY i).1).1 x (Array.mem_toList_iff.mp hx)
          (by simp [InBlock, blk, hxn])
        rwa [hi] at this
      have hexp' : originRouter.config.exportBgpFromBgpRib = true := hexp
      have := horig (name, mech) (by
        simp only [bgpOrigination, originCfg, hexp', if_true] at hnm ⊢; exact hnm)
      simp only [originCfg] at this hpol'
      rw [hpol'] at this
      simp only [Option.map_some, Option.getD_some, Array.all_eq_true'] at this
      exact okSomeT_ok (this x hxd) hx'
  obtain ⟨y3, hy3, hy3k⟩ := evictSameSource_source (rs := localBest originP originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hy2))
  rw [h] at hy3
  simp only [sourceKey, Prod.mk.injEq] at hy3k
  have hy3n : y3.network = FatTree.dst := by
    rw [hy3k.1, hy2n, redistribute_network hy, hmn]
  have hy3b : y3.bgp.isSome = true := isSome_of_map_eq hy3k.2.1 hy2b
  -- Dominance: BGP routes beat the connected route.
  have hS := selectBgp_dominant (st := Bgp.ribSettings originP)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) (S := fun c => c.bgp.isSome = true)
    ⟨y3, hy3, hy3n, hy3b⟩ (by
      intro c hc hcn hcS s hs hsn hsS igp arr
      have hcb : c.bgp.isSome = false := by simpa using hcS
      obtain ⟨hl1, hl2, hp1, hp2⟩ := hdom c (hdsts c hc hcn) hcb s (hdsts s hs hsn) hsS
      simp only [hlocB, Bool.not_eq_true'] at hl1 hl2
      refine ⟨?_, ?_⟩
      · rw [Bgp.comparePreference_eq_prefCmp _ igp arr c s (by simp [hl1]) (by omega)]; exact hp1
      · rw [Bgp.comparePreference_eq_prefCmp _ igp arr s c (by simp [hl2]) (by omega)]; exact hp2)
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings originP)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy3
  have hbest : st.bgpBest = _ := congrArg Prod.snd hsel
  rw [← hbest] at hb' hS
  exact ⟨b', hb', hb'n.trans hy3n, hS b' hb' (hb'n.trans hy3n)⟩


/-! ## Putting the layers together -/

theorem vf_of (i : Fin network.size) {r : Route} (hr : r ∈ U i.val) (hrn : r.network = FatTree.dst) :
    FatTree.ValleyFree network i r := by
  have := h_vf
  simp only [vfCheck, List.all_eq_true, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne,
    ne_eq] at this
  rcases this i (List.mem_finRange i) r hr with h | h
  · exact absurd hrn h
  · revert h
    split
    · rename_i l hl
      intro h
      exact ⟨l, hl, upDownB_sound h⟩
    · intro h; cases h

theorem main :
    network.system.EventuallyStable (FatTree.Quiet network) network.init
      (FatTree.ValleyFree.Requirement network) := by
  intro ψ hψ env henv
  have hinv := inv_run ψ env henv
  have hInv : ∀ k : Fin network.size,
      EvF network.system ψ env network.init k (fun x => Inv k x) :=
    fun k => ⟨0, fun t _ => hinv t k⟩
  have hbase : ∀ i : Fin network.size, EvF network.system ψ env network.init i
      (fun x => R0 i x ∧ (i.val = origin → O0 x)) := fun i =>
    layer network.system (FatTree.Quiet network) ψ hψ env henv network.init i
      (fun k x => Inv k x) _ hInv (fun Y x hx hY => by
        have hx' : x = #[] := hx
        rw [hx']; exact base_update i Y hY)
  have hl1 : ∀ v, ∀ i : Fin network.size, lvl.getD i.val 0 = v →
      EvF network.system ψ env network.init i L1 := by
    intro v
    induction v using Nat.strongRecOn with
    | _ v ih =>
      intro i hv
      by_cases ho : i.val = origin
      · refine layer network.system (FatTree.Quiet network) ψ hψ env henv network.init i
          (fun k x => Inv k x ∧ (k.val = origin → O0 x)) _
          (fun k => (hInv k).and ((hbase k).mono fun x h => h.2)) (fun Y x hx hY => ?_)
        have hx' : x = #[] := hx
        rw [hx']
        exact l1_origin i ho Y (fun k => (hY k).1) ((hY i).2 ho)
      · refine layer network.system (FatTree.Quiet network) ψ hψ env henv network.init i
          (fun k x => Inv k x ∧ R0 k x ∧ (lvl.getD k.val 0 < lvl.getD i.val 0 → L1 x)) _
          (fun k => (hInv k).and (((hbase k).mono fun x h => h.1).and ?_))
          (fun Y x hx hY => ?_)
        · by_cases hlt : lvl.getD k.val 0 < lvl.getD i.val 0
          · exact (ih _ (hv ▸ hlt) k rfl).mono fun x h _ => h
          · exact ⟨0, fun _ _ h => absurd h hlt⟩
        · have hx' : x = #[] := hx
          rw [hx']
          exact l1_step i ho Y (fun k => (hY k).1) (hY i).2.1 (fun k hk => (hY k).2.2 hk)
  obtain ⟨T, hT⟩ := uniform
    (fun i T => ∀ t, T ≤ t → L1 (network.system.run ψ env network.init t i))
    (fun k a b hab h t ht => h t (Nat.le_trans hab ht)) (fun i => hl1 _ i rfl)
  refine ⟨T, fun t ht i => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb, hbn, _⟩ := hT i t ht
    exact ⟨b, hb, hbn⟩
  · rintro r ⟨hr, hrn⟩
    exact vf_of i ((Every.ofKeeps (hinv t i).1).2.2.1 r hr (by simp [InBlock, blk, hrn])) hrn

end FatTree.Irregular.K4.Sol
