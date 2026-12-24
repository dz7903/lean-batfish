import experiments.fattree.runs.trial.Safety

/-!
# One update: when a router gets a route for the destination
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree Policy Reasoning

attribute [local irreducible] FatTree.Irregular.K12.network

set_option linter.deprecated false

/-! ## Protocols of candidates -/

theorem redistribute_proto {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [process_protocol ho]; rfl
    · cases h

theorem importRoute_proto {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : isBgpProto y = true := by
  have hproto : ∀ y : Route, y.protocol = (if s.isEbgp = true then .bgp else .ibgp) →
      isBgpProto y = true := by
    intro y hy; simp only [isBgpProto, hy]; split <;> simp
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals first
    | (subst h; simp [isBgpProto]; done)
    | (subst h; exact hproto _ rfl)
    | (subst h; simp only [isBgpProto, process_protocol ‹process _ _ _ = Except.ok _›]; simp; done)
    | (subst h; exact hproto _ (by rw [process_protocol ‹process _ _ _ = Except.ok _›]))
/-- Every route a router selects for the destination is a BGP route. -/
theorem best_proto (i : Fin N.size) {X : Nat → RouterState} {st : RouterState}
    (hst : N.routers[i].step N.routers X #[] = .ok st) {b : Route} (hb : b ∈ st.bgpBest)
    (hblk : blk b.network = true) : isBgpProto b = true := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  have hc := safety_of i
  cases hp : N.routers[i].bgp with
  | none =>
    unfold Router.bgpStep at hbgp
    simp only [hp, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hbgp
    rw [← hbgp.2] at hb; simp at hb
  | some p =>
    obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
    have hb' : b ∈ cands := by
      apply mem_selectBgp (st := Bgp.ribSettings p) (main := Rib.ofRoutes (X N.routers[i].index).main)
        (old := (X N.routers[i].index).bgp)
      right; rw [← hres]; exact hb
    simp only [Network.blockRouterCheck, bgpBlockB, Bool.and_eq_true, hp] at hc
    obtain ⟨⟨⟨hann, hagg, _⟩, _⟩, _⟩ := hc.2
    rcases bgpCandidates_from hcands hb' with
      ⟨pol, mech, x, _, h⟩ | ⟨a, ha, h⟩ | ⟨l, _, k, _, xs, _, x, _, h⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
    · simp [isBgpProto, redistribute_proto h]
    · exfalso
      simp only [Array.all_eq_true'] at hann
      have := outside_of_outsideB (hann a ha)
      rw [← announcementRoute_network h] at this
      exact this hblk
    · exact importRoute_proto h
    · simp at ha
    · exfalso
      obtain ⟨a, ha, hn⟩ := aggregateRoutes_network hys b hy
      simp only [Array.all_eq_true'] at hagg
      have := outside_of_outsideB (hagg a ha)
      rw [← hn] at this
      exact this hblk

/-! ## Local origination keeps a route of each network -/

theorem localBest_step (p : BgpProcess) (acc : Array Route) (a : Route) :
    let f := fun (acc : Array Route) (r : Route) =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    (∃ y ∈ f acc a, y.network = a.network) ∧
      ∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network := by
  intro f
  simp only [f]
  split
  · exact ⟨⟨a, Array.mem_push_self, rfl⟩, fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · rw [Array.set!_eq_setIfInBounds]
      have hlt' : i < (acc.setIfInBounds i a).size := by rw [Array.size_setIfInBounds]; exact hlt
      have hself : a ∈ acc.setIfInBounds i a :=
        Array.mem_iff_getElem.mpr ⟨i, hlt', Array.getElem_setIfInBounds_self hlt'⟩
      refine ⟨⟨a, hself, rfl⟩, fun y hy => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
      by_cases hij : i = j
      · subst hij
        exact ⟨a, hself, hpi.1.symm⟩
      · have hj' : j < (acc.setIfInBounds i a).size := by rw [Array.size_setIfInBounds]; exact hj
        refine ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, hj', ?_⟩, rfl⟩
        exact Array.getElem_setIfInBounds_ne hj hij
    · exact ⟨⟨acc[i], Array.getElem_mem _, hpi.1⟩, fun y hy => ⟨y, hy, rfl⟩⟩

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc h
    apply ih
    have hs := localBest_step p acc a
    rcases h with h | ⟨y, hy, hyn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr hs.1
      · exact Or.inl h
    · obtain ⟨y', hy', hy'n⟩ := hs.2 y hy
      exact Or.inr ⟨y', hy', hy'n.trans hyn⟩

/-- The candidates include a route of the network of each route the router originates. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {b : Route}
    (hb : Bgp.redistribute r.config p pol mech x = .ok (some b)) :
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
  obtain ⟨y', hy', hsk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy) : y ∈ _ ++ _ ++ _)
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hsk
  simp only [sourceKey] at this
  rw [this, hyn]

/-! ## What a router sends -/

/-- A router sends, over a session without add-path that advertises inactive routes, the export
of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## The state after an update -/

/-- What a router holds for the destination is good: a BGP best path. -/
def Good (x : RouterState) : Prop := ∃ r ∈ x.bgpBest, r.network = dst ∧ isBgpProto r = true

/-- The main RIB of the state was built from a list of routes including the router's own. -/
def Post (j : Fin N.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ N.routers[j].base, c ∈ rs

theorem post_step (j : Fin N.size) {X : Nat → RouterState} {st : RouterState}
    (hst : N.routers[j].step N.routers X #[] = .ok st) : Post j st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  exact ⟨_, hmain, fun c hc => by simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))⟩

theorem bgp_some (i : Nat) {k : Router} (hk : N.routers[i]? = some k) : ∃ p, k.bgp = some p := by
  have h := bgpAllOK_eq
  simp only [bgpAllOK, Array.all_eq_true'] at h
  exact Option.isSome_iff_exists.mp (h k (Array.mem_of_getElem? hk))

theorem getElem?_fin (j : Fin N.size) : N.routers[j.val]? = some N.routers[j] := by
  simp

theorem blk_dst {r : Route} (h : r.network = dst) : blk r.network = true := by
  simp [blk, h]

theorem net_dst {r : Route} (h : blk r.network = true) : r.network = dst := by
  simpa [blk] using h

theorem best_of_res {p : BgpProcess} {main : Rib} {old cands : Array Route} {st : RouterState}
    (hres : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) main old cands) {y : Route}
    (hy : y ∈ cands) (hyn : y.network = dst) : ∃ b ∈ st.bgpBest, b.network = dst := by
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := main) (old := old) hy
  have : st.bgpBest = (selectBgp (Bgp.ribSettings p) main old cands).2 := by rw [← hres]
  exact ⟨b, this ▸ hb, hbn.trans hyn⟩

/-- **Receiving.** A router that reads a good state of a neighbor over a passing session, and
whose own state was built by an update, becomes good. -/
theorem recv (j : Fin N.size) (Y : Fin N.size → RouterState) (hY : ∀ k, Inv k (Y k))
    (l : BgpLink) (hl : l ∈ N.routers[j].bgpLinks) (hpass : passB j.val l = true)
    (hG : Good (N.states Y l.sender)) (hPost : Post j (Y j)) :
    Good (N.system.update j Y #[]) := by
  obtain ⟨st, hst, hup⟩ := update_ok N stepCheck_eq j Y #[] (by simp)
  rw [hup]
  obtain ⟨p, hp⟩ := bgp_some j.val (getElem?_fin j)
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  have hK : ∀ n, KeepsBlock blk (Uf n) (N.states Y n) :=
    states_of (Q := fun n x => KeepsBlock blk (Uf n) x) (fun _ => keepsBlock_empty) Y
      (fun k => (hY k).1)
  unfold passB at hpass
  cases hk : N.routers[l.sender]? with
  | none => rw [hk] at hpass; cases hpass
  | some k =>
  rw [hk, getElem?_fin j] at hpass
  obtain ⟨x, hxbest, hxnet, hxproto⟩ := hG
  have hxU : x ∈ Uf l.sender := (hK l.sender).1 x (by simp [hxbest]) (blk_dst hxnet)
  simp only [Array.all_eq_true'] at hpass
  have hx := hpass x hxU
  rw [blk_dst hxnet, hxproto] at hx
  simp only [Bool.not_true, Bool.false_or] at hx
  split at hx
  case h_2 => cases hx
  rename_i e he
  split at hx
  case h_2 => cases hx
  rename_i z hz
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨pk, hpk⟩ := bgp_some l.sender hk
  have hc := safety_of j
  simp only [Network.blockRouterCheck, bgpBlockB, Bool.and_eq_true, Array.all_eq_true'] at hc
  have hlc := hc.2.2 l hl
  rw [hk] at hlc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlc
  have hadv : l.session.reverse.advertiseInactive = true := by
    have h := advOK_eq
    simp only [advOK, Array.all_eq_true'] at h
    exact h _ (router_mem j) l hl
  have he' := exports_mem' hxs hpk hlc.1.1 hadv hxbest he
  have hres' : resolvedIn (Rib.ofRoutes (N.states Y N.routers[j].index).main) z = true := by
    rw [index_eq, states_self]
    unfold resolvedOK at hx
    unfold resolvedIn
    split
    · rename_i nh hnh
      rw [hnh] at hx
      simp only [Bool.or_eq_true] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · right
        unfold nhOK at hx
        rw [getElem?_fin j] at hx
        simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hx
        obtain ⟨c, hc, hcn, hcr⟩ := hx
        obtain ⟨rs, hrs, hbase⟩ := hPost
        obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty ⟨c, hbase c hc, rfl, hcr⟩
        have hf : y'.nonForwarding = false := (hY j).2.tables.1 y' (hrs ▸ hy')
        rw [hrs]
        exact resolvable_mainRib hy' hf (len := 31) (by decide) (hy'n.trans hcn)
    · rfl
  obtain ⟨y, hy, hsk⟩ := (bgpCandidates_mem hcands).2 l hl k hk xs hxs e he' z hz hres'
  have hyn : y.network = dst := by
    have := congrArg Prod.fst hsk
    simp only [sourceKey] at this
    rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hxnet]
  obtain ⟨b, hb, hbn⟩ := best_of_res hres hy hyn
  exact ⟨b, hb, hbn, best_proto j hst hb (blk_dst hbn)⟩

theorem nonRouting_of_mainRib {rs : Array Route} {m : Route} (hm : m ∈ mainRib rs) :
    m.nonRouting = false := by
  unfold mainRib LeanBatfish.bestBy at hm
  have h1 := (Array.mem_filter.mp (mem_dedup hm)).1
  simpa using (Array.mem_filter.mp h1).2

/-- **Originating.** `edge0_0`, whose state was built by an update, becomes good. -/
theorem orig (Y : Fin N.size → RouterState) (hY : ∀ k, Inv k (Y k)) (hPost : Post e00 (Y e00)) :
    Good (N.system.update e00 Y #[]) := by
  obtain ⟨st, hst, hup⟩ := update_ok N stepCheck_eq e00 Y #[] (by simp)
  rw [hup]
  obtain ⟨p, hp⟩ := bgp_some e00.val (getElem?_fin e00)
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbase := baseOK_eq
  simp only [baseOK, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true'] at hbase
  obtain ⟨c, hc, hcblk, hcr⟩ := hbase
  obtain ⟨rs, hrs, hbs⟩ := hPost
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty ⟨c, hbs c hc, rfl, hcr⟩
  have hmr := nonRouting_of_mainRib hm
  have hmmain : m ∈ (Y e00).main := hrs ▸ hm
  have hmblk : blk m.network = true := hmn ▸ hcblk
  have hmU : m ∈ Uf e00.val := (hY e00).1.1 m (by simp [hmmain]) hmblk
  have ho := originOK_eq
  unfold originOK at ho
  rw [hp] at ho
  simp only [List.any_eq_true] at ho
  obtain ⟨⟨name, mech⟩, hnm, ho⟩ := ho
  simp only [] at ho
  split at ho
  case h_2 => cases ho
  rename_i pol hpol
  simp only [Array.all_eq_true'] at ho
  have hom := ho m hmU
  rw [hmblk, hmr] at hom
  simp only [Bool.not_true, Bool.false_or] at hom
  split at hom
  case h_2 => cases hom
  rename_i b hb
  have hmX : m ∈ (N.states Y N.routers[e00].index).main := by
    rw [index_eq, states_self]; exact hmmain
  obtain ⟨y, hy, hyn⟩ := bgpCandidates_originated hcands hnm hpol hmX hb
  have hyd : y.network = dst := by rw [hyn, redistribute_network hb, net_dst hmblk]
  obtain ⟨b', hb', hbn⟩ := best_of_res hres hy hyd
  exact ⟨b', hb', hbn, best_proto e00 hst hb' (blk_dst hbn)⟩

end FatTree.Irregular.K12.Trial
