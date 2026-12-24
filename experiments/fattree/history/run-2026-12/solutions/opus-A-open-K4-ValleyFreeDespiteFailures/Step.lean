import experiments.fattree.runs.trial.Inv

/-!
# One update: what a router selects for the destination after it updates
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning LeanBatfish.Policy FatTree

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- A best path a router in state `x` advertises. -/
def keepB (k : Router) (x : RouterState) (r : Route) : Bool :=
  (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes x.main).isActive r

/-- `exports_mem` for any best path the router advertises. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : keepB k ks r = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hk : (s.advertiseInactive || (k.config.exportBgpFromBgpRib &&
      (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true := by
    simp only [keepB, Bool.or_eq_true] at hkeep
    rcases hkeep with h | h <;> simp [h]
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
    · simp only [hk, if_true]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## Locally originated routes -/

theorem foldl_net (f : Array Route → Route → Array Route)
    (hmono : ∀ acc r n, (∃ w ∈ acc, w.network = n) → ∃ w ∈ f acc r, w.network = n)
    (hself : ∀ acc r, ∃ w ∈ f acc r, w.network = r.network) :
    ∀ (l : List Route) (acc : Array Route),
      (∀ n, (∃ w ∈ acc, w.network = n) → ∃ w ∈ l.foldl f acc, w.network = n) ∧
      ∀ z ∈ l, ∃ w ∈ l.foldl f acc, w.network = z.network := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun n h => h, fun z hz => by cases hz⟩
  | cons a as ih =>
    intro acc
    simp only [List.foldl_cons]
    refine ⟨fun n h => (ih _).1 n (hmono acc a n h), fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (ih _).1 _ (hself acc z)
    · exact (ih _).2 z hz

theorem localBest_net {p : BgpProcess} {rs : Array Route} {z : Route} (hz : z ∈ rs) :
    ∃ w ∈ localBest p rs, w.network = z.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_net _ ?_ ?_ rs.toList #[]).2 z (Array.mem_toList_iff.mpr hz)
  · intro acc r n ⟨w, hw, hwn⟩
    simp only []
    split
    · exact ⟨w, Array.mem_push.mpr (Or.inl hw), hwn⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      have hnet : acc[i].network = r.network := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        exact hpi.1
      split
      · rw [Array.set!_eq_setIfInBounds]
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
        by_cases hij : i = j
        · subst hij
          exact ⟨r, Array.mem_setIfInBounds hlt, by rw [← hwn, hnet]⟩
        · refine ⟨(acc.setIfInBounds i r)[j]'(by simpa using hj), Array.getElem_mem _, ?_⟩
          rw [Array.getElem_setIfInBounds hj, if_neg hij, hwn]
      · exact ⟨w, hw, hwn⟩
  · intro acc r
    simp only []
    split
    · exact ⟨r, Array.mem_push.mpr (Or.inr rfl), rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      have hnet : acc[i].network = r.network := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        exact hpi.1
      split
      · rw [Array.set!_eq_setIfInBounds]
        exact ⟨r, Array.mem_setIfInBounds hlt, rfl⟩
      · exact ⟨acc[i], Array.getElem_mem _, hnet⟩

theorem network_of_sourceKey {a b : Route} (h : sourceKey a = sourceKey b) : a.network = b.network :=
  congrArg Prod.fst h

/-- A route the router redistributes from its old main RIB gives a candidate for its network. -/
theorem cands_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {y z : Route}
    (hy : y ∈ old.main) (hz : Bgp.redistribute r.config p pol mech y = .ok (some z)) :
    ∃ c ∈ cands, c.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hzin : z ∈ zs := by
    simp only [hpol] at hzs
    refine collect_mem hzs (x := y) (zs := #[z]) (Array.mem_toList_iff.mpr hy) ?_ (by simp)
    simp [hz, bind, Except.bind, pure, Except.pure]
  have hzo : z ∈ originated := collect_mem horig hnm' hzs hzin
  obtain ⟨w, hw, hwn⟩ := localBest_net (p := p) hzo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hw) :
      w ∈ localBest p originated ++ (announced ++ received ++ external).filter (fun x =>
        match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
        | _ => true) ++ aggs)
  exact ⟨c, hc, by rw [network_of_sourceKey hck, hwn]⟩

/-! ## One update -/

/-- Router `i` resolves the addresses of its BGP neighbors. -/
def Post (i : Fin N.size) (x : RouterState) : Prop :=
  ∀ l ∈ N.routers[i].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true

/-- Router `i` selects a route for the destination that it advertises. -/
def Good (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = dst ∧ keepB N.routers[i] x r = true ∧ r ∈ W i.val

theorem states_self (Y : S.States) (i : Fin N.size) : N.states Y i.val = Y i := states_lt Y i.isLt

theorem post_step (i : Fin N.size) (Y : S.States) {x : Input} (hY : ∀ k, Inv k (Y k))
    (hx : Open N i x) {st : RouterState} (hst : N.routers[i].step N.routers (N.states Y) x = .ok st) :
    Post i st := by
  intro l hl
  obtain ⟨b, hb, hnr, hnet⟩ := post_ok i hl
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  have hfwd := (inv_step i Y hY hx hst).2
  obtain ⟨rs, hmain, hbrs⟩ : ∃ rs, st.main = mainRib rs ∧ b ∈ rs :=
    ⟨_, hmain, by simp only [Array.mem_append]; left; left; left; left; left; exact hb⟩
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := b.network) ⟨b, hbrs, rfl, hnr⟩
  have hyf : y.nonForwarding = false := (AllFwd.tables hfwd).1 y (by rw [hmain]; exact hy)
  rw [hmain]
  exact resolvable_mainRib hy hyf b.network.len.isLt (by rw [hyn]; exact hnet)

theorem good_step (i : Fin N.size) (hne : i.val ≠ e00) {l : BgpLink}
    (hl : l ∈ N.routers[i].bgpLinks) (hhop : hopCheck N.routers[i] l = true)
    (Y : S.States) {x : Input} (hY : ∀ k, Inv k (Y k)) (hx : Open N i x)
    (hlt : l.sender < N.size) (hk : Good ⟨l.sender, hlt⟩ (Y ⟨l.sender, hlt⟩))
    (hpost : Post i (Y i)) {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) x = .ok st) : Good i st := by
  obtain ⟨p, hp⟩ := bgp_some i
  have hidx := idx i
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  have hk' : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk'
  unfold hopCheck at hhop
  rw [hk'] at hhop
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at hhop
  obtain ⟨⟨hbs, hadd⟩, hall⟩ := hhop
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hbs
  obtain ⟨r0, hr0, hr0n, hkeep, hW⟩ := hk
  have hb0 : blk r0.network = true := by simp [blk, hr0n]
  have hstk : N.states Y l.sender = Y ⟨l.sender, hlt⟩ := states_lt Y hlt
  rcases hall r0 hW with h | h
  · rw [hb0] at h; cases h
  split at h
  · rename_i e he
    split at h
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hzn, hznh⟩ := h
      have hemem : e ∈ xs := by
        have hr0' : r0 ∈ (N.states Y l.sender).bgpBest := by rw [hstk]; exact hr0
        have hkeep' : keepB N.routers[l.sender] (N.states Y l.sender) r0 = true := by
          rw [hstk]; exact hkeep
        exact exports_mem' hxs hpk hadd hr0' hkeep' he
      have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
        unfold resolvedIn
        rw [hznh]
        simp only [Bool.or_eq_true]
        right
        rw [hidx, states_self]
        exact hpost l hl
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk' xs hxs
        e hemem z hz hres
      have hyn : y.network = dst := by rw [network_of_sourceKey hyk, hzn]
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
        (old := (N.states Y N.routers[i].index).bgp) hy
      have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
          (Rib.ofRoutes (N.states Y N.routers[i].index).main)
          (N.states Y N.routers[i].index).bgp cands).2 := congrArg Prod.snd heq
      rw [← hbest] at hb
      have hinv := inv_step i Y hY hx hst
      have hfits := Every.ofKeeps hinv.1
      have hoth := other_ok i hne
      have hbblk : blk b.network = true := by simp [blk, hbn, hyn]
      have hbnr : b.nonRouting = false := (hoth.2 b (hfits.2.2.1 b hb hbblk) hbblk).1
      obtain ⟨others, hothers, hmain⟩ := step_main_block hst (block_ok i)
        (by simp only [Array.all_eq_true']; intro b hb; simp [outsideB, hoth.1 b hb])
        (by rw [hidx]; exact keeps_states hY _) (fun l _ => keeps_states hY _)
        (fun l _ => keeps_states hY _)
      simp only [hp] at hmain
      have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
        unfold exposed; simp [multipath_ok i hp]
      rw [hexp] at hmain
      have hbin : b ∈ others ++ st.bgpBest.filter (!·.nonRouting) :=
        Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩)
      obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (p := dst) ⟨b, hbin, by rw [hbn, hyn], hbnr⟩
      have hy'best : y' ∈ st.bgpBest := by
        rcases Array.mem_append.mp (mem_mainRib hy') with h | h
        · exact absurd (by simp [InBlock, blk, hy'n]) (hothers y' h)
        · exact (Array.mem_filter.mp h).1
      have hy'blk : blk y'.network = true := by simp [blk, hy'n]
      have hy'U : y' ∈ U i.val := hfits.1 y' (by rw [hmain]; exact hy') hy'blk
      refine ⟨y', hy'best, hy'n, ?_, ?_⟩
      · simp only [keepB, Bool.or_eq_true]
        right
        rw [hmain]
        exact isActive_mainRib hy'
      · exact Array.mem_filter.mpr ⟨hy'U, (hoth.2 y' hy'U hy'blk).2⟩
    · simp at h
  · simp at h

/-! ## `edge0_0` -/

def e00F : Fin N.size := ⟨e00, by rw [size_eq]; decide⟩

theorem r00_eq : N.routers[e00F] = r00 := by
  have h : e00 < N.routers.size := by rw [show N.routers.size = N.size from rfl, size_eq]; decide
  simp [r00, e00F, Array.getD, h]

/-- `edge0_0` has a routing route for the destination in its main RIB. -/
def PostRoot (x : RouterState) : Prop := ∃ y ∈ x.main, blk y.network = true ∧ y.nonRouting = false

theorem postRoot_step (Y : S.States) {x : Input}
    {st : RouterState} (hst : N.routers[e00F].step N.routers (N.states Y) x = .ok st) :
    PostRoot st := by
  have h := root_ok
  simp only [rootCheck, Bool.and_eq_true, Array.any_eq_true', Bool.not_eq_true'] at h
  obtain ⟨b, hb, hbb, hbnr⟩ := h.1.1.1.2
  rw [← r00_eq] at hb
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  obtain ⟨rs, hmain, hbrs⟩ : ∃ rs, st.main = mainRib rs ∧ b ∈ rs :=
    ⟨_, hmain, by simp only [Array.mem_append]; left; left; left; left; left; exact hb⟩
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := b.network) ⟨b, hbrs, rfl, hbnr⟩
  refine ⟨y, by rw [hmain]; exact hy, by rw [hyn]; exact hbb, ?_⟩
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

theorem good_root_step (Y : S.States) {x : Input} (hY : ∀ k, Inv k (Y k))
    (hpost : PostRoot (Y e00F)) {st : RouterState}
    (hst : N.routers[e00F].step N.routers (N.states Y) x = .ok st) : Good e00F st := by
  have h := root_ok
  unfold rootCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hidx0, hext0⟩, hann0⟩, _⟩, hM⟩, hL⟩, hWv⟩ := h
  have hidx0 : r00.index = e00 := by simpa using hidx0
  have hstates : N.states Y r00.index = Y e00F := by rw [hidx0]; exact states_self Y e00F
  split at hM
  case h_2 => cases hM
  rename_i p hp
  simp only [Bool.and_eq_true] at hM
  obtain ⟨⟨hagg0, hU⟩, horigc⟩ := hM
  obtain ⟨y, hy, hyb, hynr⟩ := hpost
  have hyU : y ∈ U e00 := (Every.ofKeeps (hY e00F).1).1 y hy hyb
  have hUy := (Array.all_eq_true'.mp hU) y hyU
  simp only [Bool.or_eq_true, Bool.not_eq_true', hyb, hynr, List.any_eq_true, Bool.true_eq_false,
    Bool.false_eq_true, false_or, or_false] at hUy
  obtain ⟨⟨name, mech⟩, hnm, hmatch⟩ := hUy
  simp only [] at hmatch
  split at hmatch
  case h_2 => cases hmatch
  rename_i pol hpol
  split at hmatch
  case h_2 => cases hmatch
  rename_i z hz
  have hzn : z.network = dst := by simpa using hmatch
  rw [r00_eq] at hst
  show ∃ r ∈ st.bgpBest, r.network = dst ∧ keepB N.routers[e00F] st r = true ∧ r ∈ W e00
  rw [r00_eq]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨c, hcm, hcn⟩ := cands_originated hc hnm hpol (by rw [hstates]; exact hy) hz
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y r00.index).main) (old := (N.states Y r00.index).bgp) hcm
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (N.states Y r00.index).main)
      (N.states Y r00.index).bgp cands).2 := congrArg Prod.snd heq
  rw [← hbest] at hb
  have hfit := bgpCandidates_fit (U := U) (Uold := U e00) (Uout := W e00) hp hc
    (fun a ha => by simp at hann0; rw [hann0] at ha; simp at ha)
    (fun a ha => by simp at hagg0; rw [hagg0] at ha; simp at ha)
    horigc (fun l hl => (Array.all_eq_true'.mp hL) l hl)
    (by rw [hstates]; exact (hY e00F).1)
    (fun a _ e he => by simp at hext0; rw [hext0] at he; simp at he)
    (fun l _ => keeps_states hY _)
  have hbb : blk b.network = true := by simp [blk, hbn, hcn, hzn]
  have hbW : b ∈ W e00 := hfit b hbc hbb
  have hkeep := (Array.all_eq_true'.mp hWv) b hbW
  simp only [Bool.or_eq_true, Bool.not_eq_true', hbb] at hkeep
  refine ⟨b, hb, by rw [hbn, hcn, hzn], ?_, hbW⟩
  simp only [keepB, Bool.or_eq_true]
  left
  rcases hkeep with h | h
  · cases h
  · exact h

end FatTree.Open.K4.Trial
