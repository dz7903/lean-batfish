import experiments.fattree.runs.trial.Fabric

/-! # Routes for an external prefix in the fabric: one update gets a route -/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

/-- A router sends, over a session without add-path that advertises inactive routes, the export
of each of its best paths. -/
theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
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

/-! ## Connected routes stay in the main RIB -/

/-- A route of distance and metric 0: no route is preferred to it. -/
def zeroKey (b : Route) : Bool := b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.nonForwarding

theorem mem_mainRib_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hz : zeroKey b = true) :
    b ∈ mainRib rs := by
  simp only [zeroKey, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hz
  obtain ⟨⟨⟨ha, hm⟩, hnr⟩, _⟩ := hz
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y _
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem best_zero {routes : Array Route} {b : Route} (hb : b ∈ routes) (hz : zeroKey b = true) :
    b ∈ Rib.best routes := by
  simp only [zeroKey, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hz
  obtain ⟨⟨⟨ha, hm⟩, _⟩, _⟩ := hz
  have hk : Rib.mainPreference b = (0, 0) := by simp [Rib.mainPreference, ha, hm]
  unfold Rib.best
  cases h0 : routes[0]? with
  | none =>
    have : routes.size = 0 := by
      rcases Nat.eq_zero_or_pos routes.size with h | h
      · exact h
      · simp [Array.getElem?_eq_getElem h] at h0
    have := Array.eq_empty_of_size_eq_zero this
    subst this; simp at hb
  | some first =>
    simp only []
    apply Array.mem_filter.mpr
    refine ⟨hb, ?_⟩
    rw [hk]
    suffices ∀ (l : List Route) (k : Nat × Nat), (b ∈ l ∨ k = (0, 0)) →
        l.foldl (fun k r => if Rib.morePreferred (Rib.mainPreference r) k then Rib.mainPreference r else k) k
          = (0, 0) by
      rw [← Array.foldl_toList, this routes.toList _ (Or.inl (Array.mem_toList_iff.mpr hb))]
      rfl
    intro l
    induction l with
    | nil => intro k h; simpa using h
    | cons y ys ih =>
      intro k h
      simp only [List.foldl_cons]
      apply ih
      rcases h with h | rfl
      · rcases List.mem_cons.mp h with rfl | h
        · right
          rw [hk]
          split
          · rfl
          · rename_i hn
            obtain ⟨k1, k2⟩ := k
            simp only [Rib.morePreferred, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
              beq_iff_eq] at hn
            simp only [Prod.mk.injEq]; omega
        · exact Or.inl h
      · right
        split
        · rename_i hn
          simp [Rib.morePreferred] at hn
        · rfl

/-- Router `r` has a connected route, with key 0, to `ip`. -/
def coversB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => zeroKey b && b.network == Prefix.make ip b.network.len

/-- The main RIB has the router's routes of key 0. -/
def HasBase (r : Router) (x : RouterState) : Prop := ∀ b ∈ r.base, zeroKey b = true → b ∈ x.main

theorem resolvable_of {r : Router} {x : RouterState} (hx : HasBase r x) {ip : Ip}
    (hc : coversB r ip = true) : Bgp.resolvable (Rib.ofRoutes x.main) ip = true := by
  simp only [coversB, Array.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨j, hj, hz, hn⟩ := hc
  have hbm := hx _ (Array.getElem_mem hj) hz
  have hz' := hz
  simp only [zeroKey, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hz'
  have hoff := ofRoutes_mem hbm hz'.1.2
  have hbest : r.base[j] ∈ (Rib.ofRoutes x.main).routesAt r.base[j].network := best_zero hoff hz
  rw [hn] at hbest
  unfold Bgp.resolvable
  simp [lpm_nonempty r.base[j].network.len.isLt hbest hz'.2]


theorem routerOk_at {N : Network} (hstep : NF.SO.Model.Network.stepCheck N = true) (i : Fin N.size) :
    NF.SO.Model.RouterOk N.routers (fun c => NF.defaultNames c) N.routers[i] := by
  apply NF.SO.Model.routerOk_of
  simp only [NF.SO.Model.Network.stepCheck, Array.all_eq_true'] at hstep
  exact hstep _ (Array.getElem_mem _)

theorem update_hasBase {N : Network} (hstep : NF.SO.Model.Network.stepCheck N = true)
    (i : Fin N.size) (Y : N.system.States) (x : Input) (hnh : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) :
    HasBase N.routers[i] (N.system.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := NF.SO.Model.update_ok N hstep i Y x hnh
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro b hb hz
  show b ∈ st.main
  rw [hmain]
  apply mem_mainRib_zero _ hz
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))

/-- The link `l` into router `r` lets the tenants' routes through, and the next hop it gives
resolves at `r`. -/
def linkOpenB (N : Network) (r : Router) (l : BgpLink) (S : List Nat) : Bool :=
  match N.routers[l.sender]? with
  | none => false
  | some k =>
    sessionOkB k.config l.session.reverse && sessionOkB r.config l.session && k.bgp.isSome &&
    l.session.reverse.advertiseInactive && !l.session.reverse.additionalPaths &&
    coversB r l.session.reverse.localIp &&
    decide (4200000000 ≤ l.session.localAs) && l.session.localAs != l.session.reverse.localAs &&
    (roleOf k == 2 || (roleOf k == 1 && decide (l.session.localAs < 4200100000))) &&
    match absExport k.config l.session.reverse (knownAt (roleOf k) S) with
    | some (true, a) =>
      match absImport r.config l.session (predict (knownAt (roleOf k) S) a) with
      | some (true, _) => true
      | _ => false
    | _ => false

theorem knownAt_noAdv {τ : Nat} {S : List Nat} {r : Route} (h : Knows (knownAt τ S) r.communities) :
    r.communities.contains Bgp.noAdvertise = false := by
  apply h
  simp [knownOf, knownAt, downTag, externalTag, Bgp.noExport, Bgp.noAdvertise]

theorem knownAt_noExp {τ : Nat} {S : List Nat} {r : Route} (h : Knows (knownAt τ S) r.communities) :
    r.communities.contains Bgp.noExport = false := by
  apply h
  simp [knownOf, knownAt, downTag, externalTag, Bgp.noExport, Bgp.noAdvertise]


theorem containsAs_false {path : AsPath} {a : Nat} {τ : Nat} (hp : ASok τ path)
    (hτ : τ = 2 ∨ (τ = 1 ∧ a < 4200100000)) (ha : 4200000000 ≤ a) {b : Nat} (hab : a ≠ b) :
    Bgp.AsPath.containsAs (#[AsSet.single b] ++ path) a = false := by
  unfold Bgp.AsPath.containsAs
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Array.any_eq_true', Array.mem_append, Bgp.AsSet.contains, Array.contains_iff_mem] at h
  obtain ⟨s, hs, hm⟩ := h
  rcases hs with hs | hs
  · simp [AsSet.single] at hs; subst hs; simp [AsSet.single] at hm; exact hab hm
  · rcases hτ with rfl | ⟨rfl, hlt⟩
    · have := hp s hs a hm; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le this ha)
    · rcases hp s hs a hm with h1 | h1
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 ha)
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt h1)

theorem update_best_link {N : Network} {p : Prefix} {S : List Nat}
    (hstep : NF.SO.Model.Network.stepCheck N = true) (i : Fin N.size) (Y : N.system.States)
    (x : Input) (hnh : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) {pr : BgpProcess}
    (hpr : N.routers[i].bgp = some pr) (hidx : N.routers[i].index = i.val)
    (hbase : HasBase N.routers[i] (Y i)) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks)
    {k : Router} (hk : N.routers[l.sender]? = some k) (hlt : l.sender < N.size)
    (hopen : linkOpenB N N.routers[i] l S = true) {r0 : Route}
    (hr0 : r0 ∈ (Y ⟨l.sender, hlt⟩).bgpBest) (hr0p : r0.network = p) (hg : Good (roleOf k) S r0) :
    ∃ b ∈ (N.system.update i Y x).bgpBest, b.network = p := by
  obtain ⟨st, hst, hupd⟩ := NF.SO.Model.update_ok N hstep i Y x hnh
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hpr hbgp
  have hro := routerOk_at hstep i
  obtain ⟨k', hk', hEok⟩ := hro.bgpLinks l hl
  rw [hk] at hk'; cases hk'
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hXs : N.states Y l.sender = Y ⟨l.sender, hlt⟩ := by
    unfold Network.states; exact dif_pos hlt
  have hxs' := hxs
  rw [hXs] at hxs'
  unfold linkOpenB at hopen
  rw [hk] at hopen
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.or_eq_true, beq_iff_eq] at hopen
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hso1, hso2⟩, hkb⟩, hadv⟩, hadd⟩, hcov⟩, hAs⟩, hne⟩, hrole⟩, habs⟩ := hopen
  cases habs1 : absExport k.config l.session.reverse (knownAt (roleOf k) S) with
  | none => rw [habs1] at habs; cases habs
  | some ba =>
    obtain ⟨b1, a1⟩ := ba
    rw [habs1] at habs
    cases b1 with
    | false => cases habs
    | true =>
    simp only [] at habs
    cases habs2 : absImport N.routers[i].config l.session (predict (knownAt (roleOf k) S) a1) with
    | none => rw [habs2] at habs; cases habs
    | some ba2 =>
      obtain ⟨b2, a2⟩ := ba2
      rw [habs2] at habs
      cases b2 with
      | false => cases habs
      | true =>
      obtain ⟨v, hv⟩ := NF.SO.exportRoute_ok hEok.policies hEok.exportDefined r0
      obtain ⟨e, rfl⟩ := export_some (sessionOk_of hso1) hg.known habs1 hg.bgp (knownAt_noAdv hg.known)
        (knownAt_noExp hg.known) hv
      obtain ⟨-, ef⟩ := export_spec (sessionOk_of hso1) hg.known habs1 hv
      obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkb
      have he : e ∈ xs := exports_mem_adv hxs' hpk hadd hadv hr0 hv
      have hk1 : Knows (predict (knownAt (roleOf k) S) a1) e.communities :=
        knows_predict hg.known fun c v hv => ef.comms c (knownAt_std _ _ c v hv)
      have henh : e.nextHopIp? = some l.session.reverse.localIp := by
        simp [Route.nextHopIp?, ef.nh]
      obtain ⟨w, hw⟩ := NF.SO.importRoute_ok (s := l.session) (r := e) hro.policies (by simp [henh])
      have hpath : Bgp.AsPath.containsAs e.asPath l.session.localAs = false := by
        rw [ef.asPath]
        refine containsAs_false hg.asOk ?_ hAs hne
        rcases hrole with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2⟩
      obtain ⟨z, rfl⟩ := import_some (sessionOk_of hso2).imp hk1 (fun _ _ h => by cases h) habs2 ef.bgp hpath hw
      obtain ⟨-, imf⟩ := import_spec (sessionOk_of hso2).imp hk1 (fun _ _ h => by cases h) habs2 hw
      have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
        unfold resolvedIn
        rw [imf.nh, henh]
        simp only []
        rw [states_index hidx]
        simp [resolvable_of hbase hcov]
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e he z hw hres
      have hyn : y.network = p := by
        have := congrArg Prod.fst hyk
        simp only [sourceKey] at this
        rw [this, imf.net, ef.net, hr0p]
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pr)
        (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
        (old := (N.states Y N.routers[i].index).bgp) hy
      refine ⟨b, ?_, by rw [hbn, hyn]⟩
      have : st.bgpBest = (selectBgp (Bgp.ribSettings pr) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
        (N.states Y N.routers[i].index).bgp cands).2 := by rw [← hsel]
      rw [this]; exact hb


/-- The WAN session `e` of router `r` lets an announcement for the tenants through, and its
next hop resolves. -/
def wanOpenB (r : Router) (e : Ip × Bgp.Session) (S : List Nat) : Bool :=
  importOkB r.config e.2 && coversB r e.1 && decide (4200000000 ≤ e.2.localAs) &&
  match absImport r.config e.2 (knownWan S) (fabricPfx r.config) with
  | some (true, _) => true
  | _ => false

theorem update_best_wan {N : Network} {p : Prefix} {S : List Nat}
    (hstep : NF.SO.Model.Network.stepCheck N = true) (hp : External p) (i : Fin N.size)
    (Y : N.system.States) (x : Input) (hnh : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) {pr : BgpProcess}
    (hpr : N.routers[i].bgp = some pr) (hidx : N.routers[i].index = i.val)
    (hbase : HasBase N.routers[i] (Y i)) {a : Ip × Route} (ha : a ∈ x) (hap : a.2.network = p)
    (hio : InOrder S a.2)
    (hann : ∃ net path comms med origin, a.2 = announcement a.1 net path comms med origin)
    {e : Ip × Bgp.Session} (he : N.routers[i].externalPeers.find? (·.1 == a.1) = some e)
    (hwan : wanOpenB N.routers[i] e S = true) :
    ∃ b ∈ (N.system.update i Y x).bgpBest, b.network = p := by
  obtain ⟨st, hst, hupd⟩ := NF.SO.Model.update_ok N hstep i Y x hnh
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hpr hbgp
  have hro := routerOk_at hstep i
  have hea : e.1 = a.1 := by simpa using Array.find?_some he
  unfold wanOpenB at hwan
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwan
  obtain ⟨⟨⟨hso, hcov⟩, hAs⟩, habs⟩ := hwan
  obtain ⟨net, path, comms, med, origin, hann⟩ := hann
  have hpfx : ∀ ps b, fabricPfx N.routers[i].config ps = some b →
      psVal N.routers[i].config ps a.2.network = b := by
    rw [hap]; exact fabricPfx_sound _ hp
  cases habs1 : absImport N.routers[i].config e.2 (knownWan S) (fabricPfx N.routers[i].config) with
  | none => rw [habs1] at habs; cases habs
  | some ba =>
    obtain ⟨b1, a1⟩ := ba
    rw [habs1] at habs
    cases b1 with
    | false => cases habs
    | true =>
    have hanh : a.2.nextHopIp? = some a.1 := by rw [hann]; rfl
    obtain ⟨w, hw⟩ := NF.SO.importRoute_ok (s := e.2) (r := a.2) hro.policies (by simp [hanh])
    have hpath : Bgp.AsPath.containsAs a.2.asPath e.2.localAs = false := by
      unfold Bgp.AsPath.containsAs
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Array.any_eq_true', Bgp.AsSet.contains, Array.contains_iff_mem] at h
      obtain ⟨s, hs, hm⟩ := h
      have := hio.2.2.2.2.2 s hs _ hm
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le this hAs)
    have hb : a.2.bgp.isSome = true := by rw [hann]; rfl
    obtain ⟨z, rfl⟩ := import_some (importOk_of hso) (knows_wan hio) hpfx habs1 hb hpath hw
    obtain ⟨-, imf⟩ := import_spec (importOk_of hso) (knows_wan hio) hpfx habs1 hw
    have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
      unfold resolvedIn
      rw [imf.nh, hanh]
      simp only []
      rw [states_index hidx, ← hea]
      simp [resolvable_of hbase hcov]
    obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).1 a ha e he z hw hres
    have hyn : y.network = p := by
      have := congrArg Prod.fst hyk
      simp only [sourceKey] at this
      rw [this, imf.net, hap]
    obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pr)
      (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (old := (N.states Y N.routers[i].index).bgp) hy
    refine ⟨b, ?_, by rw [hbn, hyn]⟩
    have : st.bgpBest = (selectBgp (Bgp.ribSettings pr) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (N.states Y N.routers[i].index).bgp cands).2 := by rw [← hsel]
    rw [this]; exact hb

end FatTreeProof
