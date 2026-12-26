import experiments.fattree.runs.trial.Total

/-!
# The verification conditions of the CB-graph
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph LeanBatfish.Policy
  LeanBatfish.Reasoning

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy; simp [RouterState.routes] at hy

theorem inv_empty (p : Prefix) (S : List Nat) (v : Fin n) : Inv p S v {} :=
  ⟨allFwd_empty, fun r hr => by simp at hr, fun r hr => by simp at hr⟩

theorem routerAt_getElem?_gen (N : Network) (v : Fin N.size) :
    N.routers[v.val]? = some (routerAt N v) := by
  simp [routerAt]

theorem routerAt_eq (N : Network) (w : Fin N.size) (i : Nat) (h : i < N.size) (hw : w.val = i) :
    routerAt N w = N.routers[i] := by
  subst hw; rfl

theorem asBlocked_mono {t t' a : Nat} (h : asBlocked t a = false) (ht : t' ≤ t) :
    asBlocked t' a = false := by
  simp only [asBlocked, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at *
  omega

theorem mem_links {v : Fin n} {l : BgpLink} (hl : l ∈ (routerAt network v).bgpLinks)
    (h : l.sender < n) : (⟨l.sender, h⟩, v, l) ∈ links := by
  simp only [links, List.mem_flatMap, List.mem_filterMap]
  exact ⟨v, List.mem_finRange v, l, Array.mem_toList_iff.mpr hl, by simp [h]⟩

theorem linkOk_of {S : List Nat} (hS : S ∈ allS) {v : Fin n} {l : BgpLink}
    (hl : l ∈ (routerAt network v).bgpLinks) (h : l.sender < n) :
    linkOk S ⟨l.sender, h⟩ v l = true := by
  have := linksOk_ok
  unfold linksOk at this
  rw [List.all_eq_true] at this
  have h2 := this _ (mem_links hl h)
  rw [List.all_eq_true] at h2
  exact h2 S hS

theorem kapW_facts : ∀ S ∈ allS, (∀ t ∈ [1, 2, 3, 4, 5, 6, 7, 8], kapW S (tenantTag t) = decide (t ∈ S)) ∧
    kapW S downTag = false ∧ kapW S externalTag = false ∧ kapW S Bgp.noExport = false ∧
    kapW S Bgp.noAdvertise = false := by decide

theorem inOrder_kapW {S : List Nat} (hS : S ∈ allS) {r : Route} (h : InOrder S r) :
    ∀ c ∈ Kc, r.communities.contains c = kapW S c := by
  obtain ⟨hten, hd, he, hne, hna, _⟩ := h
  obtain ⟨kt, kd, ke, kne, kna⟩ := kapW_facts S hS
  intro c hc
  rcases (mem_Kc c).mp hc with ⟨t, htm, rfl⟩ | rfl | rfl | rfl | rfl
  · rw [kt t htm, Bool.eq_iff_iff]
    have := hten t (by simp at htm; omega) (by simp at htm; omega)
    simpa [communitiesOf_eq] using this
  · rw [kd]; exact hd
  · rw [ke]; exact he
  · rw [kne]; exact hne
  · rw [kna]; exact hna

theorem containsAs_small {p : AsPath} {a : Nat} (hp : ∀ s ∈ p, ∀ b ∈ s.asns, b < 4200000000)
    (ha : 4200000000 ≤ a) : Bgp.AsPath.containsAs p a = false := by
  cases h : Bgp.AsPath.containsAs p a with
  | false => rfl
  | true =>
    exfalso
    unfold Bgp.AsPath.containsAs Bgp.AsSet.contains at h
    obtain ⟨s, hs, hc⟩ := Array.any_eq_true'.mp h
    have h2 := hp s hs a (Array.contains_iff_mem.mp hc)
    exact absurd h2 (Nat.not_lt.mpr ha)

theorem asOk_small {t : Nat} {r : Route} (hp : ∀ s ∈ r.asPath, ∀ b ∈ s.asns, b < 4200000000) :
    AsOk t r := by
  intro s hs a ha
  have h1 := hp s hs a ha
  simp only [asBlocked, Bool.and_eq_false_iff]
  left
  simp only [decide_eq_false_iff_not, Nat.not_le]
  exact h1

/-- The candidates for the prefix of a router's BGP RIB are good. -/
theorem cands_good (p : Prefix) (hp : External p) (S : List Nat) (hS : S ∈ allS)
    (W : List (Fin n)) (v : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : Adm p S W v x) (hY : ∀ w, Inv p S w (Y w)) {bp : BgpProcess}
    (hbp : (routerAt network v).bgp = some bp) (hagg : bp.aggregates = #[])
    {cands : Array Route}
    (hc : (routerAt network v).bgpCandidates network.routers bp (network.states Y) (network.states Y v.val)
      (Rib.ofRoutes (network.states Y v.val).main) x = .ok cands) :
    ∀ y ∈ cands, y.network = p → Good S v y := by
  have F := rfacts v
  intro y hy hyp
  rcases bgpCandidates_from hc hy with ⟨pol, mech, x0, hx0, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, x0, hx0, hz⟩ | ⟨a, ha, e, he, hz⟩ | ⟨ys, hys, hyy⟩
  · -- Redistribution: the main RIB's routes for the prefix are BGP routes.
    have hnet := redistribute_network hred
    rw [states_fin] at hx0
    have hg := (hY v).2.2 x0 hx0 (hnet ▸ hyp)
    have hbgp : x0.isBgpRoute = true := by
      simp [Route.isBgpRoute, hg.1, hg.2.2.1]
    rw [redistribute_bgpRoute hbgp] at hred
    cases hred
  · rw [F.ann] at ha; simp at ha
  · -- From a neighbor.
    have hlt : l.sender < n := (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨w, hw⟩ : ∃ w : Fin n, w.val = l.sender := ⟨⟨l.sender, hlt⟩, rfl⟩
    have hkw : k = routerAt network w := by
      have h1 := (Array.getElem?_eq_some_iff.mp hk).2
      rw [routerAt_eq network w l.sender hlt hw, h1]
    rw [hkw] at hxs hk
    have Fw := rfacts w
    have hsess := F.sess l hl
    simp only [sessOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Array.isEmpty_iff] at hsess
    obtain ⟨⟨⟨⟨⟨heb, hsc⟩, hsx⟩, hmode⟩, hadd⟩, hgen⟩ := hsess
    have hst : network.states Y l.sender = Y w := hw ▸ states_fin Y w
    rw [hst] at hxs
    obtain ⟨y0, hy0, hex⟩ := exports_from hxs Fw.rib hadd hgen hx0
    have hy0p : y0.network = p := by
      rw [← (exportRoute_network hex).1, ← (importRoute_network hz).1]; exact hyp
    have hg0 := (hY w).2.1 y0 hy0 hy0p
    have hlk := linkOk_of hS hl hlt
    rw [show (⟨l.sender, hlt⟩ : Fin n) = w from (Fin.ext hw).symm] at hlk
    have hrk : ∀ name l', (routerAt network w).config.routeFilterLists.find? name = some l' → l'.permits y0.network = false :=
      fun name l' h => by rw [hy0p]; exact rfl_rejects hp (Fw.rfls name l' h)
    have hrj : ∀ name l', (routerAt network v).config.routeFilterLists.find? name = some l' →
        l'.permits y0.network = false :=
      fun name l' h => by rw [hy0p]; exact rfl_rejects hp (F.rfls name l' h)
    unfold linkOk at hlk
    cases hca : crossAbs S (tierOf w) v l with
    | none => rw [hca] at hlk; cases hlk
    | some res =>
      have habs : absCross (routerAt network w).config (routerAt network v).config l.session.reverse.localEnd.af.exportPolicy
          l.session.localEnd.af.importPolicy (kap S (tierOf w)) = some res := by
        unfold crossAbs at hca; rw [hk] at hca; exact hca
      obtain ⟨κ2, hres, hκ2, hznet, hznr, hznf, hzb, hznh, hzas, hzgen⟩ :=
        cross_safe Fw.fmt F.fmt hrk hrj heb hsc hsx rfl (good_kap hS hg0) habs hex hz
      subst hres
      rw [hca] at hlk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlk
      obtain ⟨⟨⟨hdown, hag⟩, has⟩, _⟩ := hlk
      have hdown' : tierOf w = tierOf v + 1 := by
        simp only [isDown, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdown; exact hdown.1
      have hkap : ∀ c ∈ Kc, y.communities.contains c = kap S (tierOf v) c := by
        intro c hc
        rw [hκ2 c hc]
        simp only [agreeK, List.all_eq_true, beq_iff_eq] at hag
        exact hag c hc
      obtain ⟨k1, k2, k3, k4, k5⟩ := kap_good hS hkap
      refine ⟨hzb, hznr, hzgen.trans hg0.2.2.1, k1, k2, k3, k4, k5, ?_⟩
      intro s hs a ha
      rw [hzas] at hs
      simp only [Array.mem_append, Array.mem_singleton] at hs
      rcases hs with rfl | hs
      · simp only [AsSet.single, List.mem_toArray, List.mem_singleton] at ha
        subst ha
        exact has
      · exact asBlocked_mono (hg0.2.2.2.2.2.2.2.2 s hs a ha) (by omega)
  · -- From the WAN.
    obtain ⟨hform, horder, _⟩ := hx
    have hz' := importRoute_network hz
    have hap : a.2.network = p := hz'.1 ▸ hyp
    have hin := horder a ha hap
    obtain ⟨net, path, comms, med, origin, hann⟩ := hform a ha
    have hem : e ∈ (routerAt network v).externalPeers := Array.mem_of_find?_eq_some he
    rcases F.ext with hnone | ⟨hcore, hext⟩
    · rw [hnone] at hem; simp at hem
    obtain ⟨hlas, habs⟩ := hext e hem
    obtain ⟨κ2, hκ2, hag⟩ := habs S hS
    obtain ⟨attrs, hb⟩ : ∃ attrs, a.2.bgp = some attrs := ⟨_, by rw [hann]; rfl⟩
    have hpath : attrs.asPath = path := by
      rw [hann] at hb; simp only [announcement, Option.some.injEq] at hb; rw [← hb]
    have hnh : a.2.nextHopIp? = some a.1 := by rw [hann]; rfl
    have hloop : Bgp.AsPath.containsAs attrs.asPath e.2.localAs = false := by
      rw [hpath]
      refine containsAs_small (fun s hs b hb' => ?_) hlas
      have := hin.2.2.2.2.2 s (by rw [hann]; exact hs) b hb'
      exact this
    have hrj : ∀ name l', (routerAt network v).config.routeFilterLists.find? name = some l' →
        l'.permits a.2.network = false :=
      fun name l' h => by rw [hap]; exact rfl_rejects hp (F.rfls name l' h)
    have := (import_abs F.fmt hrj rfl (inOrder_kapW hS hin) hb hnh hloop hκ2).2 κ2 rfl
    obtain ⟨z, hiz, hzk, hznet, hznr, hznf, hzb, hznh, hzas, hzgen⟩ := this
    rw [hiz] at hz
    cases hz
    have ht2 : tierOf v = 2 := by simpa [isCoreB] using hcore
    have hkap : ∀ c ∈ Kc, y.communities.contains c = kap S (tierOf v) c := by
      intro c hc
      rw [hzk c hc, ht2]
      simp only [agreeK, List.all_eq_true, beq_iff_eq] at hag
      exact hag c hc
    obtain ⟨k1, k2, k3, k4, k5⟩ := kap_good hS hkap
    refine ⟨hzb, ?_, ?_, k1, k2, k3, k4, k5, ?_⟩
    · rw [hznr, hann]; rfl
    · rw [hzgen, hann]; rfl
    · refine asOk_small (fun s hs b hb' => ?_)
      rw [hzas] at hs
      exact hin.2.2.2.2.2 s hs b hb'
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hyy
    rw [hagg] at ha; simp at ha

theorem inv_update (p : Prefix) (hp : External p) (S : List Nat) (hS : S ∈ allS)
    (W : List (Fin n)) (v : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : Adm p S W v x) (hY : ∀ w, Inv p S w (Y w)) :
    Inv p S v (network.system.update v Y x) := by
  rcases update_cases v Y x with h | ⟨st, hst, h⟩
  · rw [h]; exact hY v
  rw [h]
  have F := rfacts v
  obtain ⟨bp, hbp, hagg, hmp⟩ := F.bgp
  have hfwd : AllFwd st := by
    refine step_fwd hst F.fwd (fun k => ?_) (fun a ha => ?_)
    · unfold Network.states
      split
      · exact (hY _).1
      · exact allFwd_empty
    · obtain ⟨net, path, comms, med, origin, hann⟩ := hx.1 a ha
      show a.2.nonForwarding = false
      rw [hann]; rfl
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts hst
  simp only [routerAt_index] at hospf hisis hbgp hstat hgens
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
  have hgood := cands_good p hp S hS W v Y x hx hY hbp hagg hc
  have hbest : ∀ r ∈ st.bgpBest, r.network = p → Good S v r := by
    intro r hr hrp
    have : r ∈ (selectBgp (Bgp.ribSettings bp) (Rib.ofRoutes (network.states Y v.val).main)
        (network.states Y v.val).bgp cands).2 := by
      rw [← hsel]; exact hr
    exact hgood r (mem_selectBgp (.inr this)) hrp
  refine ⟨hfwd, hbest, fun r hr hrp => ?_⟩
  rw [hmain] at hr
  have hr := mem_mainRib hr
  simp only [Array.mem_append] at hr
  rcases hr with ((((hr | hr) | hr) | hr) | hr) | hr
  · obtain ⟨q, hq, hcont⟩ := F.base r hr
    have := hp q hq
    rw [hrp] at hcont; rw [hcont] at this; cases this
  · unfold Router.activeStatics at hstat
    rw [F.stat] at hstat
    simp [Router.collect, pure, Except.pure] at hstat
    subst hstat; simp at hr
  · unfold Router.generated at hgens
    rw [F.gens] at hgens
    simp [pure, Except.pure] at hgens
    subst hgens; simp at hr
  · unfold Router.ospfStep at hospf
    rw [F.ospf] at hospf
    simp [pure, Except.pure] at hospf
    subst hospf; simp at hr
  · unfold Router.isisStep at hisis
    rw [F.isis] at hisis
    simp [pure, Except.pure] at hisis
    subst hisis; simp at hr
  · rw [hbp] at hr
    simp only [Array.mem_filter] at hr
    have hr := hr.1
    simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hr
    exact hbest r hr hrp


/-! ## Liveness -/

/-- Updates of the fat tree's routers succeed. -/
theorem step_ok' (p : Prefix) (S : List Nat) (W : List (Fin n)) (v : Fin n) (Y : Fin n → RouterState)
    (x : Input) (hx : Adm p S W v x) :
    ∃ st, (routerAt network v).step network.routers (network.states Y) x = .ok st :=
  step_total v (network.states Y) fun a ha => by
    obtain ⟨net, path, comms, med, origin, hann⟩ := hx.1 a ha
    rw [hann]; rfl

theorem update_of_step {v : Fin n} {Y : Fin n → RouterState} {x : Input} {st : RouterState}
    (h : (routerAt network v).step network.routers (network.states Y) x = .ok st) :
    network.system.update v Y x = st := by
  rw [sys_update]; unfold Router.update; rw [h]

/-- In an update, the main RIB's routes for the prefix are best paths. -/
theorem main_in_best (p : Prefix) (hp : External p) {v : Fin n} {Y : Fin n → RouterState} {x : Input}
    {st : RouterState} (hst : (routerAt network v).step network.routers (network.states Y) x = .ok st)
    {r : Route} (hr : r ∈ st.main) (hrp : r.network = p) : r ∈ st.bgpBest := by
  have F := rfacts v
  obtain ⟨bp, hbp, hagg, hmp⟩ := F.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts hst
  simp only [routerAt_index] at hospf hisis hbgp hstat hgens
  rw [hmain] at hr
  have hr := mem_mainRib hr
  simp only [Array.mem_append] at hr
  rcases hr with ((((hr | hr) | hr) | hr) | hr) | hr
  · obtain ⟨q, hq, hcont⟩ := F.base r hr
    have := hp q hq
    rw [hrp] at hcont; rw [hcont] at this; cases this
  · unfold Router.activeStatics at hstat
    rw [F.stat] at hstat
    simp [Router.collect, pure, Except.pure] at hstat
    subst hstat; simp at hr
  · unfold Router.generated at hgens
    rw [F.gens] at hgens
    simp [pure, Except.pure] at hgens
    subst hgens; simp at hr
  · unfold Router.ospfStep at hospf
    rw [F.ospf] at hospf
    simp [pure, Except.pure] at hospf
    subst hospf; simp at hr
  · unfold Router.isisStep at hisis
    rw [F.isis] at hisis
    simp [pure, Except.pure] at hisis
    subst hisis; simp at hr
  · rw [hbp] at hr
    simp only [Array.mem_filter] at hr
    have hr := hr.1
    simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hr
    exact hr

/-- A candidate for the prefix gives the router an active best path for it. -/
theorem hasRoute_of_cand (p : Prefix) (hp : External p) (S : List Nat) (hS : S ∈ allS)
    (W : List (Fin n)) (v : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : Adm p S W v x) (hY : ∀ w, Inv p S w (Y w)) {st : RouterState}
    (hst : (routerAt network v).step network.routers (network.states Y) x = .ok st) {bp : BgpProcess}
    (hbp : (routerAt network v).bgp = some bp) {cands : Array Route}
    (hc : (routerAt network v).bgpCandidates network.routers bp (network.states Y) (network.states Y v.val)
      (Rib.ofRoutes (network.states Y v.val).main) x = .ok cands)
    (hsel : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings bp)
      (Rib.ofRoutes (network.states Y v.val).main) (network.states Y v.val).bgp cands)
    {y : Route} (hy : y ∈ cands) (hyp : y.network = p) : HasRoute p st := by
  have F := rfacts v
  obtain ⟨bp', hbp', hagg, hmp⟩ := F.bgp
  rw [hbp] at hbp'; cases hbp'
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (network.states Y v.val).main) (old := (network.states Y v.val).bgp) hy
  have hb' : b ∈ st.bgpBest := by rw [show st.bgpBest = _ from congrArg Prod.snd hsel]; exact hb
  have hbgood := cands_good p hp S hS W v Y x hx hY hbp hagg hc b (mem_selectBgp (.inr hb))
    (hbn.trans hyp)
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hex : ∃ z ∈ st.main, z.network = p := by
    rw [hmain]
    refine mainRib_nonempty ⟨b, ?_, hbn.trans hyp, hbgood.2.1⟩
    refine Array.mem_append_right _ (Array.mem_filter.mpr ⟨?_, by simp [hbgood.2.1]⟩)
    rw [hbp]; simp only [exposed, hmp, Bool.not_false, ↓reduceIte]; exact hb'
  obtain ⟨z, hz, hzn⟩ := hex
  refine ⟨z, main_in_best p hp hst hz hzn, hzn, ?_⟩
  rw [hmain] at hz ⊢; exact isActive_mainRib hz

theorem conn_update (p : Prefix) (S : List Nat) (W : List (Fin n)) (v : Fin n)
    (Y : Fin n → RouterState) (x : Input) (hx : Adm p S W v x) (hY : ∀ w, Inv p S w (Y w)) :
    ConnOk v (network.system.update v Y x) := by
  have F := rfacts v
  obtain ⟨st, hst⟩ := step_ok' p S W v Y x hx
  rw [update_of_step hst]
  have hfwd : AllFwd st := by
    refine step_fwd hst F.fwd (fun k => ?_) (fun a ha => ?_)
    · unfold Network.states
      split
      · exact (hY _).1
      · exact allFwd_empty
    · obtain ⟨net, path, comms, med, origin, hann⟩ := hx.1 a ha
      show a.2.nonForwarding = false
      rw [hann]; rfl
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have key : ∀ ip, (∃ b ∈ (routerAt network v).base, b.nonRouting = false ∧
      b.network = Prefix.make ip b.network.len) → Bgp.resolvable (Rib.ofRoutes st.main) ip = true := by
    intro ip ⟨b, hb, hnr, hnet⟩
    have hex : ∃ z ∈ st.main, z.network = b.network := by
      rw [hmain]
      refine mainRib_nonempty ⟨b, ?_, rfl, hnr⟩
      simp only [Array.mem_append]; exact .inl (.inl (.inl (.inl (.inl hb))))
    obtain ⟨z, hz, hzn⟩ := hex
    have hf : z.nonForwarding = false := hfwd.tables.1 z hz
    rw [hmain] at hz ⊢
    exact resolvable_mainRib hz hf b.network.len.isLt (by rw [hzn, hnet]; rfl)
  exact ⟨fun l hl => key _ (F.connL l hl), fun e he => key _ (F.connE e he)⟩


theorem isCore_of {c : Fin n} (h : isCoreB c = true) : IsCore network c := by
  unfold isCoreB tierOf at h
  unfold IsCore
  generalize tier (hostOf network c) = t at h ⊢
  cases t with
  | none => simp at h
  | some t => simp at h; simp [h]

theorem core_update (p : Prefix) (hp : External p) (S : List Nat) (hS : S ∈ allS)
    (W : List (Fin n)) (c : Fin n) (hc : isCoreB c = true) (hW : c ∉ W)
    (Y : Fin n → RouterState) (x : Input) (hx : Adm p S W c x) (hY : ∀ w, Inv p S w (Y w))
    (hconn : ConnOk c (Y c)) :
    HasRoute p (network.system.update c Y x) := by
  have F := rfacts c
  obtain ⟨bp, hbp, hagg, hmp⟩ := F.bgp
  obtain ⟨st, hst⟩ := step_ok' p S W c Y x hx
  rw [update_of_step hst]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  simp only [routerAt_index] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨hform, horder, hann⟩ := hx
  obtain ⟨a, ha, hap, e, he, hea⟩ := hann (isCore_of hc) hW
  -- The peer's session, as the router finds it.
  obtain ⟨e', he'⟩ : ∃ e', (routerAt network c).externalPeers.find? (·.1 == a.1) = some e' := by
    cases h : (routerAt network c).externalPeers.find? (·.1 == a.1) with
    | some e' => exact ⟨e', rfl⟩
    | none =>
      exfalso
      have := Array.find?_eq_none.mp h e he
      simp [hea] at this
  have he'm : e' ∈ (routerAt network c).externalPeers := Array.mem_of_find?_eq_some he'
  have he'1 : e'.1 = a.1 := by simpa using Array.find?_some he'
  have hin := horder a ha hap
  obtain ⟨net, path, comms, med, origin, hannc⟩ := hform a ha
  rcases F.ext with hnone | ⟨_, hext⟩
  · rw [hnone] at he'm; simp at he'm
  obtain ⟨hlas, habs⟩ := hext e' he'm
  obtain ⟨κ2, hκ2, _⟩ := habs S hS
  obtain ⟨attrs, hb⟩ : ∃ attrs, a.2.bgp = some attrs := ⟨_, by rw [hannc]; rfl⟩
  have hpath : attrs.asPath = path := by
    rw [hannc] at hb; simp only [announcement, Option.some.injEq] at hb; rw [← hb]
  have hnh : a.2.nextHopIp? = some a.1 := by rw [hannc]; rfl
  have hloop : Bgp.AsPath.containsAs attrs.asPath e'.2.localAs = false := by
    rw [hpath]
    refine containsAs_small (fun s hs b hb' => ?_) hlas
    exact hin.2.2.2.2.2 s (by rw [hannc]; exact hs) b hb'
  have hrj : ∀ name l', (routerAt network c).config.routeFilterLists.find? name = some l' →
      l'.permits a.2.network = false :=
    fun name l' h => by rw [hap]; exact rfl_rejects hp (F.rfls name l' h)
  obtain ⟨z, hiz, _, hznet, _, _, _, hznh, _, _⟩ :=
    (import_abs F.fmt hrj rfl (inOrder_kapW hS hin) hb hnh hloop hκ2).2 κ2 rfl
  have hres : resolvedIn (Rib.ofRoutes (network.states Y c.val).main) z = true := by
    simp only [resolvedIn, hznh]
    rw [states_fin, ← he'1]
    simp [hconn.2 e' he'm]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).1 a ha e' he' z hiz hres
  have hyp : y.network = p := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hznet, hap]
  exact hasRoute_of_cand p hp S hS W c Y x ⟨hform, horder, hann⟩ hY hst hbp hcands hsel hy hyp

theorem mem_openLinks' {S : List Nat} {k j : Fin n} (h : (k, j) ∈ openLinks S) :
    isDown k j = true ∧ ∃ l ∈ (routerAt network j).bgpLinks, l.sender = k.val ∧
      (∃ κ2, crossAbs S (tierOf k) j l = some (some κ2)) := by
  simp only [openLinks, List.mem_map, List.mem_filter, Bool.and_eq_true] at h
  obtain ⟨⟨k', j', l⟩, ⟨hl, hd, hc⟩, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨hd, l, ?_, ?_, ?_⟩
  · simp only [links, List.mem_flatMap, List.mem_filterMap] at hl
    obtain ⟨j'', _, l', hl', hs⟩ := hl
    split at hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨_, rfl, rfl⟩ := hs
      exact Array.mem_toList_iff.mp hl'
    · cases hs
  · simp only [links, List.mem_flatMap, List.mem_filterMap] at hl
    obtain ⟨j'', _, l', hl', hs⟩ := hl
    split at hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, _, rfl⟩ := hs
      rfl
    · cases hs
  · revert hc
    split <;> simp_all

theorem routerAt_getElem? (v : Fin n) : network.routers[v.val]? = some (routerAt network v) :=
  routerAt_getElem?_gen network v

theorem containsAs_cons {A B : Nat} {path : AsPath} (hne : A ≠ B)
    (hp : Bgp.AsPath.containsAs path B = false) :
    Bgp.AsPath.containsAs (#[AsSet.single A] ++ path) B = false := by
  unfold Bgp.AsPath.containsAs at *
  rw [Array.any_append]
  simp only [Bool.or_eq_false_iff]
  refine ⟨?_, hp⟩
  simp [Bgp.AsSet.contains, AsSet.single, Ne.symm hne]

theorem edge_update (p : Prefix) (hp : External p) (S : List Nat) (hS : S ∈ allS)
    (W : List (Fin n)) (k j : Fin n) (hkj : (k, j) ∈ openLinks S)
    (Y : Fin n → RouterState) (x : Input) (hx : Adm p S W j x) (hY : ∀ w, Inv p S w (Y w))
    (hsrc : HasRoute p (Y k)) (hconn : ConnOk j (Y j)) :
    HasRoute p (network.system.update j Y x) := by
  have F := rfacts j
  have Fk := rfacts k
  obtain ⟨bp, hbp, hagg, hmp⟩ := F.bgp
  obtain ⟨bpk, hbpk, _, _⟩ := Fk.bgp
  obtain ⟨st, hst⟩ := step_ok' p S W j Y x hx
  rw [update_of_step hst]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  simp only [routerAt_index] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨hdown, l, hl, hlk, κ2, hca⟩ := mem_openLinks' hkj
  have hk : network.routers[l.sender]? = some (routerAt network k) := by
    rw [hlk]; exact routerAt_getElem? k
  obtain ⟨r, hr, hrp, hact⟩ := hsrc
  have hg := (hY k).2.1 r hr hrp
  obtain ⟨attrs, hb⟩ := Option.isSome_iff_exists.mp hg.1
  have hsess := F.sess l hl
  simp only [sessOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Array.isEmpty_iff] at hsess
  obtain ⟨⟨⟨⟨⟨heb, hsc⟩, hsx⟩, hmode⟩, hadd⟩, hgen⟩ := hsess
  have habs : absCross (routerAt network k).config (routerAt network j).config
      l.session.reverse.localEnd.af.exportPolicy l.session.localEnd.af.importPolicy
      (kap S (tierOf k)) = some (some κ2) := by
    unfold crossAbs at hca; rw [hk] at hca; exact hca
  -- The AS path: the sender's AS is not the receiver's, which is not on the path.
  have hlok := linkOk_of hS hl (hlk ▸ k.isLt)
  rw [show (⟨l.sender, hlk ▸ k.isLt⟩ : Fin n) = k from Fin.ext hlk] at hlok
  unfold linkOk at hlok
  rw [hca] at hlok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlok
  obtain ⟨⟨⟨hd, _⟩, has1⟩, has2⟩ := hlok
  have hdown' : tierOf k = tierOf j + 1 := by
    simp only [isDown, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd; exact hd.1
  have hloop : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ r.asPath)
      l.session.localAs = false := by
    refine containsAs_cons ?_ ?_
    · intro h; rw [show l.session.reverse.localAs = l.session.remoteAs from rfl] at h
      rw [h] at has1; rw [has1] at has2; cases has2
    · cases hc : Bgp.AsPath.containsAs r.asPath l.session.localAs with
      | false => rfl
      | true =>
        exfalso
        unfold Bgp.AsPath.containsAs Bgp.AsSet.contains at hc
        obtain ⟨s, hs, hcs⟩ := Array.any_eq_true'.mp hc
        have h1 := hg.2.2.2.2.2.2.2.2 s hs _ (Array.contains_iff_mem.mp hcs)
        have h2 : asBlocked (tierOf k) l.session.localAs = true := by
          simp only [asBlocked, Bool.and_eq_true, decide_eq_true_eq] at has2 ⊢
          omega
        rw [h1] at h2; cases h2
  have hrk : ∀ name l', (routerAt network k).config.routeFilterLists.find? name = some l' →
      l'.permits r.network = false :=
    fun name l' h => by rw [hrp]; exact rfl_rejects hp (Fk.rfls name l' h)
  have hrj : ∀ name l', (routerAt network j).config.routeFilterLists.find? name = some l' →
      l'.permits r.network = false :=
    fun name l' h => by rw [hrp]; exact rfl_rejects hp (F.rfls name l' h)
  have hS' := hS
  obtain ⟨e, z, hex, hiz, hznh⟩ := cross_live Fk.fmt F.fmt hrk hrj heb hsc hsx hmode rfl
    (good_kap hS hg) hb (kap_noAdvertise S hS _ (tier_mem k)) (kap_noExport S hS _ (tier_mem k))
    hloop habs
  have hst' : network.states Y l.sender = Y k := by rw [hlk]; exact states_fin Y k
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  rw [hst'] at hxs
  have hexm := exports_mem hxs hbpk hadd hr hact hex
  have hres : resolvedIn (Rib.ofRoutes (network.states Y j.val).main) z = true := by
    simp only [resolvedIn, hznh]
    rw [states_fin]
    simp [show l.session.reverse.localIp = l.session.remoteIp from rfl, hconn.1 l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs (by rw [hst']; exact hxs) e hexm z hiz hres
  have hyp : y.network = p := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, (importRoute_network hiz).1, (exportRoute_network hex).1, hrp]
  exact hasRoute_of_cand p hp S hS W j Y x hx hY hst hbp hcands hsel hy hyp

end FatTree.Exits.K20.Trial
