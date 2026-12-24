import experiments.fattree.runs.trial.Inv

/-! Liveness: a router whose neighbor selects a shortest dst route selects one too. -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- `exports_mem`, for any route the router keeps for advertising. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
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
    · rcases hkeep with hkeep | hkeep
      · simp only [Bool.and_eq_true] at hkeep
        simp [hkeep, he, bind, Except.bind, pure, Except.pure]
      · simp [hkeep, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem bestAt_network {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {p : Prefix}
    {x : Route} (h : bestAt st main old cands p = some x) : x.network = p :=
  (arrivalOrder_network (mem_keepBest (mem_bestPath h))).2

/-- The BGP RIB selects at most one best path per prefix. -/
theorem selectBgp_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 y hy
  have h1 := bestAt_network hp
  have h2 := bestAt_network hq
  have : p = q := by rw [← h1, ← h2, hn]
  subst this
  rw [hp] at hq
  exact Option.some.inj hq

/-- A routing route of distance 0 and metric 0 is never beaten in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- A route learned over eBGP, with default weight and local preference. -/
def Learned (y : Route) : Prop :=
  y.protocol = .bgp ∧ ∃ a, y.bgp = some a ∧ a.weight = 0 ∧ a.localPreference = 100 ∧
    a.originMechanism = .learned

/-- A dst candidate of a router other than `edge0_0` is an import from a neighbor. -/
theorem cand_import {N : Network} (hN : allOkB N = true) (v : Fin N.size)
    (Y : Fin N.size → RouterState) (hY : ∀ k, Inv N k (Y k)) {p : BgpProcess}
    (hp : N.routers[v].bgp = some p) (hagg : p.aggregates = #[]) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (N.states Y v)
      (Rib.ofRoutes (N.states Y v).main) #[] = .ok cands)
    (hv0 : D N v ≠ 0) {y : Route} (hy : y ∈ cands) (hyd : y.network = FatTree.dst) :
    ∃ l ∈ N.routers[v].bgpLinks, ∃ hlt : l.sender < N.size, ∃ q,
      y.asPath = #[AsSet.single l.session.remoteAs] ++ q ∧ pathOkB (D N l.sender) q = true ∧
      ((∀ r ∈ (Y ⟨l.sender, hlt⟩).bgpBest, r.network = FatTree.dst →
        r.asPath.size = D N l.sender) → q.size = D N l.sender) ∧
      y.nonRouting = false ∧ Learned y ∧
      y.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp) := by
  have F := facts hN v
  rcases bgpCandidates_from' hc hy with
    ⟨name, mech, pol, hnm, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ |
    ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
  · rw [states_eq] at hx
    have hxd : x.network = FatTree.dst := (redistribute_network hred).symm.trans hyd
    by_cases hb : x.isBgpRoute = true
    · rw [redistribute_bgpRoute hb] at hred; cases hred
    rcases (hY v).2 x hx hxd with hxb | hxb
    · have := rinv_parts ((hY v).1 x hxb hxd)
      exact absurd (by simp [Route.isBgpRoute, this.1, this.2.1]) hb
    · exact absurd (F.base x hxb hxd) hv0
  · rw [F.ann] at ha; simp at ha
  · have LF := linkFacts (F.links l hl)
    have hk' : N.routers[l.sender]'LF.lt = k := by
      rw [Array.getElem?_eq_getElem LF.lt] at hk; exact Option.some.inj hk
    subst hk'
    let kk : Fin N.size := ⟨l.sender, LF.lt⟩
    have hxs' : N.routers[kk].exports (Y kk) l.session.reverse = .ok xs := by
      rw [← states_eq Y kk]; exact hxs
    have hxd : x.network = FatTree.dst := (importRoute_network himp).1.symm.trans hyd
    obtain ⟨q, hq, hqok, _, _, hnr, _, _, hall, hw, hlp⟩ :=
      exports_dst hN kk (hY kk) LF.send hxs' hx hxd
    obtain ⟨a, ha, _, _, hpath, _, _, hnr', _, hpr, hbgp⟩ := import_spec LF.imp LF.ebgp himp
    rw [ha] at hw hlp
    simp only [Option.map_some, Option.some.injEq] at hw hlp
    refine ⟨l, hl, LF.lt, q, by rw [hpath, hq]; rfl, hqok, hall, by rw [hnr', hnr],
      ⟨hpr, _, hbgp, hw, hlp, rfl⟩, by rw [hbgp]; rfl⟩
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
    rw [hagg] at ha; simp at ha

theorem prefCmp_len {c s : Route} (hc : Learned c) (hs : Learned s)
    (hlt : AsPath.length s.asPath < AsPath.length c.asPath) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  obtain ⟨hcp, ac, hca, hcw, hcl, _⟩ := hc
  obtain ⟨hsp, as, hsa, hsw, hsl, _⟩ := hs
  simp only [Route.asPath, hca, hsa, Option.map_some, Option.getD_some] at hlt
  unfold Bgp.prefCmp
  simp only [hca, hsa, Option.getD_some, hcw, hsw, hcl, hsl, hcp, hsp, Bgp.cmpHigher, Bgp.cmpLower]
  constructor
  · simp [show ¬ (AsPath.length as.asPath > AsPath.length ac.asPath) by omega, hlt]
  · simp [show ¬ (AsPath.length ac.asPath < AsPath.length as.asPath) by omega, hlt]

theorem beats {c s : Route} (hc : Learned c) (hs : Learned s)
    (hlt : AsPath.length s.asPath < AsPath.length c.asPath) (st : Bgp.RibSettings)
    (igp arr : Route → Nat) :
    Bgp.comparePreference st igp arr c s < 0 ∧ Bgp.comparePreference st igp arr s c > 0 := by
  have h := prefCmp_len hc hs hlt
  obtain ⟨_, ac, hca, _, _, hco⟩ := hc
  obtain ⟨_, as, hsa, _, _, hso⟩ := hs
  exact Bgp.beats_of_prefCmp st (by simp [hsa, BgpAttrs.isTrackableLocal, hso])
    (by simp [hca, BgpAttrs.isTrackableLocal, hco]) h.1 h.2 igp arr

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- The main RIB is built from the router's base routes (among others). -/
def Conn (N : Network) (v : Fin N.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ N.routers[v].base, b ∈ rs

/-- The router selects a dst route it advertises, and all the dst routes it selects have the
length of its distance. -/
def Sel (N : Network) (v : Fin N.size) (x : RouterState) : Prop :=
  Conn N v x ∧
  (∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧
    (r.bgp.map (·.receivedFrom) = some .self ∨ r ∈ x.main)) ∧
  (∀ r ∈ x.bgpBest, r.network = FatTree.dst → r.asPath.size = D N v)

theorem conn_update {N : Network} (hN : allOkB N = true) (hS : N.stepCheck = true)
    (v : Fin N.size) (Y : Fin N.size → RouterState) : Conn N v (N.system.update v Y #[]) := by
  obtain ⟨st, hstep, hupd⟩ := update_ok N hS v Y #[] (by simp)
  rw [hupd]
  obtain ⟨p, hp, _, hagg, hbgp, hmain⟩ := step_shape hN v hstep
  exact ⟨_, hmain, fun b hb => Array.mem_append_left _ hb⟩

theorem containsAs_append (a b : AsPath) (x : Nat) :
    Bgp.AsPath.containsAs (a ++ b) x = (Bgp.AsPath.containsAs a x || Bgp.AsPath.containsAs b x) := by
  unfold Bgp.AsPath.containsAs; simp [Array.any_append]

theorem containsAs_single (a x : Nat) :
    Bgp.AsPath.containsAs #[AsSet.single a] x = (a == x) := by
  unfold Bgp.AsPath.containsAs; simp [Bgp.AsSet.contains, AsSet.single]
  by_cases h : x = a
  · subst h; simp
  · have h' : a ≠ x := fun e => h e.symm
    simp [h, h']

/-- Resolution of a neighbor's address through the connected route. -/
theorem resolves {N : Network} (hN : allOkB N = true) (v : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) {x : RouterState} (hc : Conn N v x) :
    Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true := by
  obtain ⟨rs, hm, hb⟩ := hc
  obtain ⟨b, hbm, hnet, hnr, hnf, ha, hme⟩ := (linkFacts ((facts hN v).links l hl)).conn
  rw [hm]
  exact resolvable_mainRib (mem_mainRib_zero (hb b hbm) hnr ha hme) hnf (by decide) hnet

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- **The liveness step.** If router `v` reads, over link `l`, a neighbor one hop closer to
`edge0_0` that selects shortest dst routes, and its own main RIB has its connected routes, its
update selects shortest dst routes too. -/
theorem sel_update {N : Network} (hN : allOkB N = true) (hS : N.stepCheck = true)
    (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) (hlt : l.sender < N.size)
    (hD : D N v = D N l.sender + 1) (Y : Fin N.size → RouterState) (hY : ∀ k, Inv N k (Y k))
    (hcv : Conn N v (Y v)) (hk : Sel N ⟨l.sender, hlt⟩ (Y ⟨l.sender, hlt⟩)) :
    Sel N v (N.system.update v Y #[]) := by
  have F := facts hN v
  have LF := linkFacts (F.links l hl)
  let kk : Fin N.size := ⟨l.sender, hlt⟩
  have FK := facts hN kk
  have sf : SendFacts N N.routers[kk] l.session.reverse := LF.send
  obtain ⟨st, hstep, hupd⟩ := update_ok N hS v Y #[] (by simp)
  rw [hupd]
  obtain ⟨p, hp, _, hagg, hbgp, hmain⟩ := step_shape hN v hstep
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hv0 : D N v ≠ 0 := by omega
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (N.states Y v).main)
      (N.states Y v).bgp cands).2 := by rw [← hres]
  -- the neighbor's route and its export
  have hkk : N.routers[l.sender]? = some N.routers[kk] := Array.getElem?_eq_getElem hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hkk
  obtain ⟨⟨rs, hm, _⟩, ⟨r, hr, hrd, hkeep⟩, hall⟩ := hk
  obtain ⟨hrb, _, hrc, hrp⟩ := rinv_parts ((hY kk).1 r hr hrd)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hrb
  obtain ⟨pre, hpre⟩ := Option.isSome_iff_exists.mp
    (preExport_some sf.ebgp sf.mode ha (by simpa [Route.communities, ha] using hrc))
  obtain ⟨_, hpn, hnh, _, hpath, _⟩ := preExport_spec hpre
  let s := l.session.reverse
  let e := Bgp.postExport s r.nextHopIp? pre
  have he : Bgp.exportRoute N.routers[kk].config s r = .ok (some e) := by
    rw [export_eq sf.exportId, hpre]; rfl
  obtain ⟨pk, hpk, _, _⟩ := FK.bgp
  have hxs' : N.routers[kk].exports (Y kk) s = .ok xs := by
    rw [← states_eq Y kk]; exact hxs
  have hemem : e ∈ xs := by
    refine exports_mem' hxs' hpk sf.noAdd hr ?_ he
    rcases hkeep with h | h
    · left
      have h3 : N.routers[(kk : Nat)].config.exportBgpFromBgpRib = true := FK.fromRib
      simp [h3, h]
    · right; rw [hm] at h ⊢; exact isActive_mainRib h
  obtain ⟨hen, hea, _, heb, _, _, hen', _, _, _, _⟩ := postExport_spec (nh := r.nextHopIp?) (pre := pre)
    sf.ebgp sf.sc sf.sec
  obtain ⟨ae, hae⟩ := Option.isSome_iff_exists.mp heb
  -- the import at `v`
  have hdk : dA l.session.remoteAs = D N l.sender := by
    have := sf.das
    have h2 : N.routers[kk].index = l.sender := LF.sidx
    rw [h2] at this; exact this
  have hcont : Bgp.AsPath.containsAs ae.asPath l.session.localAs = false := by
    have : ae.asPath = #[AsSet.single l.session.remoteAs] ++ r.asPath := by
      have h1 : (Bgp.postExport l.session.reverse r.nextHopIp? pre).asPath = ae.asPath := by
        simp [Route.asPath, hae]
      rw [← h1, hea, hpath]; rfl
    rw [this, containsAs_append, containsAs_single, pathOk_noLoop hrp (hall r hr hrd)
      (by rw [LF.das, hD])]
    have : l.session.remoteAs ≠ l.session.localAs := by
      intro h; have := LF.das; rw [← h, hdk] at this; omega
    simp [this]
  obtain ⟨z, hz⟩ := import_some (c := N.routers[v].config) LF.imp hae hcont (hen' hnh)
  obtain ⟨_, _, _, hzn, hzp, _, _, _, hznh, hzpr, hzb⟩ := import_spec LF.imp LF.ebgp hz
  have hzres : resolvedIn (Rib.ofRoutes (N.states Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh _ (hen' hnh)]
    simp only [Bool.or_eq_true]
    right
    rw [states_eq]
    exact resolves hN v hl hcv
  obtain ⟨y, hy, hsk⟩ := (bgpCandidates_mem hc).2 l hl _ hkk xs hxs e hemem z hz hzres
  have hzd : z.network = FatTree.dst := by rw [hzn, hen, hpn, hrd]
  have hyd : y.network = FatTree.dst := by
    have := congrArg Prod.fst hsk; simp only [sourceKey] at this; rw [this, hzd]
  -- the candidate from the same source has the shortest length
  have hyS : y.asPath.size = D N v := by
    obtain ⟨l', hl', hlt', q, hyp, _, hall', _, _, hrf⟩ := cand_import hN v Y hY hp hagg hc hv0 hy hyd
    have hrf' : y.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp) := by
      have := congrArg (fun x => x.2.1) hsk; simp only [sourceKey] at this; rw [this, hzb]; rfl
    rw [hrf] at hrf'
    have hip : l'.session.remoteIp = l.session.remoteIp := by simpa using hrf'
    have hs' := LF.uniq l' hl' hip
    have hq : q.size = D N l'.sender := by
      apply hall'
      intro r' hr' hr'd
      have : (⟨l'.sender, hlt'⟩ : Fin N.size) = kk := Fin.ext hs'
      rw [this] at hr'
      rw [hs']; exact hall r' hr' hr'd
    rw [hyp, Array.size_append, hq, hs', hD]; simp [Nat.add_comm]
  -- every dst route the router selects has that length
  have hall_v : ∀ x ∈ st.bgpBest, x.network = FatTree.dst → x.asPath.size = D N v := by
    rw [hbest]
    refine selectBgp_dominant (S := fun c => c.asPath.size = D N v) ⟨y, hy, hyd, hyS⟩ ?_
    intro c hcm hcd hcS s' hsm hsd hsS igp arr
    obtain ⟨_, _, _, _, _, _, _, _, hcl, _⟩ := cand_import hN v Y hY hp hagg hc hv0 hcm hcd
    obtain ⟨_, _, _, _, _, _, _, _, hsl, _⟩ := cand_import hN v Y hY hp hagg hc hv0 hsm hsd
    have hcr := rinv_parts (cand_rinv hN v Y hY hp hagg hc hcm hcd)
    have hsr := rinv_parts (cand_rinv hN v Y hY hp hagg hc hsm hsd)
    have hcg : gB c.asPath.toList = true := by
      have := hcr.2.2.2; simp only [pathOkB, Bool.and_eq_true] at this; exact this.1.1
    have hsg : gB s'.asPath.toList = true := by
      have := hsr.2.2.2; simp only [pathOkB, Bool.and_eq_true] at this; exact this.1.1
    have hcge : D N v ≤ c.asPath.size := by
      have := hcr.2.2.2; simp only [pathOkB, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.2
    refine beats hcl hsl ?_ _ igp arr
    rw [length_eq hcg, length_eq hsg]
    try simp only at hcS hsS
    omega
  refine ⟨conn_update hN hS v Y |>.elim (fun rs h => ⟨rs, ?_⟩), ?_, hall_v⟩
  · rw [hupd] at h; exact h
  obtain ⟨b, hb, hbd⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y v).main) (old := (N.states Y v).bgp) hy
  rw [hyd] at hbd
  rw [← hbest] at hb
  refine ⟨b, hb, hbd, Or.inr ?_⟩
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
  obtain ⟨_, _, _, _, _, _, _, hbnr, _, _⟩ := cand_import hN v Y hY hp hagg hc hv0 hbc hbd
  rw [hmain]
  refine mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩))
    hbnr ?_
  intro y' hy' hy'n _
  rcases Array.mem_append.mp hy' with h | h
  · exact absurd (F.base y' h (hy'n.trans hbd)) hv0
  · have h := (Array.mem_filter.mp h).1
    rw [hbest] at h hb
    exact selectBgp_unique h hb hy'n

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

theorem set_keeps_network {acc : Array Route} {i : Nat} {r : Route}
    (hi : ∀ h : i < acc.size, acc[i].network = r.network) {n : Prefix}
    (h : ∃ y ∈ acc, y.network = n) : ∃ y ∈ acc.set! i r, y.network = n := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  rw [Array.set!_eq_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    exact ⟨r, Array.mem_setIfInBounds hj, (hi hj).symm⟩
  · refine ⟨acc[j], ?_, rfl⟩
    rw [← Array.getElem_setIfInBounds_ne hj hij]
    exact Array.getElem_mem _

/-- `localBest` keeps a route of each network. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this l #[] (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    -- the step keeps a route of each network, and adds one of `a`'s
    have key : ∀ n, (n = a.network ∨ ∃ y ∈ acc, y.network = n) → ∃ y ∈ (
        let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc), y.network = n := by
      intro n hn
      simp only []
      split
      · rcases hn with rfl | ⟨y, hy, rfl⟩
        · exact ⟨a, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        have hnet : acc[i].network = a.network := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
        have hn' : ∃ y ∈ acc, y.network = n := by
          rcases hn with rfl | h
          · exact ⟨acc[i], Array.getElem_mem _, hnet⟩
          · exact h
        split
        · exact set_keeps_network (fun _ => hnet) hn'
        · exact hn'
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (key _ (Or.inl rfl)))
      · exact ih _ (Or.inl h)
    · exact ih _ (Or.inr (key _ (Or.inr h)))

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- A route the router originates gives a candidate for its network. -/
theorem originated_cand {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {y0 : Route} (hred : Bgp.redistribute r.config p pol mech x = .ok (some y0)) :
    ∃ y ∈ cands, y.network = y0.network := by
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
    unfold bgpOrigination at hnm; exact hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  simp only [hpol] at hzs
  have hy0 : y0 ∈ zs := collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[y0])
    (by simp [hred, bind, Except.bind, pure, Except.pure]) (by simp)
  have hy0o : y0 ∈ originated := collect_mem horig hnm' (zs := zs) (by simp only [hpol]; exact hzs) hy0
  obtain ⟨y1, hy1, hn1⟩ := localBest_network (p := p) hy0o
  obtain ⟨y, hy, hk⟩ := evictSameSource_source (rs := localBest p originated ++
    (announced ++ received ++ external).filter (fun x => match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (x := y1) (by simp [hy1])
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hn1]

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

theorem orig_facts {N : Network} (hN : allOkB N = true) (v : Fin N.size) {p : BgpProcess}
    (hp : N.routers[v].bgp = some p) {name : Option String} {mech : OriginMechanism}
    {pol : RoutingPolicy} (hnm : (name, mech) ∈ bgpOrigination N.routers[v].config p)
    (hpol : name.bind N.routers[v].config.routingPolicies.find? = some pol) {b : Route}
    (hb : b ∈ N.routers[v].base) (hbd : b.network = FatTree.dst) {y : Route}
    (hred : Bgp.redistribute N.routers[v].config p pol mech b = .ok (some y)) :
    rinvB (D N v) y = true ∧ y.asPath.size = 0 ∧ y.bgp.map (·.receivedFrom) = some .self := by
  have h := (facts hN v).orig
  simp only [origOkB, hp, Bool.and_eq_true, List.all_eq_true] at h
  have h := h.2 (name, mech) hnm
  simp only [hpol, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h b hb with h | h
  · exact absurd hbd h
  · rw [hred] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.2, h.2⟩

theorem e00_facts {N : Network} (h : e00OkB N = true) :
    ∃ h300 : 300 < N.size, ∃ b ∈ (N.routers[300]'h300).base, b.network = FatTree.dst ∧
      b.nonRouting = false ∧ b.admin = 0 ∧ b.metric = 0 ∧
      ∃ p, (N.routers[300]'h300).bgp = some p ∧ ∃ name mech pol,
        (name, mech) ∈ bgpOrigination (N.routers[300]'h300).config p ∧
        name.bind (N.routers[300]'h300).config.routingPolicies.find? = some pol ∧
        ∃ y0, Bgp.redistribute (N.routers[300]'h300).config p pol mech b = .ok (some y0) := by
  unfold e00OkB at h
  cases hr : N.routers[300]? with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    have h300 : 300 < N.size := by
      rcases Nat.lt_or_ge 300 N.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at hr; cases hr
    have hr' : N.routers[300]'h300 = r := by
      rw [Array.getElem?_eq_getElem h300] at hr; exact Option.some.inj hr
    refine ⟨h300, ?_⟩
    rw [hr']
    simp only [Array.any_eq_true] at h
    obtain ⟨j, hj, hb⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
    obtain ⟨⟨⟨⟨hn, hnr⟩, ha⟩, hm⟩, hrest⟩ := hb
    refine ⟨_, Array.getElem_mem hj, hn, hnr, ha, hm, ?_⟩
    split at hrest
    · rename_i p hp
      simp only [List.any_eq_true] at hrest
      obtain ⟨⟨name, mech⟩, hnm, hpol⟩ := hrest
      split at hpol
      · rename_i pol hpol'
        split at hpol
        · rename_i y0 hy0
          exact ⟨p, hp, name, mech, pol, hnm, hpol', y0, hy0⟩
        · cases hpol
      · cases hpol
    · cases hrest

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- **The liveness base.** `edge0_0`, once its main RIB has its base routes, selects its own
dst route. -/
theorem sel_e00 {N : Network} (hN : allOkB N = true) (hS : N.stepCheck = true)
    (he : e00OkB N = true) (h300 : 300 < N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k, Inv N k (Y k)) (hcv : Conn N ⟨300, h300⟩ (Y ⟨300, h300⟩)) :
    Sel N ⟨300, h300⟩ (N.system.update ⟨300, h300⟩ Y #[]) := by
  let v : Fin N.size := ⟨300, h300⟩
  have F := facts hN v
  have hD0 : D N v = 0 := F.d0.mpr rfl
  obtain ⟨st, hstep, hupd⟩ := update_ok N hS v Y #[] (by simp)
  rw [hupd]
  obtain ⟨p, hp, _, hagg, hbgp, hmain⟩ := step_shape hN v hstep
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (N.states Y v).main)
      (N.states Y v).bgp cands).2 := by rw [← hres]
  -- every dst candidate is the router's own route
  have hown : ∀ c ∈ cands, c.network = FatTree.dst →
      c.asPath.size = 0 ∧ c.bgp.map (·.receivedFrom) = some .self := by
    intro c hcm hcd
    rcases bgpCandidates_from' hc hcm with
      ⟨name, mech, pol, hnm, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ |
      ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
    · rw [states_eq] at hx
      have hxd : x.network = FatTree.dst := (redistribute_network hred).symm.trans hcd
      by_cases hb : x.isBgpRoute = true
      · rw [redistribute_bgpRoute hb] at hred; cases hred
      rcases (hY v).2 x hx hxd with hxb | hxb
      · have := rinv_parts ((hY v).1 x hxb hxd)
        exact absurd (by simp [Route.isBgpRoute, this.1, this.2.1]) hb
      · have := orig_facts hN v hp hnm hpol hxb hxd hred
        exact ⟨this.2.1, this.2.2⟩
    · rw [F.ann] at ha; simp at ha
    · exfalso
      have LF := linkFacts (F.links l hl)
      have hk' : N.routers[l.sender]'LF.lt = k := by
        rw [Array.getElem?_eq_getElem LF.lt] at hk; exact Option.some.inj hk
      subst hk'
      let kk : Fin N.size := ⟨l.sender, LF.lt⟩
      have hxs' : N.routers[kk].exports (Y kk) l.session.reverse = .ok xs := by
        rw [← states_eq Y kk]; exact hxs
      have hxd : x.network = FatTree.dst := (importRoute_network himp).1.symm.trans hcd
      obtain ⟨q, hq, hqok, _⟩ := exports_dst hN kk (hY kk) LF.send hxs' hx hxd
      obtain ⟨a, ha, hcont, _⟩ := import_spec LF.imp LF.ebgp himp
      have hpa : a.asPath = x.asPath := by simp [Route.asPath, ha]
      have hloc : l.session.localAs = e00As := LF.d0.mpr hD0
      rw [hpa, hq, containsAs_append, containsAs_single, hloc] at hcont
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hcont
      by_cases hk0 : D N l.sender = 0
      · exact hcont.1 (LF.d0s.mp hk0)
      · have := pathOk_e00 hqok (by show 1 ≤ D N l.sender; omega)
        rw [hcont.2] at this; cases this
    · simp at ha
    · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys c hy'
      rw [hagg] at ha; simp at ha
  -- its own route is a candidate
  obtain ⟨h300', b, hb, hbd, hbnr, hba, hbm, p', hp', name, mech, pol, hnm, hpol, y0, hred⟩ :=
    e00_facts he
  have hpp : p' = p := by
    have : N.routers[(v : Nat)].bgp = some p := hp
    rw [hp'] at this; exact Option.some.inj this
  rw [hpp] at hnm hred
  obtain ⟨rs, hm, hbase⟩ := hcv
  have hbm' : b ∈ (N.states Y v).main := by
    rw [states_eq, hm]; exact mem_mainRib_zero (hbase b hb) hbnr hba hbm
  obtain ⟨y, hy, hyn⟩ := originated_cand hc hnm hpol hbm' hred
  have hyd : y.network = FatTree.dst := by rw [hyn, redistribute_network hred, hbd]
  obtain ⟨bb, hbb, hbbd⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y v).main) (old := (N.states Y v).bgp) hy
  rw [hyd] at hbbd
  refine ⟨?_, ⟨bb, hbest ▸ hbb, hbbd, Or.inl (hown bb (mem_selectBgp (Or.inr hbb)) hbbd).2⟩, ?_⟩
  · have := conn_update hN hS v Y; rw [hupd] at this; exact this
  · intro x hx hxd
    rw [hbest] at hx
    rw [(hown x (mem_selectBgp (Or.inr hx)) hxd).1, hD0]

end FatTree.Plain.K20.Proof
