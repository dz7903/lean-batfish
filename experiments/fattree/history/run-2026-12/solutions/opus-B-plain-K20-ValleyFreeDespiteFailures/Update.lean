import experiments.fattree.runs.trial.Cands
import experiments.fattree.runs.trial.Paths

/-!
# One update of a router of the fat tree
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning FatTree

section
variable {N : Network} {e0 : Nat} {R0 C0 : Route}

/-- What the checks say about a router. -/
structure RouterFacts (N : Network) (e0 : Nat) (R0 C0 : Route) (v : Nat) (r : Router) : Prop where
  index : r.index = v
  rib : r.config.exportBgpFromBgpRib = true
  ann : r.announcements = #[]
  stat : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  tier : ∃ t, tier (host N v) = some t
  proc : ∃ p, r.bgp = some p ∧ p.multipathEbgp = false ∧ p.multipathIbgp = false ∧
    p.aggregates = #[] ∧ p.independentNetworkPolicy = none ∧
    (v = e0 → ∃ pol, p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol ∧
      Bgp.redistribute r.config p pol .redistribute C0 = .ok (some R0))
  base : ∀ x ∈ r.base, x.network = dst → v = e0 ∧ x = C0
  links : ∀ l ∈ r.bgpLinks, linkB N v r l = true

/-- What the checks say about everything else. -/
structure GlobalFacts (N : Network) (e0 : Nat) (R0 C0 : Route) : Prop where
  step : N.stepCheck = true
  e0lt : e0 < N.size
  d0 : dist N e0 = 0
  up0 : up N e0 = true
  t0 : tierN N e0 = 0
  routers : ∀ v : Fin N.size, RouterFacts N e0 R0 C0 v.val N.routers[v]
  c0net : C0.network = dst
  c0bgp : C0.bgp = none
  c0nr : C0.nonRouting = false
  c0base : ∀ h : e0 < N.size, C0 ∈ (N.routers[e0]'h).base
  c0adm : C0.admin = 0
  c0met : C0.metric = 0
  r0net : R0.network = dst
  r0proto : R0.protocol = .bgp
  r0gen : R0.generated = false
  r0path : R0.asPath = #[]
  r0bgp : ∃ a, R0.bgp = some a ∧ a.communities = {} ∧ a.receivedFrom = .self ∧
    a.weight = 32768 ∧ a.localPreference = 100 ∧ a.pathId = none ∧ a.isTrackableLocal = true

theorem routerFacts_of {v : Nat} {r : Router} (h : routerB N e0 R0 C0 v r = true) :
    RouterFacts N e0 R0 C0 v r := by
  simp only [routerB, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Array.all_eq_true', Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hrib⟩, hann⟩, hstat⟩, hgen⟩, hospf⟩, hisis⟩, _⟩, _⟩, htier⟩, hproc⟩,
    hbase⟩, hlinks⟩ := h
  refine ⟨hidx, hrib, hann, hstat, hgen, hospf, hisis, htier, ?_, ?_, hlinks⟩
  · split at hproc
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff,
        Option.isNone_iff_eq_none] at hproc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hproc
      refine ⟨p, hp, h1, h2, h3, h4, fun hv => ?_⟩
      subst hv
      simp only [beq_self_eq_true, ↓reduceIte] at h5
      split at h5
      · rename_i pol hpol
        refine ⟨pol, hpol, ?_⟩
        split at h5
        · rename_i y hy
          simp only [beq_iff_eq] at h5
          rw [hy, h5]
        · cases h5
      · cases h5
    · cases hproc
  · intro x hx hxn
    have := hbase x hx
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd hxn h
    · exact h

theorem globalFacts_of (h : checkB N e0 R0 C0 = true) : GlobalFacts N e0 R0 C0 := by
  simp only [checkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.all_eq_true',
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstep, he0⟩, hd0⟩, hup0⟩, ht0⟩, hall⟩, hc0n⟩, hc0b⟩, hc0nr⟩, hc0base⟩,
    hc0adm⟩, hc0met⟩, hr0n⟩, hr0p⟩, hr0g⟩, hr0path⟩, hr0⟩ := h
  refine ⟨hstep, he0, hd0, hup0, ht0, fun v => ?_, hc0n, hc0b, hc0nr, fun h => ?_, hc0adm, hc0met, hr0n, hr0p, hr0g, hr0path, ?_⟩
  · apply routerFacts_of
    have hlt : v.val < N.routers.zipIdx.size := by simp
    have := hall _ (Array.getElem_mem hlt)
    rw [Array.getElem_zipIdx] at this
    simpa using this
  · rw [Array.getElem?_eq_getElem h] at hc0base
    simpa using hc0base
  · split at hr0
    · rename_i a ha
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hr0
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hr0
      exact ⟨a, ha, h1, h2, h3, h4, h5, h6⟩
    · cases hr0


theorem states_eq (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states]

/-- The shape of an update. -/
theorem update_shape (G : GlobalFacts N e0 R0 C0) (v : Fin N.size) (Y : N.system.States) :
    ∃ p cands, N.routers[v].bgp = some p ∧
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
        .ok cands ∧
      (N.system.update v Y #[]).bgpBest =
        (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 ∧
      (N.system.update v Y #[]).main = mainRib (N.routers[v].base ++
        (N.system.update v Y #[]).bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N G.step v Y #[] (by simp)
  rw [hupd]
  have F := G.routers v
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  have hold : N.states Y N.routers[v].index = Y v := by rw [F.index]; exact states_eq Y v
  rw [hold] at hospf hisis hbgp hstat hgens
  obtain ⟨p, hp, hm1, hm2, _, _, _⟩ := F.proc
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, cands, hp, hcands, by rw [← hres], ?_⟩
  rw [hmain]
  unfold Router.ospfStep at hospf
  simp only [F.ospf, pure, Except.pure, Except.ok.injEq] at hospf
  subst hospf
  unfold Router.isisStep at hisis
  simp only [F.isis, pure, Except.pure, Except.ok.injEq] at hisis
  subst hisis
  unfold Router.activeStatics at hstat
  simp only [F.stat, Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hstat
  subst hstat
  unfold Router.generated at hgens
  simp only [F.gen, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hgens
  subst hgens
  have hp' : N.routers[v.val].bgp = some p := hp
  simp [hp', exposed, Bgp.ribSettings, hm1, hm2]


/-- What the checks say about a link. -/
structure LinkFacts (N : Network) (v : Nat) (r : Router) (l : BgpLink) : Prop where
  lt : l.sender < N.size
  ne : l.sender ≠ v
  sess : ∀ k, N.routers[l.sender]? = some k → SessionOk k.config r.config l.session
  noadd : l.session.reverse.additionalPaths = false
  adv : l.session.reverse.advertiseInactive = true
  gen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  covers : coversB r l.session.remoteIp = true
  uniq : ∀ l' ∈ r.bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender
  asv : asDist N l.session.localAs = some (dist N v)
  dle : dist N v ≤ dist N l.sender + 1
  step : dist N v = dist N l.sender + 1 → asDist N l.session.remoteAs = some (dist N l.sender) ∧
    tierOfAs N l.session.remoteAs = some (tierN N l.sender) ∧
    (up N l.sender = true ∨ (tierN N v ≤ tierN N l.sender ∧ up N v = false)) ∧
    (up N l.sender = false ∨ tierN N l.sender ≤ tierN N v ∨ up N v = false)

theorem linkFacts_of {v : Nat} {r : Router} {l : BgpLink} (h : linkB N v r l = true) :
    LinkFacts N v r l := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
    Array.isEmpty_iff, Option.isNone_iff_eq_none, beq_iff_eq, Array.all_eq_true',
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hne⟩, hebgp⟩, hadd⟩, hradd⟩, hadv⟩, halw⟩, hcom⟩, hext⟩, hgen⟩,
    himp⟩, htriv⟩, hcov⟩, huniq⟩, hasv⟩, hdle⟩, hstep⟩ := h
  refine ⟨hlt, hne, fun k hk => ?_, hradd, hadv, hgen, hcov, fun l' hl' he => ?_, hasv, hdle, fun hd => ?_⟩
  · rw [hk] at htriv
    exact ⟨hebgp, halw, hcom, hext, himp, htriv⟩
  · rcases huniq l' hl' with h | h
    · exact absurd he h
    · exact h
  · rcases hstep with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact absurd hd h
    · refine ⟨h1, h2, h3, ?_⟩
      rcases h4 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)


/-- **The candidates for the destination**: `edge0_0`'s own route, or a neighbor's best path
moved over the session. -/
theorem cand_cases (G : GlobalFacts N e0 R0 C0) (v : Fin N.size) (Y : N.system.States)
    (hY : ∀ w : Fin N.size, Inv N e0 R0 C0 w.val (Y w)) {p : BgpProcess} {cands : Array Route}
    (hp : N.routers[v].bgp = some p)
    (hcands : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands)
    {c : Route} (hc : c ∈ cands) (hcn : c.network = dst) :
    (v.val = e0 ∧ c = R0) ∨
    ∃ l ∈ N.routers[v].bgpLinks, ∃ hu : l.sender < N.size,
      ∃ r' ∈ (Y ⟨l.sender, hu⟩).bgpBest, r'.network = dst ∧ ∃ a, r'.bgp = some a ∧
        a.communities = {} ∧ RouteOk N e0 R0 l.sender r' ∧
        c.protocol = .bgp ∧ c.generated = r'.generated ∧ c.nextHop = .ip l.session.remoteIp ∧
        ∃ b, c.bgp = some b ∧ b.asPath = #[AsSet.single l.session.remoteAs] ++ a.asPath ∧
          b.communities = {} ∧ b.weight = 0 ∧ b.localPreference = 100 ∧
          b.originMechanism = .learned ∧ b.receivedFrom = .ip l.session.remoteIp ∧
          b.pathId = none := by
  have F := G.routers v
  obtain ⟨p', hp', _, _, hagg, hind, hred⟩ := F.proc
  rw [hp] at hp'; cases hp'
  rcases cands_from hcands F.rib hind hc with
    ⟨pol, hpol, x, hx, hy⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, hy⟩ |
    ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · left
    have hxn : x.network = dst := by rw [← redistribute_network hy]; exact hcn
    rcases (hY v).2 x hx hxn with hb | ⟨hv, rfl⟩
    · rw [redistribute_bgpRoute hb] at hy; cases hy
    · refine ⟨hv, ?_⟩
      obtain ⟨pol0, hpol0, hr0⟩ := hred hv
      rw [hpol] at hpol0; cases hpol0
      rw [hr0] at hy; cases hy; rfl
  · rw [F.ann] at ha; simp at ha
  · right
    have L := linkFacts_of (F.links l hl)
    have hk' : k = N.routers[l.sender]'L.lt := by
      rw [Array.getElem?_eq_getElem L.lt] at hk; cases hk; rfl
    have FU := G.routers ⟨l.sender, L.lt⟩
    have hst : N.states Y l.sender = Y ⟨l.sender, L.lt⟩ := states_eq Y ⟨l.sender, L.lt⟩
    rw [hst] at hxs
    subst hk'
    obtain ⟨r', hr', hex⟩ := exports_best hxs FU.rib L.noadd L.gen hx
    have hnet : c.network = r'.network := by
      rw [(importRoute_network hy).1, (exportRoute_network hex).1]
    have hr'n : r'.network = dst := hnet ▸ hcn
    have hok := (hY ⟨l.sender, L.lt⟩).1 r' hr'
    obtain ⟨a, ha, _, hcom, _⟩ := hok hr'n
    have hs := L.sess _ (Array.getElem?_eq_getElem L.lt)
    obtain ⟨_, hpr, hgen, hnh, b, hb⟩ := transfer hs ha hcom hex hy
    exact ⟨l, hl, L.lt, r', hr', hr'n, a, ha, hcom, hok, hpr, hgen, hnh, b, hb⟩
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys _ hy
    rw [hagg] at ha; simp at ha


theorem pathOk_nil (N : Network) : PathOk N 0 true 0 #[] := by
  refine ⟨by simp [AsPath.length], fun _ => ⟨⟨[], by simp [tiersOf], ⟨[0], [], by simp, by simp,
    by simp⟩, fun _ => by simp⟩, by simp⟩⟩

theorem routeOk_R0 (G : GlobalFacts N e0 R0 C0) : RouteOk N e0 R0 e0 R0 := by
  intro _
  obtain ⟨a, ha, hc, hrf, _⟩ := G.r0bgp
  have hpath : a.asPath = #[] := by
    have := G.r0path; simp [Route.asPath, ha] at this; exact this
  refine ⟨a, ha, G.r0proto, hc, G.r0gen, ?_, fun _ => ⟨rfl, rfl⟩, fun h => absurd hrf h⟩
  rw [hpath, G.d0, G.up0, G.t0]
  exact pathOk_nil N

/-- Every candidate for the destination satisfies the invariant. -/
theorem routeOk_cand (G : GlobalFacts N e0 R0 C0) (v : Fin N.size) (Y : N.system.States)
    (hY : ∀ w : Fin N.size, Inv N e0 R0 C0 w.val (Y w)) {p : BgpProcess} {cands : Array Route}
    (hp : N.routers[v].bgp = some p)
    (hcands : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands)
    {c : Route} (hc : c ∈ cands) : RouteOk N e0 R0 v c := by
  intro hcn
  rcases cand_cases G v Y hY hp hcands hc hcn with ⟨hv, rfl⟩ | ⟨l, hl, hu, r', hr', hr'n, a, ha,
      hcom, hok, hpr, hgen, hnh, b, hb, hpath, hbc, hbw, hblp, hbm, hbrf, _⟩
  · rw [hv]; exact routeOk_R0 G hcn
  · obtain ⟨a', ha', _, _, hg', hpo, _, _⟩ := hok hr'n
    rw [ha] at ha'; cases ha'
    have L := linkFacts_of ((G.routers v).links l hl)
    refine ⟨b, hb, hpr, hbc, hgen.trans hg', ?_, (fun h => by rw [hbrf] at h; cases h),
      fun _ => ⟨hbw, hblp, hbm⟩⟩
    rw [hpath]
    exact pathOk_prepend N hpo L.dle L.step


/-- **Updates keep the invariant.** -/
theorem inv_update (G : GlobalFacts N e0 R0 C0) (v : Fin N.size) (Y : N.system.States)
    (hY : ∀ w : Fin N.size, Inv N e0 R0 C0 w.val (Y w)) :
    Inv N e0 R0 C0 v (N.system.update v Y #[]) := by
  obtain ⟨p, cands, hp, hcands, hbest, hmain⟩ := update_shape G v Y
  have hb : ∀ r ∈ (N.system.update v Y #[]).bgpBest, RouteOk N e0 R0 v r := by
    intro r hr
    rw [hbest] at hr
    exact routeOk_cand G v Y hY hp hcands (mem_selectBgp (Or.inr hr))
  refine ⟨hb, fun r hr hrn => ?_⟩
  rw [hmain] at hr
  rcases Array.mem_append.mp (mem_mainRib hr) with h | h
  · exact Or.inr ((G.routers v).base r h hrn)
  · obtain ⟨a, ha, _, _, hg, _⟩ := hb r (Array.mem_filter.mp h).1 hrn
    left
    simp [Route.isBgpRoute, ha, hg]

/-- **Every update resolves the next hops of all sessions.** -/
theorem conn_update (G : GlobalFacts N e0 R0 C0) (v : Fin N.size) (Y : N.system.States) :
    Q N e0 C0 v .conn (N.system.update v Y #[]) := by
  obtain ⟨p, cands, hp, hcands, hbest, hmain⟩ := update_shape G v Y
  have F := G.routers v
  refine ⟨fun l hl => ?_, fun hv => ?_⟩
  · have hl' : l ∈ N.routers[v].bgpLinks := by
      simpa [Array.getElem?_eq_getElem v.isLt] using hl
    have L := linkFacts_of (F.links l hl')
    have hcov := L.covers
    unfold coversB at hcov
    rw [Array.any_eq_true] at hcov
    obtain ⟨i, hi, hC⟩ := hcov
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC
    obtain ⟨⟨⟨⟨hnr, hnf⟩, hadm⟩, hmet⟩, hnet⟩ := hC
    rw [hmain]
    exact resolvable_mainRib (mem_mainRib_zero (Array.mem_append_left _ (Array.getElem_mem hi))
      hnr hadm hmet) hnf _ hnet
  · rw [hmain]
    subst hv
    exact mem_mainRib_zero (Array.mem_append_left _ (G.c0base v.isLt)) G.c0nr G.c0adm G.c0met


theorem prefCmp_shorter {c s : Route} {bc bs : BgpAttrs} (hc : c.bgp = some bc)
    (hs : s.bgp = some bs) (hpc : c.protocol = .bgp) (hps : s.protocol = .bgp)
    (hw : bc.weight = 0) (hw' : bs.weight = 0) (hl : bc.localPreference = 100)
    (hl' : bs.localPreference = 100) (hlt : bs.asPath.length < bc.asPath.length) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  have h1 : ¬ bc.asPath.length < bs.asPath.length := by omega
  simp [Bgp.prefCmp, hc, hs, hpc, hps, hw, hw', hl, hl', Bgp.cmpHigher, Bgp.cmpLower,
    Bgp.aggregatePreference, hlt, h1]

theorem prefCmp_weight {c s : Route} {bc bs : BgpAttrs} (hc : c.bgp = some bc)
    (hs : s.bgp = some bs) (hw : bc.weight = 0) (hw' : bs.weight = 32768) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  simp [Bgp.prefCmp, hc, hs, hw, hw', Bgp.cmpHigher]

theorem sourceKey_rf {x y : Route} (h : sourceKey x = sourceKey y) :
    x.network = y.network ∧ x.bgp.map (·.receivedFrom) = y.bgp.map (·.receivedFrom) := by
  simp only [sourceKey, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1⟩

theorem asPath_of {c : Route} {b : BgpAttrs} (h : c.bgp = some b) : c.asPath = b.asPath := by
  simp [Route.asPath, h]

/-- **The CB-root**: `edge0_0`, whose main RIB has its server subnet, selects its own route. -/
theorem root_update (G : GlobalFacts N e0 R0 C0) (v : Fin N.size) (hv : v.val = e0)
    (Y : N.system.States) (hY : ∀ w : Fin N.size, Inv N e0 R0 C0 w.val (Y w))
    (hown : Q N e0 C0 v .conn (Y v)) :
    Q N e0 C0 v .best (N.system.update v Y #[]) := by
  obtain ⟨p, cands, hp, hcands, hbest, hmain⟩ := update_shape G v Y
  have F := G.routers v
  obtain ⟨p', hp', _, _, _, hind, hred⟩ := F.proc
  rw [hp] at hp'; cases hp'
  obtain ⟨pol, hpol, hR0⟩ := hred hv
  have hC0 : C0 ∈ (Y v).main := hown.2 hv
  obtain ⟨z, hzn, ⟨x', hx', hz⟩, y', hy', hk⟩ :=
    cands_of_redistributed hcands F.rib hind hpol hC0 hR0
  have hzR : z = R0 := by
    have hx'n : x'.network = dst := by rw [← redistribute_network hz, hzn, G.r0net]
    rcases (hY v).2 x' hx' hx'n with hb | ⟨_, rfl⟩
    · rw [redistribute_bgpRoute hb] at hz; cases hz
    · rw [hR0] at hz; cases hz; rfl
  rw [hzR] at hk
  obtain ⟨a0, ha0, _, hrf0, hw0, _, _, htl0⟩ := G.r0bgp
  have hR0c : R0 ∈ cands := by
    obtain ⟨hyn, hyrf⟩ := sourceKey_rf hk
    rcases cand_cases G v Y hY hp hcands hy' (hyn.trans G.r0net) with ⟨_, rfl⟩ | ⟨l, _, _, _, _, _,
        _, _, _, _, _, _, _, b, hb, _, _, _, _, _, hbrf, _⟩
    · exact hy'
    · rw [hb, ha0] at hyrf
      simp [hbrf, hrf0] at hyrf
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (p := dst) (S := (· = R0)) ⟨R0, hR0c, G.r0net, rfl⟩ (by
      intro c hc hcn hcS s hs _ hsS igp arr
      rw [hsS]
      rcases cand_cases G v Y hY hp hcands hc hcn with ⟨_, rfl⟩ | ⟨l, _, _, _, _, _,
        _, _, _, _, _, _, _, b, hb, _, _, hbw, _, hbm, _, _⟩
      · exact absurd rfl hcS
      · have hpc := prefCmp_weight hb ha0 hbw hw0
        have hloc : ¬ ((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
            (c.bgp.getD {}).originMechanism != (R0.bgp.getD {}).originMechanism &&
            (c.bgp.getD {}).isTrackableLocal && (R0.bgp.getD {}).isTrackableLocal) = true := by
          simp [hb, hbm, BgpAttrs.isTrackableLocal]
        have hloc' : ¬ ((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
            (R0.bgp.getD {}).originMechanism != (c.bgp.getD {}).originMechanism &&
            (R0.bgp.getD {}).isTrackableLocal && (c.bgp.getD {}).isTrackableLocal) = true := by
          simp [hb, hbm, BgpAttrs.isTrackableLocal]
        rw [Bgp.comparePreference_eq_prefCmp _ _ _ _ _ hloc (by omega),
          Bgp.comparePreference_eq_prefCmp _ _ _ _ _ hloc' (by omega)]
        exact hpc)
  refine ⟨?_, fun r hr hrn => ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hR0c
    exact ⟨b, by rw [hbest]; exact hb, by rw [hbn, G.r0net]⟩
  · rw [hbest] at hr
    rw [hdom r hr hrn, G.r0path, hv, G.d0]
    rfl


/-- **A CB-edge**: over a link from a router one hop closer to `edge0_0`, once the neighbor
selects only shortest routes, so does the router. -/
theorem edge_update (G : GlobalFacts N e0 R0 C0) (v : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hu : l.sender < N.size)
    (hd : dist N v = dist N l.sender + 1)
    (Y : N.system.States) (hY : ∀ w : Fin N.size, Inv N e0 R0 C0 w.val (Y w))
    (hown : Q N e0 C0 v .conn (Y v)) (hsrc : Q N e0 C0 l.sender .best (Y ⟨l.sender, hu⟩)) :
    Q N e0 C0 v .best (N.system.update v Y #[]) := by
  obtain ⟨p, cands, hp, hcands, hbest, hmain⟩ := update_shape G v Y
  have F := G.routers v
  have L := linkFacts_of (F.links l hl)
  have FU := G.routers ⟨l.sender, hu⟩
  obtain ⟨⟨r', ⟨hr', hr'n⟩⟩, hlen⟩ := hsrc
  obtain ⟨a, ha, _, hcom, _, hpo, _, _⟩ := (hY ⟨l.sender, hu⟩).1 r' hr' hr'n
  have hr'len : a.asPath.length = dist N l.sender := by
    rw [← asPath_of ha]; exact hlen r' hr' hr'n
  have hpv := pathOk_prepend N hpo L.dle L.step (a := l.session.remoteAs) (uv := up N v)
    (tv := tierN N v)
  have hall := (hpv.2 (by rw [length_prepend, hr'len, hd])).2
  have hno := not_contains N hall ⟨_, L.asv, Nat.le_refl _⟩
  have hs := L.sess _ (Array.getElem?_eq_getElem hu)
  obtain ⟨x, hex, y, himp⟩ := transfer_ex hs ha hcom hno
  obtain ⟨pu, hpu, _⟩ := FU.proc
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hu
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hst : N.states Y l.sender = Y ⟨l.sender, hu⟩ := states_eq Y ⟨l.sender, hu⟩
  rw [hst] at hxs
  have hxmem : x ∈ xs := exports_mem' hxs hpu L.noadd L.adv hr' hex
  obtain ⟨hyn, hyp, _, hynh, b, hb, hbpath, _, _, _, _, hbrf, _⟩ := transfer hs ha hcom hex himp
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) y = true := by
    have := hown.1 l (by simpa [Array.getElem?_eq_getElem v.isLt] using hl)
    simp [resolvedIn, hynh, hyp, this]
  rw [← hst] at hxs
  obtain ⟨y', hy', hk'⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs x hxmem y himp hres
  obtain ⟨hy'n, hy'rf⟩ := sourceKey_rf hk'
  have hy'dst : y'.network = dst := by rw [hy'n, hyn, hr'n]
  have hne : v.val ≠ e0 := by
    intro h; have := G.d0; rw [← h] at this; omega
  -- the candidate from the same source is one hop longer than a shortest route of the neighbor
  have hy'S : y'.asPath.length ≤ dist N v := by
    rcases cand_cases G v Y hY hp hcands hy' hy'dst with ⟨h, _⟩ | ⟨l', hl', hu', r'', hr'', hr''n,
        a'', ha'', _, _, _, _, _, b', hb', hb'path, _, _, _, _, hb'rf, _⟩
    · exact absurd h hne
    · rw [hb', hb] at hy'rf
      simp only [Option.map_some, Option.some.injEq, hb'rf, hbrf, ReceivedFrom.ip.injEq] at hy'rf
      have hsame := L.uniq l' hl' hy'rf
      have hfin : (⟨l'.sender, hu'⟩ : Fin N.size) = ⟨l.sender, hu⟩ := Fin.ext hsame
      rw [hfin] at hr''
      have := hlen r'' hr'' hr''n
      rw [asPath_of hb', hb'path, length_prepend, ← asPath_of ha'', this, hd]
      exact Nat.le_refl _
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (p := dst) (S := fun c => c.asPath.length ≤ dist N v)
    ⟨y', hy', hy'dst, hy'S⟩ (by
      intro c hc hcn hcS s hs hsn hsS igp arr
      rcases cand_cases G v Y hY hp hcands hc hcn with ⟨h, _⟩ | ⟨_, _, _, _, _, _,
        _, _, _, _, hcp, _, _, bc, hbc, _, _, hbcw, hbclp, hbcm, _, _⟩
      · exact absurd h hne
      rcases cand_cases G v Y hY hp hcands hs hsn with ⟨h, _⟩ | ⟨_, _, _, _, _, _,
        _, _, _, _, hsp, _, _, bs, hbs, _, _, hbsw, hbslp, hbsm, _, _⟩
      · exact absurd h hne
      apply Bgp.beats_of_prefCmp
      · simp [hbs, hbsm, BgpAttrs.isTrackableLocal]
      · simp [hbc, hbcm, BgpAttrs.isTrackableLocal]
      · exact (prefCmp_shorter hbc hbs hcp hsp hbcw hbsw hbclp hbslp (by
          rw [← asPath_of hbc, ← asPath_of hbs]; omega)).1
      · exact (prefCmp_shorter hbc hbs hcp hsp hbcw hbsw hbclp hbslp (by
          rw [← asPath_of hbc, ← asPath_of hbs]; omega)).2)
  refine ⟨?_, fun r hr hrn => ?_⟩
  · obtain ⟨c, hc, hcn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy'
    exact ⟨c, by rw [hbest]; exact hc, by rw [hcn, hy'dst]⟩
  · rw [hbest] at hr
    have h1 := hdom r hr hrn
    obtain ⟨ar, har, _, _, _, hpr, _, _⟩ := routeOk_cand G v Y hY hp hcands (mem_selectBgp (Or.inr hr)) hrn
    have h2 := hpr.1
    rw [asPath_of har] at h1 ⊢
    omega

end

end FatTreeVF
