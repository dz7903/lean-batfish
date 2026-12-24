import experiments.fattree.runs.trial.Lemmas

/-!
# The invariant on the routes for one prefix

For a network `N` and a prefix `P` originated by router `e0` only (its connected route `C0`,
redistributed as `R0`), and distances `D` with `dA` the distance of the router of an AS.
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- What the proof needs of the network, checked by computation on the concrete one. -/
structure Hyp (N : Network) (P : Prefix) (e0 : Nat) (C0 R0 : Route) (D dA : Nat → Nat) : Prop where
  step : N.stepCheck = true
  fwd : ∀ i : Fin N.size, fwdRouterB N.routers[i] = true
  index : ∀ i : Fin N.size, N.routers[i].index = i.val
  ospf : ∀ i : Fin N.size, N.routers[i].ospf = none
  isis : ∀ i : Fin N.size, N.routers[i].isis = none
  stat : ∀ i : Fin N.size, N.routers[i].conditionalStatics = #[]
  gen : ∀ i : Fin N.size, N.routers[i].vrf.generatedRoutes = #[]
  base : ∀ i : Fin N.size, ∀ b ∈ N.routers[i].base, b.network = P → i.val = e0 ∧ b = C0
  bgp : ∀ i : Fin N.size, ∃ p, N.routers[i].bgp = some p ∧ p.aggregates = #[] ∧
    p.multipathEbgp = false ∧ p.multipathIbgp = false ∧
    p.localOriginationTypeTieBreaker = .noPreference
  ann : ∀ i : Fin N.size, N.routers[i].announcements = #[]
  exp : ∀ i : Fin N.size, N.routers[i].config.exportBgpFromBgpRib = true
  redist : ∀ i : Fin N.size, i.val = e0 → ∀ p, N.routers[i].bgp = some p →
    ∀ nm ∈ origination N.routers[i].config p, ∀ pol,
    nm.1.bind N.routers[i].config.routingPolicies.find? = some pol →
    ∀ y, Bgp.redistribute N.routers[i].config p pol nm.2 C0 = .ok (some y) → y = R0
  C0net : C0.network = P
  C0bgp : C0.bgp = none
  R0gen : R0.generated = false
  R0nr : R0.nonRouting = true
  R0bgp : ∃ a, R0.bgp = some a ∧ a.communities = {} ∧ a.asPath = #[]
  D0 : D e0 = 0
  link : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, ∃ hk : l.sender < N.size,
    PlainSession N.routers[l.sender].config l.session.reverse ∧
    l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    l.session.localEnd.af.importPolicy = none ∧
    dA l.session.reverse.localAs = D l.sender ∧ D i ≤ D l.sender + 1 ∧
    Bgp.adminCost l.session.localEnd.process .bgp ≠ 0

/-- A route for the prefix, selected at a router at distance `d`. -/
def Good (dA : Nat → Nat) (d : Nat) (y : Route) : Prop :=
  y.generated = false ∧ (y.nonRouting = false → y.admin ≠ 0) ∧
  ∃ a, y.bgp = some a ∧ a.communities = {} ∧ d ≤ a.asPath.length ∧
    ∀ z, Bgp.AsPath.containsAs a.asPath z = true → dA z + 1 ≤ a.asPath.length

/-- The invariant of router `i` in state `x`. -/
def Inv (P : Prefix) (e0 : Nat) (C0 : Route) (D dA : Nat → Nat) (i : Nat) (x : RouterState) : Prop :=
  (∀ y ∈ x.bgpBest, y.network = P → Good dA (D i) y) ∧
  (∀ y ∈ x.main, y.network = P → y ∈ x.bgpBest ∨ (i = e0 ∧ y = C0))

section
variable {N : Network} {P : Prefix} {e0 : Nat} {C0 R0 : Route} {D dA : Nat → Nat}

theorem inv_empty (i : Nat) : Inv P e0 C0 D dA i {} := by
  constructor <;> simp

theorem good_bgp {d : Nat} {y : Route} (h : Good dA d y) : y.isBgpRoute = true := by
  obtain ⟨hg, _, a, ha, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem activeStatics_empty {r : Router} (h : r.conditionalStatics = #[]) {main : Rib}
    {ys : Array Route} (hs : r.activeStatics main = .ok ys) : ys = #[] := by
  unfold Router.activeStatics at hs
  rw [h] at hs
  simp [Router.collect, pure, Except.pure] at hs
  exact hs

theorem generated_empty {r : Router} (h : r.vrf.generatedRoutes = #[]) {main ys : Array Route}
    (hs : r.generated main = .ok ys) : ys = #[] := by
  unfold Router.generated at hs
  simp [h, pure, Except.pure] at hs
  exact hs

theorem ospfStep_empty {r : Router} (h : r.ospf = none) {X : Nat → RouterState} {old : RouterState}
    {res : Array Route × Array Route × Array Route × Array Route × Array Route}
    (hs : r.ospfStep X old = .ok res) : res.2.2.2.2 = #[] := by
  unfold Router.ospfStep at hs
  simp [h, pure, Except.pure] at hs
  rw [← hs]

theorem isisStep_empty {net : Array Router} {r : Router} (h : r.isis = none) {X : Nat → RouterState}
    {old : RouterState} {res : Array Route × Array Route × Array Route}
    (hs : r.isisStep net X old = .ok res) : res.2.2 = #[] := by
  unfold Router.isisStep at hs
  simp [h, pure, Except.pure] at hs
  rw [← hs]

theorem exposed_nomp {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  simp [exposed, h]

/-- The main RIB after an update: its routes for `P` are in the BGP RIB's best paths, or the
connected route of `e0`. -/
theorem step_main (H : Hyp N P e0 C0 R0 D dA) (i : Fin N.size) {X : Nat → RouterState}
    {st : RouterState} (h : N.routers[i].step N.routers X #[] = .ok st) :
    ∀ y ∈ st.main, y.network = P → y ∈ st.bgpBest ∨ (i.val = e0 ∧ y = C0) := by
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, _, hstat, hgens, _, _, hmain⟩ :=
    step_parts h
  obtain ⟨p, hp, _, hm1, hm2, _⟩ := H.bgp i
  rw [ospfStep_empty (H.ospf i) hospf, isisStep_empty (H.isis i) hisis,
    activeStatics_empty (H.stat i) hstat, generated_empty (H.gen i) hgens, hp] at hmain
  simp only [] at hmain
  rw [exposed_nomp (by simp [Bgp.ribSettings, hm1, hm2])] at hmain
  intro y hy hyP
  rw [hmain] at hy
  have hy := mem_mainRib hy
  simp only [Array.append_empty, Array.mem_append] at hy
  rcases hy with hy | hy
  · exact Or.inr (H.base i y hy hyP)
  · exact Or.inl (Array.mem_filter.mp hy).1

/-- The candidates of the BGP RIB for `P`. -/
theorem cand_good (H : Hyp N P e0 C0 R0 D dA) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv P e0 C0 D dA k (Y k)) {p : BgpProcess}
    (hp : N.routers[i].bgp = some p) {cands : Array Route}
    (h : N.routers[i].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[i].index)
      (Rib.ofRoutes (N.states Y N.routers[i].index).main) #[] = .ok cands)
    {y : Route} (hy : y ∈ cands) (hyP : y.network = P) : Good dA (D i) y := by
  obtain ⟨p', hp', hagg, _⟩ := H.bgp i
  rw [hp] at hp'; cases hp'
  rcases cands_from h (H.ann i) hagg hy with
    ⟨nm, hnm, pol, hpol, x, hx, hred⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩
  · have hxP : x.network = P := by rw [← redistribute_network hred]; exact hyP
    have hidx : N.states Y N.routers[i].index = Y i := by
      rw [H.index i]; simp [Network.states, i.isLt]
    rw [hidx] at hx
    rcases (hY i).2 x hx hxP with hxb | ⟨he, rfl⟩
    · have := redistribute_bgpRoute (c := N.routers[i].config) (p := p) (pol := pol)
        (mech := nm.2) (good_bgp ((hY i).1 x hxb hxP))
      rw [this] at hred; cases hred
    · have := H.redist i he p hp nm hnm pol hpol y hred
      subst this
      obtain ⟨a, ha, hc, hpath⟩ := H.R0bgp
      refine ⟨H.R0gen, by simp [H.R0nr], a, ha, hc, ?_, ?_⟩
      · rw [show i.val = e0 from he, H.D0]; exact Nat.zero_le _
      · intro z hz; rw [hpath] at hz; simp [Bgp.AsPath.containsAs] at hz
  · obtain ⟨hk', hs, hadd, hgen, hip, hdA, hD, hadm⟩ := H.link i l hl
    have hkk : k = N.routers[l.sender] := by
      rw [Array.getElem?_eq_getElem hk'] at hk; exact (Option.some.inj hk).symm
    subst hkk
    have hst : N.states Y l.sender = Y ⟨l.sender, hk'⟩ := by simp [Network.states, hk']
    rw [hst] at hxs
    obtain ⟨x', hx', hexp⟩ := exports_from hxs (H.exp ⟨l.sender, hk'⟩) hadd hgen hx
    have hsent := export_spec hs hexp
    obtain ⟨b, nh, hb, hloop, hnh, rfl⟩ := import_spec hip himp
    obtain ⟨a, b', ha, hb', hpath, hcomm, _, _⟩ := hsent.attrs
    rw [hb] at hb'; cases hb'
    have hx'P : x'.network = P := by
      rw [← hsent.network]; simpa [imported] using hyP
    obtain ⟨hg, _, a', ha', hc', hlen, hocc⟩ := (hY ⟨l.sender, hk'⟩).1 x' hx' hx'P
    rw [ha] at ha'; cases ha'
    have hlen : D l.sender ≤ a.asPath.length := hlen
    refine ⟨?_, ?_, _, rfl, ?_, ?_, ?_⟩
    · simp [imported, hsent.generated, hg]
    · intro _
      have he : l.session.isEbgp = true := hs.ebgp
      simpa [imported, he] using hadm
    · exact hcomm
    · show D i ≤ b.asPath.length
      rw [hpath, len_cons]; omega
    · intro z hz
      change Bgp.AsPath.containsAs b.asPath z = true at hz
      show _ ≤ b.asPath.length
      rw [hpath, contains_cons] at hz
      rw [hpath, len_cons]
      rcases Bool.or_eq_true_iff.mp hz with hz | hz
      · have := of_decide_eq_true hz; subst this; rw [hdA]; omega
      · have := hocc z hz; omega

/-- **The invariant holds after an update.** -/
theorem inv_update (H : Hyp N P e0 C0 R0 D dA) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv P e0 C0 D dA k (Y k)) :
    Inv P e0 C0 D dA i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N H.step i Y #[] (by simp)
  rw [hupd]
  refine ⟨?_, step_main H i hst⟩
  intro y hy hyP
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _⟩ := H.bgp i
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hy' : y ∈ cands := by
    apply mem_selectBgp (st := Bgp.ribSettings p) (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (old := (N.states Y N.routers[i].index).bgp)
    right; rw [← hres]; exact hy
  exact cand_good H i Y hY hp hc hy' hyP

/-- **The invariant holds at all times.** -/
theorem inv_run (H : Hyp N P e0 C0 R0 D dA) (ψ : Theory.Schedule N.size) (env : N.system.Env)
    (henv : ∀ t i, env t i = #[]) (t : Nat) (i : Fin N.size) :
    Inv P e0 C0 D dA i (N.system.run ψ env N.init t i) := by
  refine Theory.System.run_invariant_adm N.system (fun i x => x = #[])
    (fun i x => Inv P e0 C0 D dA i x) N.init (fun i => inv_empty i) ?_ ψ env henv t i
  intro i Y x hx hY
  subst hx
  exact inv_update H i Y hY

end

end FatTreeTrial
