import experiments.fattree.runs.trial.Instance

/-!
# The safety invariant from single-route facts

`inv_step`: an update keeps `InvOf p Good` (usable routes, and every route for `p` in the main
RIB and BGP RIB good at the router) when the network passes simple computed checks
(`SafeChecks`: nothing originates `p` besides BGP) and two facts about single routes hold:
a good route for `p` that crosses a link, exported and imported, is good at the receiver
(`link_safe`), and an announcement of `p` in order that a gateway imports is good there
(`wan_safe`).
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company

/-- Computed facts: the only routes of a router are its base routes and BGP routes, its base
routes are for its own blocks, and it originates no BGP route except by redistribution. -/
structure SafeChecks (N : Network) : Prop where
  noAnn : ∀ i : Fin N.size, N.routers[i].announcements = #[]
  noAgg : ∀ i : Fin N.size, ∀ bp, N.routers[i].bgp = some bp → bp.aggregates = #[]
  noStatic : ∀ i : Fin N.size, N.routers[i].conditionalStatics = #[]
  noGen : ∀ i : Fin N.size, N.routers[i].vrf.generatedRoutes = #[]
  noOspf : ∀ i : Fin N.size, N.routers[i].ospf = none
  noIsis : ∀ i : Fin N.size, N.routers[i].isis = none
  noPeerGen : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks,
    l.session.reverse.localEnd.peer.generatedRoutes = #[]
  baseOwn : ∀ i : Fin N.size, ∀ b ∈ N.routers[i].base, ∃ q ∈ ownBlocks,
    q.containsPrefix b.network = true

theorem activeStatics_empty {r : Router} (h : r.conditionalStatics = #[]) {main : Rib}
    {stat : Array Route} (hs : r.activeStatics main = .ok stat) : stat = #[] := by
  unfold Router.activeStatics at hs
  rw [h] at hs
  simp [Router.collect, pure, Except.pure] at hs
  exact hs

theorem generated_empty {r : Router} (h : r.vrf.generatedRoutes = #[]) {main : Array Route}
    {gens : Array Route} (hs : r.generated main = .ok gens) : gens = #[] := by
  unfold Router.generated at hs
  rw [h] at hs
  simp [pure, Except.pure] at hs
  exact hs

theorem ospfStep_empty {r : Router} (h : r.ospf = none) {X : Nat → RouterState} {old : RouterState}
    {res : Array Route × Array Route × Array Route × Array Route × Array Route}
    (hs : r.ospfStep X old = .ok res) : res.2.2.2.2 = #[] := by
  unfold Router.ospfStep at hs
  rw [h] at hs
  simp [pure, Except.pure] at hs
  rw [← hs]

theorem isisStep_empty {net : Array Router} {r : Router} (h : r.isis = none)
    {X : Nat → RouterState} {old : RouterState} {res : Array Route × Array Route × Array Route}
    (hs : r.isisStep net X old = .ok res) : res.2.2 = #[] := by
  unfold Router.isisStep at hs
  rw [h] at hs
  simp [pure, Except.pure] at hs
  rw [← hs]

/-- A route the router sends is the export of one of its best paths or main-RIB routes. -/
theorem exports_source {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hadd : s.additionalPaths = false)
    (hgen : s.localEnd.peer.generatedRoutes = #[]) {y : Route} (hy : y ∈ ys) :
    ∃ x ∈ ks.bgpBest ++ ks.main, x.network = y.network ∧
      (Bgp.exportRoute k.config s x = .ok (some y) ∨ x.isBgpRoute = false) := by
  have := exports_inBlock (block := fun q => q == y.network) (U := ks.bgpBest ++ ks.main) h
    (fun x hx _ => Array.mem_append_left _ hx) (fun x hx _ => Array.mem_append_right _ hx) hadd
    (by intro g hg; rw [hgen] at hg; simp at hg) hy (by simp [InBlock])
  obtain ⟨x, hx, hxin, hx'⟩ := this
  refine ⟨x, hx, by simpa [InBlock] using hxin, ?_⟩
  rcases hx' with hx' | ⟨hb, _⟩
  · exact Or.inl hx'
  · exact Or.inr hb

theorem not_own {p : Prefix} (hp : External p) {b : Route}
    (hb : ∃ q ∈ ownBlocks, q.containsPrefix b.network = true) : b.network ≠ p := by
  intro he
  obtain ⟨q, hq, hc⟩ := hb
  rw [he, hp q hq] at hc
  cases hc

/-- **The safety step.** -/
theorem inv_step {N : Network} (C : NetChecks N) (S : SafeChecks N) {p : Prefix} (hp : External p)
    {t : Nat} (Good : Fin N.size → Route → Prop)
    (good_bgp : ∀ i r, Good i r → r.isBgpRoute = true)
    (link_safe : ∀ (i : Fin N.size), ∀ l ∈ N.routers[i].bgpLinks, ∀ hk : l.sender < N.size,
      ∀ x e z : Route, x.network = p → Good ⟨l.sender, hk⟩ x →
      Bgp.exportRoute N.routers[l.sender].config l.session.reverse x = .ok (some e) →
      Bgp.importRoute N.routers[i].config l.session e = .ok (some z) → Good i z)
    (wan_safe : ∀ (i : Fin N.size), ∀ e ∈ N.routers[i].externalPeers, ∀ y z : Route,
      y.network = p → InOrder t y →
      (∃ asPath communities med origin, y = announcement e.1 p asPath communities med origin) →
      Bgp.importRoute N.routers[i].config e.2 y = .ok (some z) → Good i z)
    (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Announced N p t i x)
    (hI : ∀ k, InvOf p Good k (Y k)) : InvOf p Good i (N.system.update i Y x) := by
  have hin := announced_input hx
  obtain ⟨st, hst, heq⟩ := update_ok N C.step i Y x fun a ha => (hin a ha).1
  rw [heq]
  have hr : N.routers[i] ∈ N.routers := Array.getElem_mem _
  have hfwd : AllFwd st := step_fwd hst (Array.all_eq_true'.mp C.fwd _ hr)
    (allFwd_states fun k => (hI k).1) fun a ha => (hin a ha).2
  refine ⟨hfwd, ?_⟩
  obtain ⟨bp, hbp⟩ := Option.isSome_iff_exists.mp (C.bgp i)
  have hold : N.states Y N.routers[i].index = Y i := by
    rw [C.index i]; exact states_lt Y i.isLt
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
  -- Every candidate for `p` is good.
  have hcand : ∀ y ∈ cands, y.network = p → Good i y := by
    intro y hy hyp
    rcases bgpCandidates_from hc hy with
      ⟨pol, mech, x, hx, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ |
      ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hy'⟩
    · rw [hold] at hx
      have hxp : x.network = p := by rw [← Reasoning.redistribute_network hred]; exact hyp
      have hgx := (hI i).2 x (by simp [hx]) hxp
      rw [redistribute_bgpRoute (good_bgp i x hgx)] at hred
      cases hred
    · rw [S.noAnn i] at ha; simp at ha
    · have hk' : l.sender < N.size := by
        rcases h : N.routers[l.sender]? with _ | k'
        · rw [h] at hk; cases hk
        · exact (Array.getElem?_eq_some_iff.mp h).1
      have hkeq : k = N.routers[l.sender] := by
        rw [Array.getElem?_eq_getElem hk'] at hk
        exact (Option.some.inj hk).symm
      subst hkeq
      rw [states_lt Y hk'] at hxs
      obtain ⟨s, hs, hsn, hs'⟩ := exports_source hxs (C.sessions i l hl).1 (S.noPeerGen i l hl) hx
      have hxp : x.network = p := by rw [← (Reasoning.importRoute_network himp).1]; exact hyp
      have hsp : s.network = p := by rw [hsn]; exact hxp
      have hgs := (hI ⟨l.sender, hk'⟩).2 s (by simp only [Array.mem_append] at hs ⊢; rcases hs with h | h <;> simp [h]) hsp
      rcases hs' with hs' | hs'
      · exact link_safe i l hl hk' s x y hsp hgs hs' himp
      · rw [good_bgp _ s hgs] at hs'; cases hs'
    · have he' : e ∈ N.routers[i].externalPeers := Array.mem_of_find?_eq_some he
      have hea : e.1 = a.1 := by simpa using Array.find?_some he
      have hap : a.2.network = p := by rw [← (Reasoning.importRoute_network himp).1]; exact hyp
      obtain ⟨network, asPath, communities, med, origin, hann⟩ := hx.1 a ha
      refine wan_safe i e he' a.2 y hap (hx.2.1 a ha hap) ⟨asPath, communities, med, origin, ?_⟩ himp
      rw [hann, hea]
      have : network = p := by rw [← hap, hann]; rfl
      rw [this]
    · obtain ⟨g, hg, _⟩ := Reasoning.aggregateRoutes_network hys y hy'
      rw [S.noAgg i bp hbp] at hg; simp at hg
  have hsel1 : ∀ y ∈ st.bgp, y ∈ cands := by
    intro y hy
    apply mem_selectBgp (st := Bgp.ribSettings bp) (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (old := (N.states Y N.routers[i].index).bgp)
    left; rw [← hsel]; exact hy
  have hsel2 : ∀ y ∈ st.bgpBest, y ∈ cands := by
    intro y hy
    apply mem_selectBgp (st := Bgp.ribSettings bp) (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (old := (N.states Y N.routers[i].index).bgp)
    right; rw [← hsel]; exact hy
  intro y hy hyp
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · rw [hmain] at hy
    have hy := mem_mainRib hy
    rw [activeStatics_empty (S.noStatic i) hstat, generated_empty (S.noGen i) hgens,
      ospfStep_empty (S.noOspf i) hospf, isisStep_empty (S.noIsis i) hisis, hbp] at hy
    simp only [Array.append_empty, Array.mem_append] at hy
    rcases hy with hy | hy
    · exact absurd hyp (not_own hp (S.baseOwn i y hy))
    · have hy := (Array.mem_filter.mp hy).1
      rcases mem_exposed hy with hy | hy
      · exact hcand y (hsel1 y hy) hyp
      · exact hcand y (hsel2 y hy) hyp
  · exact hcand y (hsel1 y hy) hyp
  · exact hcand y (hsel2 y hy) hyp

end Trial
