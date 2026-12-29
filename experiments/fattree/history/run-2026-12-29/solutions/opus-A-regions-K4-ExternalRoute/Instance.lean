import experiments.fattree.runs.trial.Live

/-!
# `Facts` from checks and policy-level hypotheses

For a network `N` that passes computed checks (`NetChecks`), the router-level liveness facts
of `Trial.Facts` follow from statements about single routes crossing single sessions
(`PolicyFacts`): what a gateway imports from the WAN, and what crosses one chosen link towards
each reached router. The safety invariant is kept as a router-level hypothesis
(`PolicyFacts.inv_step`).
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company

/-- Facts about the network computed by evaluation. -/
structure NetChecks (N : Network) : Prop where
  step : N.stepCheck = true
  conn : N.routers.all connCheckB = true
  fwd : N.routers.all fwdRouterB = true
  index : ∀ i : Fin N.size, N.routers[i].index = i.val
  bgp : ∀ i : Fin N.size, N.routers[i].bgp.isSome = true
  sessions : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks,
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true

/-- The invariant: usable routes, and every route for `p` good at the router. -/
def InvOf {N : Network} (p : Prefix) (Good : Fin N.size → Route → Prop) (i : Fin N.size)
    (x : RouterState) : Prop :=
  AllFwd x ∧ ∀ r ∈ x.main ++ x.bgp ++ x.bgpBest, r.network = p → Good i r

/-- What remains: facts about policies on single (symbolic) routes, and the safety invariant. -/
structure PolicyFacts (N : Network) (p : Prefix) (t : Nat) where
  /-- The properties a route for `p` has at each router. -/
  Good : Fin N.size → Route → Prop
  /-- The routers that get a route for `p`, and their order. -/
  Reach : Fin N.size → Prop
  rank : Fin N.size → Nat
  reach_branch : ∀ i, IsBranch N i → Reach i
  /-- A gateway takes every announcement in order of `p` from the WAN. -/
  wan_live : ∀ i, IsGateway N i → ∀ e ∈ N.routers[i].externalPeers, ∀ y : Route,
    y.network = p → InOrder t y →
    (∃ asPath communities med origin, y = announcement e.1 p asPath communities med origin) →
    ∃ z, Bgp.importRoute N.routers[i].config e.2 y = .ok (some z) ∧ z.nextHop = .ip e.1
  /-- A reached router that is not a gateway has a link from a reached router of lower rank
  over which every good route for `p` crosses. -/
  link_live : ∀ i, Reach i → ¬ IsGateway N i → ∃ l ∈ N.routers[i].bgpLinks,
    ∃ hk : l.sender < N.size, rank ⟨l.sender, hk⟩ < rank i ∧ Reach ⟨l.sender, hk⟩ ∧
    ∀ y : Route, y.network = p → Good ⟨l.sender, hk⟩ y →
    ∃ e z, Bgp.exportRoute N.routers[l.sender].config l.session.reverse y = .ok (some e) ∧
      Bgp.importRoute N.routers[i].config l.session e = .ok (some z) ∧
      z.nextHop = .ip l.session.remoteIp
  /-- Good routes are marked external and of class `t`. -/
  good_safe : ∀ i r, Good i r → (communitiesOf r).contains externalTag = true ∧ OfClass t r
  /-- The safety invariant is kept by every update. -/
  inv_step : ∀ i (Y : Fin N.size → RouterState) x, Announced N p t i x →
    (∀ k, InvOf p Good k (Y k)) → InvOf p Good i (N.system.update i Y x)

theorem states_lt {N : Network} (Y : Fin N.size → RouterState) {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  unfold Network.states; rw [dif_pos hk]

theorem invOf_empty {N : Network} {p : Prefix} {Good : Fin N.size → Route → Prop} (i : Fin N.size) :
    InvOf p Good i {} := by
  refine ⟨allFwd_empty, ?_⟩
  intro r hr; simp at hr

/-- **The liveness step.** -/
theorem q_step {N : Network} (C : NetChecks N) {p : Prefix} {t : Nat} (P : PolicyFacts N p t)
    (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Announced N p t i x)
    (hI : ∀ k, InvOf p P.Good k (Y k)) (h0 : ∀ k, LinksResolve N.routers[k] (Y k))
    (hlow : ∀ k, P.rank k < P.rank i → P.Reach k → ∃ b ∈ (Y k).bgpBest, b.network = p) :
    P.Reach i → ∃ b ∈ (N.system.update i Y x).bgpBest, b.network = p := by
  intro hreach
  have hin := announced_input hx
  obtain ⟨st, hst, heq⟩ := update_ok N C.step i Y x fun a ha => (hin a ha).1
  rw [heq]
  obtain ⟨bp, hbp⟩ := Option.isSome_iff_exists.mp (C.bgp i)
  have hold : N.states Y N.routers[i].index = Y i := by
    rw [C.index i]; exact states_lt Y i.isLt
  by_cases hg : IsGateway N i
  · obtain ⟨a, ha, hap, e, he, hea⟩ := hx.2.2 hg
    have hfind : ∃ e', N.routers[i].externalPeers.find? (·.1 == a.1) = some e' := by
      cases hf : N.routers[i].externalPeers.find? (·.1 == a.1) with
      | some e' => exact ⟨e', rfl⟩
      | none =>
        have := Array.find?_eq_none.mp hf e he
        simp [hea] at this
    obtain ⟨e', hfind⟩ := hfind
    have he' : e' ∈ N.routers[i].externalPeers := Array.mem_of_find?_eq_some hfind
    have hea' : e'.1 = a.1 := by simpa using Array.find?_some hfind
    have hord := hx.2.1 a ha hap
    obtain ⟨network, asPath, communities, med, origin, hann⟩ := hx.1 a ha
    have hshape : ∃ asPath communities med origin,
        a.2 = announcement e'.1 p asPath communities med origin := by
      refine ⟨asPath, communities, med, origin, ?_⟩
      rw [hann, hea']
      have : network = p := by rw [← hap, hann]; rfl
      rw [this]
    obtain ⟨z, hz, hznh⟩ := P.wan_live i hg e' he' a.2 hap hord hshape
    have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
      rw [hold]
      unfold resolvedIn
      rw [hznh]
      simp [(h0 i).2 e' he']
    obtain ⟨b, hb, hbn⟩ := selects_of_external hst hbp ha hfind hz hres
    refine ⟨b, hb, ?_⟩
    rw [hbn, (Reasoning.importRoute_network hz).1, hap]
  · obtain ⟨l, hl, hk, hrk, hreachk, hcross⟩ := P.link_live i hreach hg
    obtain ⟨y, hy, hyn⟩ := hlow ⟨l.sender, hk⟩ hrk hreachk
    have hgood : P.Good ⟨l.sender, hk⟩ y :=
      (hI ⟨l.sender, hk⟩).2 y (by simp [hy]) hyn
    obtain ⟨e, z, he, hz, hznh⟩ := hcross y hyn hgood
    have hkr : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hk
    obtain ⟨kp, hkp⟩ := Option.isSome_iff_exists.mp (C.bgp ⟨l.sender, hk⟩)
    have hy' : y ∈ (N.states Y l.sender).bgpBest := by rw [states_lt Y hk]; exact hy
    have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
      rw [hold]
      unfold resolvedIn
      rw [hznh]
      simp [(h0 i).1 l hl]
    obtain ⟨hap, hadv⟩ := C.sessions i l hl
    obtain ⟨b, hb, hbn⟩ := selects_of_link hst hbp hl hkr hkp hap hadv hy' he hz hres
    refine ⟨b, hb, ?_⟩
    rw [hbn, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hyn]

/-- **`Facts` from the checks and the policy facts.** -/
def factsOf {N : Network} (C : NetChecks N) {p : Prefix} {t : Nat} (P : PolicyFacts N p t) :
    Facts N p t where
  Inv := InvOf p P.Good
  Q₀ i x := LinksResolve N.routers[i] x
  Q i x := P.Reach i → ∃ b ∈ x.bgpBest, b.network = p
  rank := P.rank
  inv_init := invOf_empty
  inv_step := P.inv_step
  q0_step i Y x hx hI := q0_step C.step C.conn C.fwd i Y x hx fun k => (hI k).1
  q_step i Y x hx hI h0 hlow := q_step C P i Y x hx hI h0 fun k hk hr => hlow k hk hr
  branch i x hi hq := by
    obtain ⟨b, hb, hbn⟩ := hq (P.reach_branch i hi)
    exact ⟨b, hb, hbn⟩
  safe i x hI r hr := P.good_safe i r ((hI).2 r (by simp [hr.1]) hr.2)

theorem of_policyFacts {N : Network} (C : NetChecks N) {p : Prefix} {t : Nat}
    (P : PolicyFacts N p t) :
    N.system.EventuallyStable (Announced N p t) N.init (External.Requirement N p t) :=
  of_facts (factsOf C P)

end Trial
