import experiments.fattree.runs.trial.Reduction

/-!
# Liveness facts for one router's update

* `q0_step`: after any update, the next hops of the router's neighbors (inside and outside
  the network) resolve in its main RIB, when each such address is in a /31 of one of its base
  routes.
* `exports_mem'`: on a session that advertises inactive routes, a router sends the export of
  every best path.
* `selects_of_import`: if a route imported from a neighbor's export (or from a peer outside the
  network) has a next hop that resolves, the router selects a route for its prefix.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company

/-- The next hops of the router's neighbors resolve in the main RIB of state `x`. -/
def LinksResolve (r : Router) (x : RouterState) : Prop :=
  (∀ l ∈ r.bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (∀ e ∈ r.externalPeers, Bgp.resolvable (Rib.ofRoutes x.main) e.1 = true)

/-- Each neighbor's address is in a /31 that a routing base route of the router covers. -/
def connCheckB (r : Router) : Bool :=
  (r.bgpLinks.all fun l => r.base.any fun b =>
    b.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ && !b.nonRouting) &&
  (r.externalPeers.all fun e => r.base.any fun b =>
    b.network == Prefix.make e.1 ⟨31, by decide⟩ && !b.nonRouting)

theorem announced_input {N : Network} {p : Prefix} {t : Nat} {i : Fin N.size} {x : Input}
    (h : Announced N p t i x) : ∀ a ∈ x, a.2.nextHopIp?.isSome = true ∧ Fwd a.2 := by
  intro a ha
  obtain ⟨network, asPath, communities, med, origin, he⟩ := h.1 a ha
  rw [he]
  exact ⟨rfl, rfl⟩

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy
  simp [RouterState.routes] at hy

theorem allFwd_states {N : Network} {Y : Fin N.size → RouterState} (h : ∀ k, AllFwd (Y k)) :
    ∀ k, AllFwd (N.states Y k) := by
  intro k
  unfold Network.states
  split
  · exact h _
  · exact allFwd_empty

theorem resolves_of_base {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    {ip : Ip} (hnet : b.network = Prefix.make ip ⟨31, by decide⟩) (hfwd : Every Fwd (mainRib rs)) :
    Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨b, hb, rfl, hnr⟩
  exact resolvable_mainRib hy (hfwd y hy) (by decide) (hyn.trans hnet)

theorem q0_step {N : Network} (hc : N.stepCheck = true) (hconn : N.routers.all connCheckB = true)
    (hfc : N.routers.all fwdRouterB = true) {p : Prefix} {t : Nat} (i : Fin N.size)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Announced N p t i x)
    (hY : ∀ k, AllFwd (Y k)) : LinksResolve N.routers[i] (N.system.update i Y x) := by
  have hin := announced_input hx
  obtain ⟨st, hst, heq⟩ := update_ok N hc i Y x fun a ha => (hin a ha).1
  rw [heq]
  have hr : N.routers[i] ∈ N.routers := Array.getElem_mem _
  have hfwd : AllFwd st := step_fwd hst (Array.all_eq_true'.mp hfc _ hr) (allFwd_states hY)
    fun a ha => (hin a ha).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hmf : Every Fwd st.main := (AllFwd.tables hfwd).1
  rw [hmain] at hmf
  unfold LinksResolve
  rw [hmain]
  have hcc := Array.all_eq_true'.mp hconn _ hr
  simp only [connCheckB, Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at hcc
  refine ⟨fun l hl => ?_, fun e he => ?_⟩
  · obtain ⟨b, hb, hbn, hbr⟩ := hcc.1 l hl
    exact resolves_of_base (by simp [hb]) hbr hbn hmf
  · obtain ⟨b, hb, hbn, hbr⟩ := hcc.2 e he
    exact resolves_of_base (by simp [hb]) hbr hbn hmf

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths. -/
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

/-- **Selection from a neighbor.** If a neighbor `k` has a best path `r` whose export over the
session, imported, gives a route `z` whose next hop resolves, the router selects a route for
`z`'s network. -/
theorem selects_of_link {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (hst : r.step net X input = .ok st)
    {bp : BgpProcess} (hbp : r.bgp = some bp)
    {l : BgpLink} (hl : l ∈ r.bgpLinks) {k : Router} (hk : net[l.sender]? = some k)
    {kp : BgpProcess} (hkp : k.bgp = some kp)
    (hap : l.session.reverse.additionalPaths = false)
    (hadv : l.session.reverse.advertiseInactive = true)
    {x : Route} (hx : x ∈ (X l.sender).bgpBest) {e z : Route}
    (he : Bgp.exportRoute k.config l.session.reverse x = .ok (some e))
    (hz : Bgp.importRoute r.config l.session e = .ok (some z))
    (hres : resolvedIn (Rib.ofRoutes (X r.index).main) z = true) :
    ∃ b ∈ st.bgpBest, b.network = z.network := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hex := exports_mem' hxs hkp hap hadv hx he
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e hex z hz hres
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hy
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  refine ⟨b, hb', ?_⟩
  rw [hbn]
  exact congrArg Prod.fst hyk

/-- **Selection from outside.** If a route announced by a peer outside the network, imported,
gives a route `z` whose next hop resolves, the router selects a route for `z`'s network. -/
theorem selects_of_external {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (hst : r.step net X input = .ok st)
    {bp : BgpProcess} (hbp : r.bgp = some bp) {a : Ip × Route} (ha : a ∈ input)
    {e : Ip × Bgp.Session} (he : r.externalPeers.find? (·.1 == a.1) = some e) {z : Route}
    (hz : Bgp.importRoute r.config e.2 a.2 = .ok (some z))
    (hres : resolvedIn (Rib.ofRoutes (X r.index).main) z = true) :
    ∃ b ∈ st.bgpBest, b.network = z.network := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).1 a ha e he z hz hres
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hy
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  refine ⟨b, hb', ?_⟩
  rw [hbn]
  exact congrArg Prod.fst hyk

end Trial
