import experiments.fattree.runs.trial.Struct

/-!
# One router's update

`update_parts`: in this network an update is a BGP selection among candidates, and the main
RIB is made of the router's own routes and its BGP best paths. `inv_update`: updates keep the
invariant.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem states_lt {N : Network} (Y : Fin N.size → RouterState) {k : Nat} (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

theorem allFwd_states {N : Network} {Y : Fin N.size → RouterState} (hY : ∀ w, AllFwd (Y w)) :
    ∀ k, AllFwd (N.states Y k) := by
  intro k
  unfold Network.states
  split
  · exact hY _
  · intro r hr; simp [RouterState.routes] at hr

theorem input_shape {N : Network} {p : Prefix} {S : List Nat} {v : Fin N.size} {x : Input}
    (hx : Announced N p S [] v x) {a : Ip × Route} (ha : a ∈ x) :
    a.2.nextHopIp? = some a.1 ∧ a.2.nonForwarding = false ∧ a.2.generated = false ∧
      a.2.nonRouting = false ∧ a.2.bgp.isSome = true := by
  obtain ⟨net, path, comms, med, origin, h⟩ := hx.1 a ha
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- What a successful update is made of, in this network. -/
theorem update_parts {N : Network} (hnet : netOk N = true)
    (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) :
    N.system.update v Y x = st ∧
    ∃ p, N.routers[v].bgp = some p ∧ ∃ cands,
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
        .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands ∧
      st.main = mainRib (N.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have hr := netOk_facts hnet v
  have hupd : N.system.update v Y x = st := by
    show N.routers[v].update N.routers (N.states Y) x = st
    unfold Router.update; rw [hst]
  refine ⟨hupd, ?_⟩
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, -, -, hmain⟩ :=
    step_parts hst
  obtain ⟨p, hp, hagg, hmp⟩ := hr.bgp
  have hold : N.states Y N.routers[v].index = Y v := by
    rw [hr.index]; exact states_lt Y v.2
  rw [hold] at hbgp hstat hgens hospf hisis
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, hp, cands, hc, hsel, ?_⟩
  have ho : ospfRes.2.2.2.2 = #[] := by
    simp only [Router.ospfStep, hr.ospf, pure, Except.pure, Except.ok.injEq] at hospf
    rw [← hospf]
  have hi : isisRes.2.2 = #[] := by
    simp only [Router.isisStep, hr.isis, pure, Except.pure, Except.ok.injEq] at hisis
    rw [← hisis]
  have hs : stat = #[] := by
    simp only [Router.activeStatics, hr.statics, Array.toList_empty, Router.collect, pure,
      Except.pure, Except.ok.injEq] at hstat
    rw [← hstat]
  have hg : gens = #[] := by
    simp only [Router.generated, hr.gens, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at hgens
    rw [← hgens]
  rw [hmain, ho, hi, hs, hg, hp]
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte, Array.append_empty]

/-- A failed update keeps the router's state. -/
theorem update_error {N : Network} (hnet : netOk N = true)
    (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) {e : String}
    (hst : N.routers[v].step N.routers (N.states Y) x = .error e) :
    N.system.update v Y x = Y v := by
  have hr := netOk_facts hnet v
  show N.routers[v].update N.routers (N.states Y) x = Y v
  unfold Router.update; rw [hst]
  simp only []
  rw [hr.index]; exact states_lt Y v.2

theorem routerOk_facts {N : Network} {S : List Nat} {v : Fin N.size} (h : routerOk N S v = true) :
    (∀ l ∈ N.routers[v].bgpLinks, linkSafe N S v l = true) ∧
    (∀ e ∈ N.routers[v].externalPeers, wanOk N S v e = true) ∧
    (N.routers[v].externalPeers ≠ #[] → tierN N v = 2) := by
  simp only [routerOk, Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, Array.isEmpty_iff,
    beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, h2, fun hne => h3.resolve_left hne⟩

theorem getElem?_router {N : Network} {l : BgpLink} {k : Router} (hs : l.sender < N.size)
    (hk : N.routers[l.sender]? = some k) : k = N.routers[l.sender] := by
  rw [Array.getElem?_eq_getElem hs] at hk
  exact (Option.some.inj hk).symm

/-- Candidates for the prefix are good. -/
theorem cands_good {N : Network} (hnet : netOk N = true) {p : Prefix} {S : List Nat}
    (hp : External p) (hok : ∀ v, routerOk N S v = true) (v : Fin N.size)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Announced N p S [] v x)
    (hY : ∀ w, Inv N p S w (Y w)) {bp : BgpProcess} (hbp : N.routers[v].bgp = some bp)
    {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers bp (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
      .ok cands) :
    ∀ y ∈ cands, y.network = p → Good S (tierN N v) y := by
  have hf := netOk_facts hnet
  have hr := hf v
  obtain ⟨bp', hbp', hagg, -⟩ := hr.bgp
  rw [hbp] at hbp'; cases hbp'
  obtain ⟨hsafe, hwan, htier⟩ := routerOk_facts (hok v)
  intro y hy hyp
  rcases bgpCandidates_from hc hy with ⟨pol, mech, x0, hx0, hred⟩ | ⟨a, ha, -⟩ |
    ⟨l, hl, k, hk, xs, hxs, x0, hx0, himp⟩ | ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hyys⟩
  · have hn0 := redistribute_network hred
    have hg := (hY v).main x0 hx0 (by rw [← hn0, hyp])
    have hb : x0.isBgpRoute = true := by simp [Route.isBgpRoute, hg.bgp, hg.gen]
    rw [redistribute_bgpRoute hb] at hred
    cases hred
  · rw [hr.ann] at ha; simp at ha
  · obtain ⟨hs, hadd, hgen, -⟩ := hr.links l hl
    have hk' := getElem?_router hs hk
    subst hk'
    rw [states_lt Y hs] at hxs
    have hx0p : x0.network = p := by rw [← (importRoute_network himp).1, hyp]
    obtain ⟨x1, hx1U, hx1p, hexp⟩ := exports_inBlock (block := fun n => n == p)
      (U := (Y ⟨l.sender, hs⟩).bgpBest ++ (Y ⟨l.sender, hs⟩).main) hxs
      (fun r hr _ => Array.mem_append_left _ hr) (fun r hr _ => Array.mem_append_right _ hr) hadd
      (by rw [hgen]; simp) hx0 (by simp [InBlock, hx0p])
    have hx1p' : x1.network = p := by simpa [InBlock] using hx1p
    have hg1 : Good S (tierN N ⟨l.sender, hs⟩) x1 := by
      rcases Array.mem_append.mp hx1U with h | h
      · exact (hY _).best x1 h hx1p'
      · exact (hY _).main x1 h hx1p'
    rcases hexp with hexp | ⟨hnb, -⟩
    · exact (link_good (hsafe l hl) hs (by exact (hf ⟨l.sender, hs⟩).use) hr.use hg1 hexp himp).1
    · simp [Route.isBgpRoute, hg1.bgp, hg1.gen] at hnb
  · have hshape := input_shape hx ha
    have hzp : a.2.network = p := by rw [← (importRoute_network himp).1, hyp]
    have hord := hx.2.1 a ha hzp
    have he' : e ∈ N.routers[v].externalPeers := Array.mem_of_find?_eq_some he
    have hne : N.routers[v].externalPeers ≠ #[] := by
      intro h; rw [h] at he'; simp at he'
    rw [htier hne]
    exact (wan_good (hwan e he') (hr.fabric hne) hr.use hp hord hzp hshape.2.2.1 hshape.2.2.2.1
      himp).1
  · obtain ⟨a, ha, -⟩ := aggregateRoutes_network hys y hyys
    rw [hagg] at ha; simp at ha

/-- **Updates keep the invariant.** -/
theorem inv_update {N : Network} (hnet : netOk N = true) {p : Prefix} {S : List Nat}
    (hp : External p) (hok : ∀ v, routerOk N S v = true) (v : Fin N.size)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Announced N p S [] v x)
    (hY : ∀ w, Inv N p S w (Y w)) : Inv N p S v (N.system.update v Y x) := by
  cases hst : N.routers[v].step N.routers (N.states Y) x with
  | error e => rw [update_error hnet v Y x hst]; exact hY v
  | ok st =>
  obtain ⟨hupd, bp, hbp, cands, hc, hsel, hmain⟩ := update_parts hnet v Y x hst
  rw [hupd]
  have hr := netOk_facts hnet v
  have hcand := cands_good hnet hp hok v Y x hx hY hbp hc
  have hsel1 : ∀ y ∈ st.bgp, y ∈ cands := fun y hy => by
    have : st.bgp = (selectBgp _ _ _ cands).1 := congrArg Prod.fst hsel
    rw [this] at hy; exact mem_selectBgp (Or.inl hy)
  have hsel2 : ∀ y ∈ st.bgpBest, y ∈ cands := fun y hy => by
    have : st.bgpBest = (selectBgp _ _ _ cands).2 := congrArg Prod.snd hsel
    rw [this] at hy; exact mem_selectBgp (Or.inr hy)
  have hbest : GoodRs p S (tierN N v) st.bgpBest :=
    fun y hy hyp => hcand y (hsel2 y hy) hyp
  refine ⟨step_fwd hst hr.fwd (allFwd_states fun w => (hY w).fwd)
    (fun a ha => (input_shape hx ha).2.1), ?_, fun y hy hyp => hcand y (hsel1 y hy) hyp, hbest⟩
  intro y hy hyp
  rw [hmain] at hy
  rcases Array.mem_append.mp (mem_mainRib hy) with hb | hb
  · obtain ⟨q, hq, hqc⟩ := hr.base y hb
    have := hp q hq
    rw [hyp] at hqc
    rw [hqc] at this; cases this
  · exact hbest y (Array.mem_filter.mp hb).1 hyp

end FatTree.Exits.K40.Sol
