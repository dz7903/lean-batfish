import experiments.fattree.runs.trial.Cands

/-! # One router's update: its shape, and the invariant -/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model Reasoning

theorem step_shape {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    {i : Nat} (hi : i < N.size) {X : Nat → RouterState} {st : RouterState}
    (h : N.routers[i].step N.routers X #[] = .ok st) :
    ∃ p cands, N.routers[i].bgp = some p ∧
      N.routers[i].bgpCandidates N.routers p X (X i) (Rib.ofRoutes (X i).main) #[] = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X i).main) (X i).bgp cands ∧
      st.main = mainRib (N.routers[i].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨_, _, hrf⟩ := check_parts hc
  have hf := hrf i hi
  obtain ⟨p, hp, _, hm1, hm2, _⟩ := hf.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts h
  rw [hf.index] at hospf hisis hbgp hstat hgens
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, cands, hp, hcands, hres, ?_⟩
  have ho : ospfRes = (#[], #[], #[], #[], #[]) := by
    simp [Router.ospfStep, hf.ospf, pure, Except.pure] at hospf; exact hospf.symm
  have hi' : isisRes = (#[], #[], #[]) := by
    simp [Router.isisStep, hf.isis, pure, Except.pure] at hisis; exact hisis.symm
  have hs : stat = #[] := by
    simp [Router.activeStatics, hf.cstat, Router.collect, pure, Except.pure] at hstat
    exact hstat
  have hg : gens = #[] := by
    simp [Router.generated, hf.gen, pure, Except.pure] at hgens; exact hgens
  rw [hmain, ho, hi', hs, hg, hp]
  simp [exposed, Bgp.ribSettings, hm1, hm2]

theorem goodL_hop {N : Network} {i : Nat} {l : BgpLink} {k : Router} (hlf : LinkFacts N i l k)
    {a : BgpAttrs} (hgood : GoodL a.asPath.toList) (hlen : dR N l.sender ≤ a.asPath.size) :
    GoodL (AsSet.single l.session.remoteAs :: a.asPath.toList) := by
  refine goodL_cons_single ?_ ?_ hgood
  · rw [hlf.remoteAs]; simpa [dR] using hlen
  · intro hnil
    have : dR N l.sender = 0 := by
      have : a.asPath.size = 0 := by simpa using congrArg List.length hnil
      omega
    rw [hlf.remoteAs]; exact dAs_eq_zero this

/-- A learned candidate for the destination. -/
theorem learned_dst {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    {i : Nat} (hi : i < N.size) {X : Nat → RouterState} {y : Route} (hy : Learned N i X y)
    (hn : y.network = dst) :
    ∃ l ∈ N.routers[i].bgpLinks, ∃ x ∈ (X l.sender).bgpBest, x.network = dst ∧
      ∃ a, x.bgp = some a ∧ GoodL a.asPath.toList ∧ dR N l.sender ≤ a.asPath.size ∧
      a.communities = {} ∧ x.metric = 0 ∧
      y.bgp = some { a with
        asPath := #[AsSet.single l.session.remoteAs] ++ a.asPath, weight := 0, communities := {},
        localPreference := 100, pathId := none, srcProtocol := some .bgp,
        originatorIp := l.session.remoteEnd.process.routerId, clusterList := #[],
        receivedFrom := .ip l.session.remoteIp, originMechanism := .learned,
        receivedFromRouteReflectorClient := false } ∧
      y.metric = 0 ∧ y.nonRouting = false ∧ y.protocol = .bgp ∧
      y.admin = Bgp.adminCost l.session.localEnd.process .bgp ∧
      GoodL (AsSet.single l.session.remoteAs :: a.asPath.toList) := by
  obtain ⟨_, _, hrf⟩ := check_parts hc
  obtain ⟨r, hr, l, hl, x, hx, a, hxa, hbest, hop⟩ := hy
  rw [Array.getElem?_eq_getElem hi] at hr
  cases hr
  obtain ⟨⟨k, hlf⟩, _, _⟩ := (hrf i hi).links l hl
  have hxn : x.network = dst := by rw [← hop.network]; exact hn
  obtain ⟨a', ha', hgood, hlen, hcom, hmet⟩ := hbest.2.2 hxn
  rw [hxa] at ha'; cases ha'
  refine ⟨l, hl, x, hx, hxn, a, hxa, hgood, hlen, hcom, hmet, ?_, ?_, hop.nonRouting, hop.protocol,
    hop.admin, goodL_hop hlf hgood hlen⟩
  · rw [hop.bgp]; rfl
  · rw [hop.metric, hmet]; split <;> rfl

/-- Updates keep the invariant. -/
theorem step_inv {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    {i : Nat} (hi : i < N.size) {X : Nat → RouterState} (hX : ∀ k, InvN N k (X k))
    {st : RouterState} (h : N.routers[i].step N.routers X #[] = .ok st) : InvN N i st := by
  obtain ⟨_, ⟨ro, hof⟩, hrf⟩ := check_parts hc
  have hf := hrf i hi
  obtain ⟨p, cands, hp, hcands, hres, hmain⟩ := step_shape hc hi h
  have hok := cands_ok hc hi hX hp hcands
  have hbest : ∀ y ∈ st.bgpBest, BestOk N i y := by
    intro y hy
    have hyc : y ∈ cands := mem_selectBgp (Or.inr (by rw [← hres]; exact hy))
    obtain ⟨h1, h2, h3⟩ := hok y hyc
    refine ⟨h1, h2, fun hn => ?_⟩
    rcases h3 hn with ⟨rfl, _, hpath, hcom, hmet, _⟩ | ⟨_, hl⟩
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h1
      rw [ha] at hpath hcom
      simp only [Option.map_some, Option.some.injEq] at hpath hcom
      refine ⟨a, ha, by simp [hpath, GoodL], ?_, hcom, hmet⟩
      simp [dR, hof.as, dAs]
    · obtain ⟨l, hl, x, hx, hxn, a, hxa, hgood, hlen, hcom, hmet, hyb, hym, _, _, _, hgood'⟩ :=
        learned_dst hc hi hl hn
      obtain ⟨⟨k, hlf⟩, _, _⟩ := hf.links l hl
      refine ⟨_, hyb, by simpa using hgood', ?_, rfl, hym⟩
      have := hlf.lip
      simp; omega
  refine ⟨step_fwd h hf.fwd (fun k => (hX k).1) (by simp), hbest, ?_⟩
  intro y hy hyb
  rw [hmain] at hy
  rcases Array.mem_append.mp (mem_mainRib hy) with hy | hy
  · simpa [baseOf, Array.getElem?_eq_getElem hi] using hy
  · have := hbest y (Array.mem_filter.mp hy).1
    simp [Route.isBgpRoute, this.1, this.2.1] at hyb

end FatTree.Trial
