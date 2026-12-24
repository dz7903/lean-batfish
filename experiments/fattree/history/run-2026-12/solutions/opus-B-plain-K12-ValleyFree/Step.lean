import experiments.fattree.runs.trial.Helpers

/-! # One router's update -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model

theorem states_index {v : Fin N.size} {p : BgpProcess} (hf : RouterFacts v p)
    (Y : N.system.States) : N.states Y (routerAt N v).index = Y v := by
  simp [Network.states, hf.index]; rfl

theorem states_lt (Y : N.system.States) {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]; rfl

theorem update_shape (v : Fin N.size) (Y : N.system.States) {p : BgpProcess}
    (hf : RouterFacts v p) :
    ∃ cands, (routerAt N v).bgpCandidates N.routers p (N.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands ∧
      ((N.system.update v Y #[]).bgp, (N.system.update v Y #[]).bgpBest) =
        selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands ∧
      (N.system.update v Y #[]).main =
        mainRib ((routerAt N v).base ++ (N.system.update v Y #[]).bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N stepOk v Y #[] (by simp)
  rw [hupd]
  have hst' : (routerAt N v).step N.routers (N.states Y) #[] = .ok st := hst
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst'
  rw [states_index hf] at hospf hisis hbgp hstat hgens
  simp [Router.ospfStep, hf.ospf, pure, Except.pure] at hospf
  simp [Router.isisStep, hf.isis, pure, Except.pure] at hisis
  simp [Router.activeStatics, hf.stat, Router.collect, pure, Except.pure] at hstat
  simp [Router.generated, hf.gen, pure, Except.pure] at hgens
  subst hospf hisis hstat hgens
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hf.bgp hbgp
  refine ⟨cands, hc, hsel, ?_⟩
  rw [hmain, hf.bgp]
  simp [exposed, hf.multi]

open Reasoning in
/-- What a router sends over a session without add-path: exports of its best paths. -/
theorem mem_exports {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) (hfrom : k.config.exportBgpFromBgpRib = true)
    (hap : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {x : Route} (hmem : x ∈ xs) : ∃ r ∈ ks.bgpBest, Bgp.exportRoute k.config s r = .ok (some x) := by
  unfold Router.exports at hx
  cases hp : k.bgp with
  | none => simp [hp, pure, Except.pure] at hx; subst hx; simp at hmem
  | some p =>
    simp only [hp] at hx
    obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
    obtain ⟨sent, hsent, hx⟩ := bind_ok hx
    obtain ⟨gens, hgens, hx⟩ := bind_ok hx
    simp only [hgen, Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hgens
    subst hgens
    simp only [pure, Except.pure, Except.ok.injEq, Array.foldl_empty] at hx
    subst hx
    obtain ⟨⟨r, r'⟩, hpr, zs, hzs, hz⟩ := mem_collect hsent hmem
    simp only [hap, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind,
      Except.ok.injEq] at hzs
    subst hzs
    simp only [Array.mem_singleton] at hz
    subst hz
    unfold Router.exportPairs at hpairs
    simp only [hp, hfrom] at hpairs
    obtain ⟨fromRib, hfromRib, hpairs⟩ := bind_ok hpairs
    simp only [↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hpairs
    subst hpairs
    have hpr := Array.mem_toList_iff.mp hpr
    simp only [Array.append_empty] at hpr
    obtain ⟨r0, hr0, ws, hws, hw⟩ := mem_collect hfromRib hpr
    simp only [hap, Bool.false_eq_true, ↓reduceIte] at hr0
    refine ⟨r0, Array.mem_toList_iff.mp hr0, ?_⟩
    split at hws
    · cases he : Bgp.exportRoute k.config s r0 with
      | error e => rw [he] at hws; simp [bind, Except.bind] at hws
      | ok o =>
        rw [he] at hws
        cases o with
        | none => simp [bind, Except.bind, pure, Except.pure] at hws; subst hws; simp at hw
        | some y =>
          simp [bind, Except.bind, pure, Except.pure] at hws; subst hws
          simp at hw
          obtain ⟨rfl, rfl⟩ := hw
          rfl
    · simp [pure, Except.pure] at hws; subst hws; simp at hw

open Reasoning in
/-- Where the candidates come from, when the router makes no announcements and no aggregates
and receives nothing from outside: a main-RIB route redistributed by an origination policy, or
an import of what a neighbor sends. -/
theorem cands_from {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[])
    {y : Route} (hy : y ∈ cands) :
    (∃ nm ∈ bgpOrigination r.config p, ∃ pol, nm.1.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol nm.2 x = .ok (some y)) ∨
    (∃ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ∃ xs,
      k.exports (X l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
        Bgp.importRoute r.config l.session x = .ok (some y)) := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · left
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨(name, mech), hnm, pol, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, _⟩ := mem_collect hannd hy
      rw [hann] at ha; simp at ha
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      split at hzs
      · rename_i k hk
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact Or.inr ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx,
          mem_ret_toArray hws hy⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · obtain ⟨_, ha, _⟩ := mem_collect hextl hy
      simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs y hy
    rw [hagg] at ha; simp at ha

theorem router_of_getElem? {k : Fin N.size} {l : BgpLink} (hk : k.val = l.sender) {k' : Router}
    (h : N.routers[l.sender]? = some k') : k' = routerAt N k := by
  rw [← hk] at h
  simp [routerAt] at h
  exact h.symm

/-- **The candidates for the destination** are good, BGP routes, and either originated by
`edge0_0` or learned from a neighbor's best path. -/
theorem cands_ok {v : Fin N.size} {p : BgpProcess} (hf : RouterFacts v p) {Y : N.system.States}
    (hY : ∀ w, Inv w (Y w)) {cands : Array Route}
    (hc : (routerAt N v).bgpCandidates N.routers p (N.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands)
    {c : Route} (hcm : c ∈ cands) (hcd : c.network = dst) :
    goodB v c = true ∧ c.isBgpRoute = true ∧
      (origOkB v c = true ∨ ∃ l ∈ (routerAt N v).bgpLinks, ∃ k : Fin N.size, k.val = l.sender ∧
        ∃ r' ∈ (Y k).bgpBest, r'.network = dst ∧
          c.asPath = #[AsSet.single l.session.remoteAs] ++ r'.asPath ∧ Learned l.session c) := by
  rcases cands_from hc hf.ann hf.agg hcm with
    ⟨nm, hnm, pol, hpol, x, hx, hred⟩ | ⟨l, hl, k', hk', xs, hxs, x, hxm, himp⟩
  · have hxd : x.network = dst := (Reasoning.redistribute_network hred).symm.trans hcd
    rcases (hY v).1 x hx hxd with hxb | hxb
    · have hr := hf.redist
      unfold redistOkB at hr
      simp only [List.all_eq_true] at hr
      have hr := hr nm hnm
      obtain ⟨name, mech⟩ := nm
      simp only [] at hr hpol
      rw [hpol] at hr
      simp only [Array.all_eq_true'] at hr
      have hr := hr x hxb
      simp only [hxd, bne_self_eq_false, Bool.false_or, hred] at hr
      have ho := hr
      unfold origOkB at hr
      simp only [Bool.and_eq_true] at hr
      exact ⟨hr.1.1.1.2, hr.1.1.2, Or.inl ho⟩
    · rw [redistribute_bgpRoute hxb] at hred; cases hred
  · obtain ⟨k, lf⟩ := hf.links l hl
    have hk'k := router_of_getElem? lf.sender hk'
    clear hk'
    rw [hk'k] at hxs
    rw [← lf.sender, states_lt Y k.isLt] at hxs
    obtain ⟨pk, hfk⟩ := routerFacts k
    obtain ⟨r', hr', hexp⟩ := mem_exports hxs hfk.fromRib lf.noAddPath lf.noGen hxm
    obtain ⟨hnet, hpath, hgen, hlearn⟩ := export_import lf.plain hexp himp
    have hr'd : r'.network = dst := hnet.symm.trans hcd
    obtain ⟨hgood, hbgp⟩ := (hY k).2.2 r' hr' hr'd
    refine ⟨good_step lf.hd lf.htier lf.hdasK lf.hT hpath hgood, ?_,
      Or.inr ⟨l, hl, k, lf.sender, r', hr', hr'd, hpath, hlearn⟩⟩
    obtain ⟨b, hb, _⟩ := hlearn.bgp
    simp only [Route.isBgpRoute, Bool.and_eq_true, Option.isSome_iff_exists,
      Bool.not_eq_true'] at hbgp ⊢
    exact ⟨⟨b, hb⟩, hgen ▸ hbgp.2⟩

open Reasoning in
/-- An originated route leaves a candidate of the same source, from a route originated for
the same network. -/
theorem cands_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {nm : Option String × OriginMechanism} (hnm : nm ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : nm.1.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol nm.2 x = .ok (some z)) :
    ∃ y', (∃ nm' ∈ bgpOrigination r.config p, ∃ pol',
        nm'.1.bind r.config.routingPolicies.find? = some pol' ∧
        ∃ x' ∈ old.main, Bgp.redistribute r.config p pol' nm'.2 x' = .ok (some y')) ∧
      y'.network = z.network ∧ ∃ y ∈ cands, sourceKey y = sourceKey y' := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hzo : z ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig hnm
    refine collect_mem horig hnm hzs ?_
    obtain ⟨name, mech⟩ := nm
    simp only [] at hzs hpol hz
    rw [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y', hy', hy'n⟩ := localBest_cover p hzo
  refine ⟨y', ?_, hy'n, ?_⟩
  · obtain ⟨⟨name, mech⟩, hnm', zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy')
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol' hpol'
      obtain ⟨x', hx', ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨(name, mech), hnm', pol', hpol', x', Array.mem_toList_iff.mp hx', mem_ret_toArray hws hy⟩
  · exact evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ hy'))

end FatTree.Plain.Trial
