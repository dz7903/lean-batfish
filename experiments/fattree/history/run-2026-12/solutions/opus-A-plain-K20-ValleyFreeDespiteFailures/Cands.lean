import experiments.fattree.runs.trial.Transfer

namespace FatTree.Plain.K20.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false

/-- What the router checks give. -/
structure RouterFacts (i : Nat) : Prop where
  index : (rtr i).index = i
  ann : (rtr i).announcements = #[]
  exp : (rtr i).config.exportBgpFromBgpRib = true
  stat : (rtr i).conditionalStatics = #[]
  gen : (rtr i).vrf.generatedRoutes = #[]
  ospf : (rtr i).ospf = none
  isis : (rtr i).isis = none
  fwd : fwdRouterB (rtr i) = true
  bgp : ∃ p, (rtr i).bgp = some p ∧ p.aggregates = #[] ∧ p.multipathEbgp = false ∧
    p.multipathIbgp = false
  base : ((rtr i).base.filter (·.network == dst)).size = (if i = e00 then 1 else 0)
  links : ∀ l ∈ (rtr i).bgpLinks, LinkFacts i l
  origin : originB i = true
  baseNR : ∀ b ∈ (rtr i).base, b.nonRouting = false

theorem routerFacts {i : Nat} (hi : i < 500) : RouterFacts i := by
  have h := routers_ok i hi
  simp only [routerB, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.isEmpty_iff, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, ?_, h12, ?_⟩
  · revert h9
    cases hp : (rtr i).bgp with
    | none => intro h; cases h
    | some p =>
      intro h
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h
      exact ⟨p, rfl, h.1.1, h.1.2, h.2⟩
  · intro l hl
    exact linkFacts ((Array.all_eq_true'.mp h11) l hl)
  · intro b hb; simpa using (Array.all_eq_true'.mp h13) b hb

theorem getElem?_routers {k : Nat} (hk : k < 500) : N.routers[k]? = some (rtr k) := by
  have : k < N.routers.size := by rw [show N.routers.size = 500 from size_eq]; exact hk
  simp [rtr, this]

/-- What a router sends: the exports of its best paths. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    {p : BgpProcess} (hp : k.bgp = some p) (hadd : s.additionalPaths = false)
    (hgen : s.localEnd.peer.generatedRoutes = #[]) (hexp : k.config.exportBgpFromBgpRib = true)
    (h : k.exports ks s = .ok xs) {x : Route} (hx : x ∈ xs) :
    ∃ r ∈ ks.bgpBest, Bgp.exportRoute k.config s r = .ok (some x) := by
  unfold Router.exports at h
  simp only [hp] at h
  obtain ⟨pairs, hpairs, h⟩ := bind_ok h
  obtain ⟨sent, hsent, h⟩ := bind_ok h
  obtain ⟨gens, hgens, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  rw [hgen] at hgens
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hgens
  subst hgens
  simp only [List.foldl_nil, Array.foldl_empty] at hx
  obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hx
  simp only [hadd] at hzs
  simp [bind, Except.bind, pure, Except.pure] at hzs
  subst hzs
  have hyr : x = r' := by simpa using hy
  subst hyr
  have hq := Array.mem_toList_iff.mp hq
  unfold Router.exportPairs at hpairs
  simp only [hp, hexp] at hpairs
  obtain ⟨fromRib, hrib, hpairs⟩ := bind_ok hpairs
  simp [bind, Except.bind, pure, Except.pure] at hpairs
  subst hpairs
  obtain ⟨r0, hr0, ws, hws, hq⟩ := mem_collect hrib (by simpa using hq)
  split at hws
  · obtain ⟨o, ho, hws⟩ := bind_ok hws
    simp only [pure, Except.pure, Except.ok.injEq] at hws
    subst hws
    cases o with
    | none => simp at hq
    | some r'' =>
      have hq' : r = r0 ∧ x = r'' := by simpa using hq
      obtain ⟨rfl, rfl⟩ := hq'
      have hr0 := Array.mem_toList_iff.mp hr0
      rw [hadd] at hr0
      exact ⟨r, hr0, ho⟩
  · simp [pure, Except.pure] at hws; subst hws; simp at hq


theorem arr_getElem? {rs : Array Router} {k : Nat} {r : Router} (h : rs[k]? = some r) :
    r = rs[k]! := by
  have hk : k < rs.size := by
    rcases Nat.lt_or_ge k rs.size with h' | h'
    · exact h'
    · rw [Array.getElem?_eq_none h'] at h; cases h
  rw [Array.getElem?_eq_getElem hk] at h
  cases h
  exact (getElem!_pos rs k hk).symm

theorem rtr_of_getElem? {k : Nat} {r : Router} (h : N.routers[k]? = some r) : r = rtr k :=
  arr_getElem? h

/-- **Where candidates for the destination come from**: `edge0_0`'s own route, or the import
of the export of a neighbor's best path. -/
theorem cand_class {i : Nat} (hi : i < 500) {p : BgpProcess} (hp : (rtr i).bgp = some p)
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (h : (rtr i).bgpCandidates N.routers p X old oldMain #[] = .ok cands)
    (hmain : ∀ x ∈ old.main, x.network = dst → x ∈ (rtr i).base ∨ x.isBgpRoute = true)
    {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) :
    (i = e00 ∧ y0B y = true) ∨
    (∃ l ∈ (rtr i).bgpLinks, ∃ r ∈ (X l.sender).bgpBest, ∃ x,
      Bgp.exportRoute (rtr l.sender).config l.session.reverse r = .ok (some x) ∧
      Bgp.importRoute (rtr i).config l.session x = .ok (some y)) := by
  have hf := routerFacts hi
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
      have hred := mem_ret_toArray hws hy
      have hx := Array.mem_toList_iff.mp hx
      have hxd : x.network = dst := by rw [← redistribute_network hred]; exact hyd
      rcases hmain x hx hxd with hb | hb
      · have ho := hf.origin
        dsimp only [originB] at ho
        rw [hp] at ho
        simp only [List.all_eq_true] at ho
        have hnm' : (name, mech) ∈ [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, .network)] := by simpa [hf.exp] using hnm
        have h1 := ho (name, mech) hnm'
        simp only [hpol] at h1
        have h2 := (Array.all_eq_true'.mp h1) x hb
        simp only [hxd, bne_self_eq_false, Bool.false_or] at h2
        by_cases hie : i = e00
        · subst hie
          simp only [beq_self_eq_true, ↓reduceIte] at h2
          rw [hred] at h2
          exact ⟨rfl, h2⟩
        · have : (i == e00) = false := by simpa using hie
          simp only [this, Bool.false_eq_true, ↓reduceIte] at h2
          rw [hred] at h2
          cases h2
      · rw [redistribute_bgpRoute hb] at hred; cases hred
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · rw [hf.ann] at hannd
      simp [Router.collect, pure, Except.pure] at hannd
      subst hannd; simp at hy
    · right
      obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      have hlf := hf.links l hl
      split at hzs
      · rename_i k hk
        have hk' := rtr_of_getElem? hk
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        rw [hk'] at hxs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        have himp := mem_ret_toArray hws hy
        have hkf := routerFacts hlf.lt
        obtain ⟨pk, hpk, _⟩ := hkf.bgp
        obtain ⟨r, hr, hexp⟩ := exports_from hpk hlf.addp hlf.gen hkf.exp hxs
          (Array.mem_toList_iff.mp hx)
        exact ⟨l, hl, r, hr, x, hexp, himp⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · simp [Router.collect, pure, Except.pure] at hextl
      subst hextl; simp at hy
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs y hy
    obtain ⟨_, _, hagg, _⟩ := hf.bgp
    rw [hp] at *
    simp_all

end FatTree.Plain.K20.Proof
