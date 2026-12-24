import experiments.fattree.runs.trial.Exports

/-! # The facts the checks give, and where a router's candidates for the destination come from -/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  FatTree

section
variable {N : Network} {o : Fin N.size}

structure RouterFacts (N : Network) (o v : Fin N.size) : Prop where
  index : N.routers[v].index = v.val
  fwd : fwdRouterB N.routers[v] = true
  bgp : ∃ p, N.routers[v].bgp = some p ∧ p.aggregates = #[]
  ospf : N.routers[v].ospf = none
  isis : N.routers[v].isis = none
  statics : N.routers[v].conditionalStatics = #[]
  gens : N.routers[v].vrf.generatedRoutes = #[]
  ann : N.routers[v].announcements = #[]
  rib : N.routers[v].config.exportBgpFromBgpRib = true
  links : ∀ l ∈ N.routers[v].bgpLinks, linkCheck N v l = true
  uniq : ∀ l ∈ N.routers[v].bgpLinks, ∀ l' ∈ N.routers[v].bgpLinks,
    l.session.remoteIp = l'.session.remoteIp → l.sender = l'.sender
  tierOk : tierOfAs N (asn N v) = some (tierA (asn N v))
  edge : FatTree.tier (hostOf N v) = some 0 → dist N v ∈ [0, 2, 4]
  origin : v = o → originCheck N.routers[v] = true ∧ dist N v = 0
  base : v ≠ o → ∀ b ∈ N.routers[v].base, b.network ≠ dst

theorem routerFacts (h : netCheck N o = true) (v : Fin N.size) : RouterFacts N o v := by
  unfold netCheck at h
  have h := List.all_eq_true.mp h v (List.mem_finRange v)
  unfold routerCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Array.isEmpty_iff,
    Array.all_eq_true', bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true', and_assoc] at h
  obtain ⟨h1, h0, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨h1, h0, ?_, h3, h4, h5, h6, h7, h8, h9, ?_, h11, ?_, ?_, ?_⟩
  · revert h2; split
    · rename_i p hp; intro h; exact ⟨p, hp, by simpa using h⟩
    · intro h; cases h
  · intro l hl l' hl' heq
    have := h10 l hl l' hl'
    rcases this with h | h
    · exact absurd heq h
    · exact h
  · intro ht
    rcases h12 with h | h
    · exact absurd ht h
    · simpa using h
  · intro hv; subst hv; simpa using h13
  · intro hv b hb hbd
    simp only [hv, if_false, Array.all_eq_true', bne_iff_ne, ne_eq] at h13
    exact h13 b hb hbd

end

end FatTreeVF

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  FatTree

section
variable {N : Network} {o : Fin N.size}

theorem originCheck_spec {r : Router} (h : originCheck r = true) :
    ∃ p, r.bgp = some p ∧ (∃ b ∈ r.base, b.network = dst ∧ b.nonRouting = false) ∧
      ∀ b ∈ r.base, b.network = dst → b.isBgpRoute = false ∧ redistSome r.config p b = true ∧
        redistGood r.config p p.redistributionPolicy .redistribute b = true ∧
        redistGood r.config p p.independentNetworkPolicy .network b = true := by
  unfold originCheck at h
  split at h
  · cases h
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.any_eq_true', beq_iff_eq, Bool.not_eq_true',
      Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨b, hb, hb1, hb2⟩, h2⟩ := h
    refine ⟨p, hp, ⟨b, hb, hb1, hb2⟩, fun b hb hbd => ?_⟩
    rcases h2 b hb with h | h
    · exact absurd hbd h
    · simpa [and_assoc] using h

theorem states_lt {Y : Fin N.size → RouterState} {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

/-- **Where a candidate for the destination comes from**: `o` originates it, or it is the
import of a best route for the destination of a neighbor. -/
theorem cand_dst (hN : netCheck N o = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N o w (Y w)) {p : BgpProcess} (hp : N.routers[v].bgp = some p)
    {oldMain : Rib} {cands : Array Route}
    (h : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) oldMain #[] = .ok cands)
    {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) :
    (v = o ∧ originGood y = true) ∨
    (∃ l ∈ N.routers[v].bgpLinks, ∃ hs : l.sender < N.size, ∃ r' ∈ (Y ⟨l.sender, hs⟩).bgpBest,
      r'.network = dst ∧ ∃ a, r'.bgp = some a ∧ Imported l.session (asn N ⟨l.sender, hs⟩) r' a y ∧
      Bgp.AsPath.containsAs (#[AsSet.single (asn N ⟨l.sender, hs⟩)] ++ a.asPath) (asn N v) =
        false) := by
  have F := routerFacts hN v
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
  · -- originated
    left
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [F.rib, if_true] at hnm
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      have hred := mem_ret_toArray hws hy
      have hx := Array.mem_toList_iff.mp hx
      have hxd : x.network = dst := (redistribute_network hred).symm.trans hyd
      have hm := (hY v).main x hx hxd
      by_cases hvo : v = o
      · refine ⟨hvo, ?_⟩
        simp only [hvo, if_true] at hm
        obtain ⟨p', hp', _, hb⟩ := originCheck_spec (F.origin hvo).1
        rw [hp] at hp'; cases hp'
        obtain ⟨_, _, hg1, hg2⟩ := hb x (hvo ▸ hm) hxd
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
        rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · unfold redistGood at hg1; rw [hpol] at hg1; simp only [hred] at hg1; exact hg1
        · unfold redistGood at hg2; rw [hpol] at hg2; simp only [hred] at hg2; exact hg2
      · simp only [hvo, if_false] at hm
        rw [redistribute_bgpRoute hm] at hred
        cases hred
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, _⟩ := mem_collect hannd hy
      rw [F.ann] at ha; simp at ha
    · right
      obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      have hlc := F.links l hl
      obtain ⟨hs, _⟩ := linkCheck_spec hlc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hadd, _, hgen, _⟩ := (linkCheck_spec hlc).2
      split at hzs
      · rename_i k hk
        have hk' : k = N.routers[l.sender] := by
          rw [Array.getElem?_eq_getElem hs] at hk; exact (Option.some.inj hk).symm
        subst hk'
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨e, he, ws, hws, hy⟩ := mem_collect hzs hy
        have himp := mem_ret_toArray hws hy
        rw [states_lt hs] at hxs
        obtain ⟨r', hr', hexp⟩ := exports_from hxs hadd hgen
          (routerFacts hN ⟨l.sender, hs⟩).rib (Array.mem_toList_iff.mp he)
        have hrd : r'.network = dst :=
          (exportRoute_network hexp).1.symm.trans ((importRoute_network himp).1.symm.trans hyd)
        have hg := (hY ⟨l.sender, hs⟩).best r' hr' hrd
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hg.bgp
        have hca : a.communities = {} := by
          have := hg.comm; simp only [Route.communities, ha, Option.map_some, Option.getD_some] at this
          exact this
        obtain ⟨hs', e', hexp', hrej, hacc⟩ := transfer hlc ha hca
        rw [hexp] at hexp'
        cases hexp'
        refine ⟨l, hl, hs, r', hr', hrd, a, ha, ?_⟩
        cases hc : Bgp.AsPath.containsAs (#[AsSet.single (asn N ⟨l.sender, hs⟩)] ++ a.asPath)
          (asn N v)
        · obtain ⟨y', hy', hI⟩ := hacc hc
          rw [himp] at hy'
          cases hy'
          exact ⟨hI, rfl⟩
        · rw [hrej hc] at himp; cases himp
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · obtain ⟨⟨ip, x⟩, ha, _⟩ := mem_collect hextl hy
      simp at ha
  · obtain ⟨p', hp', hagg⟩ := F.bgp
    rw [hp] at hp'; cases hp'
    obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs y hy
    rw [hagg] at ha; simp at ha

end

end FatTreeVF
