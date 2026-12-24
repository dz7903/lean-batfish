import experiments.fattree.runs.trial.Transfer
import experiments.fattree.runs.trial.Graph

/-!
# Where a router's candidates for the destination come from
-/

namespace FatTree.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

theorem rt_eq_of_getElem? {N : Network} {j : Nat} {k : Router} (h : N.routers[j]? = some k) :
    rt N j = k := by
  unfold rt
  simp [Array.getD, h]
  rcases Nat.lt_or_ge j N.routers.size with hj | hj
  · simp [hj]; simp [hj] at h; exact h
  · simp [Array.getElem?_eq_none hj] at h

/-- **Where candidates come from**, keeping which policy originates them. -/
theorem cand_from {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[])
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech pol, (name, mech) ∈ bgpOrigination r.config p ∧
      name.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol mech x = .ok (some y)) ∨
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
      exact ⟨name, mech, pol, hnm, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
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


/-- A route learned by router `i` over session `l` from best path `x0` of the sender. -/
structure Learned (N : Network) (i : Nat) (l : BgpLink) (x0 y : Route) : Prop where
  network : y.network = x0.network
  path : y.asPath.toList = AsSet.single (asn N l.sender) :: x0.asPath.toList
  generated : y.generated = x0.generated
  protocol : y.protocol = .bgp
  attrs : ∃ a, y.bgp = some a ∧ a.weight = 0 ∧ a.localPreference = 100 ∧ a.communities = {} ∧
    a.originMechanism = .learned ∧ a.receivedFrom = .ip l.session.remoteIp ∧ a.pathId = none

/-- What a router imports from what a neighbor sends, in these networks. -/
theorem learned_of {N : Network} {o : Nat} {D : Array Nat} {i : Nat} {l : BgpLink}
    (f : LinkFacts N o D i l) {ks : RouterState} {p : BgpProcess} (hp : (rt N l.sender).bgp = some p)
    {xs : Array Route} (hxs : (rt N l.sender).exports ks l.session.reverse = .ok xs)
    {x y : Route} (hx : x ∈ xs) (hy : Bgp.importRoute (rt N i).config l.session x = .ok (some y)) :
    ∃ x0 ∈ ks.bgpBest, Learned N i l x0 y ∧
      Bgp.AsPath.containsAs (#[AsSet.single (asn N l.sender)] ++ x0.asPath) (asn N i) = false := by
  obtain ⟨x0, hx0, he⟩ := (exports_iff hxs hp f.addPath f.gen f.rib f.inactive x).mp hx
  rw [exportRoute_eq f.exp] at he
  cases hpre : Bgp.preExport l.session.reverse x0 with
  | none => rw [hpre] at he; cases he
  | some pre =>
    rw [hpre] at he
    simp only [Option.map_some, Except.ok.injEq, Option.some.injEq] at he
    subst he
    obtain ⟨hp1, hp2, hp3, hp4, _⟩ := preExport_spec hpre
    have hs : l.session.reverse.isEbgp = true := f.ebgp
    obtain ⟨hq1, hq2, hq3, hq4, a, ha, hc, hw, hlp, hap⟩ :=
      postExport_spec (nh := x0.nextHopIp?) hs f.comm1 f.comm2 hp2
    rw [importRoute_eq f.ebgp f.importPolicy ha hq2] at hy
    have hlas : l.session.reverse.localAs = asn N l.sender := f.remoteAs
    have hla : l.session.localAs = asn N i := f.localAs
    split at hy
    · cases hy
    · rename_i hcont
      simp only [Except.ok.injEq, Option.some.injEq] at hy
      subst hy
      refine ⟨x0, hx0, ⟨?_, ?_, ?_, rfl, ?_⟩, ?_⟩
      · simp [imported, hq4, hp4]
      · simp only [imported, Route.asPath, Option.map_some, Option.getD_some]
        rw [hap, hp1, hlas]; simp; rfl
      · simp [imported, hq3, hp3]
      · exact ⟨_, rfl, hw, hlp, hc, rfl, rfl, by simp [Bgp.postExport] at ha; rw [← ha]⟩
      · rw [hap, hp1, hlas, hla] at hcont
        simpa using hcont


/-- A best path of a neighbor that the router does not refuse reaches it. -/
theorem learned_live {N : Network} {o : Nat} {D : Array Nat} {i : Nat} {l : BgpLink}
    (f : LinkFacts N o D i l) {ks : RouterState} {p : BgpProcess} (hp : (rt N l.sender).bgp = some p)
    {xs : Array Route} (hxs : (rt N l.sender).exports ks l.session.reverse = .ok xs)
    {x0 : Route} (hx0 : x0 ∈ ks.bgpBest) {a0 : BgpAttrs} (ha0 : x0.bgp = some a0)
    (hna : a0.communities.contains Bgp.noAdvertise = false)
    (hne : a0.communities.contains Bgp.noExport = false)
    (hnc : Bgp.AsPath.containsAs (#[AsSet.single (asn N l.sender)] ++ x0.asPath) (asn N i) = false) :
    ∃ x ∈ xs, ∃ y, Bgp.importRoute (rt N i).config l.session x = .ok (some y) ∧
      Learned N i l x0 y ∧ y.nextHop = .ip l.session.remoteIp := by
  have hs : l.session.reverse.isEbgp = true := f.ebgp
  obtain ⟨pre, hpre⟩ := preExport_some ha0 hs f.allow hna hne
  have he := exportRoute_eq (c := (rt N l.sender).config) (y := x0) f.exp
  rw [hpre] at he
  simp only [Option.map_some] at he
  have hx := (exports_iff hxs hp f.addPath f.gen f.rib f.inactive _).mpr ⟨x0, hx0, he⟩
  obtain ⟨hp1, hp2, hp3, hp4, _⟩ := preExport_spec hpre
  obtain ⟨hq1, hq2, hq3, hq4, a, ha, hc, hw, hlp, hap⟩ :=
    postExport_spec (nh := x0.nextHopIp?) hs f.comm1 f.comm2 hp2
  have hlas : l.session.reverse.localAs = asn N l.sender := f.remoteAs
  have hla : l.session.localAs = asn N i := f.localAs
  have hcont : Bgp.AsPath.containsAs a.asPath l.session.localAs = false := by
    rw [hap, hp1, hlas, hla]; exact hnc
  have him := importRoute_eq (c := (rt N i).config) f.ebgp f.importPolicy ha hq2
  simp only [hcont, Bool.false_eq_true, ite_false] at him
  refine ⟨_, hx, _, him, ?_⟩
  refine ⟨⟨?_, ?_, ?_, rfl, ?_⟩, ?_⟩
  · simp [imported, hq4, hp4]
  · simp only [imported, Route.asPath, Option.map_some, Option.getD_some]
    rw [hap, hp1, hlas]; simp; rfl
  · simp [imported, hq3, hp3]
  · exact ⟨_, rfl, hw, hlp, hc, rfl, rfl, by simp [Bgp.postExport] at ha; rw [← ha]⟩
  · rfl

end FatTree.VF
