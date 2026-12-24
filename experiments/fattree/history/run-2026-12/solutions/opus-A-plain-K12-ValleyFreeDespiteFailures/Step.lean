import experiments.fattree.runs.trial.Walks

/-!
# One router's update

What the BGP candidates of an update are, and the invariant `Inv` that every update keeps.
-/

namespace LeanBatfish.Model

open Reasoning Policy

theorem preExport_some {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    ∃ attrs b, r.bgp = some attrs ∧ pre.bgp = some b ∧ b.asPath = attrs.asPath ∧
      b.communities = attrs.communities ∧ pre.nextHop = .discard ∧ pre.network = r.network ∧
      pre.protocol = (if s.isEbgp then .bgp else .ibgp) ∧ pre.nonRouting = false := by
  unfold Bgp.preExport at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨attrs, hattrs, _, _, _, _, _, _, _, _, _, _, cl, _, hpre⟩ := h
  subst hpre
  exact ⟨attrs, _, hattrs, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem preExport_isSome {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} (hb : r.bgp = some attrs)
    (hc : attrs.communities = {}) (he : s.isEbgp = true)
    (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always) :
    ∃ pre, Bgp.preExport s r = some pre := by
  unfold Bgp.preExport
  simp [hb, hc, he, hm, Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList, CommunitySet.contains,
    guard, failure]

end LeanBatfish.Model

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model Reasoning Policy

theorem simpleExport_of {c : Configuration} {s : Bgp.Session} (h : exportShape c s = true) :
    SimpleExport c s := by
  unfold exportShape at h
  split at h
  · rename_i P hP
    split at h
    · rename_i n ts fs hst
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h1
      · rename_i hts hfs
        split at h2
        · rename_i Q hQ
          split at h2
          · rename_i hQs
            refine ⟨P, Q, n, hP, ?_, hQ, ?_⟩
            · have : P.statements = ⟨P.statements.toList⟩ := rfl
              rw [this, hst]
              have h3 : ts = ⟨ts.toList⟩ := rfl
              have h4 : fs = ⟨fs.toList⟩ := rfl
              rw [h3, h4, hts, hfs]
            · have : Q.statements = ⟨Q.statements.toList⟩ := rfl
              rw [this, hQs]
          · cases h2
        · cases h2
      · cases h1
    · cases h
  · cases h

/-- What a router sends over the session of link `l` (seen from the receiver `i`), imported by
`i`: a route of the sender's best paths, with the sender's AS prepended, no communities, and the
attributes of a learned route. -/
structure Learned (i : Nat) (l : BgpLink) (r' y : Route) : Prop where
  net : y.network = r'.network
  attrs : ∃ attrs b, r'.bgp = some attrs ∧ y.bgp = some b ∧
    b.asPath = #[AsSet.single (asn l.sender)] ++ attrs.asPath ∧ b.communities = {} ∧
    b.weight = 0 ∧ b.localPreference = 100 ∧ b.originMechanism = .learned ∧
    b.receivedFrom = .ip l.session.remoteIp ∧ b.pathId = none ∧
    Bgp.AsPath.containsAs b.asPath (asn i) = false
  proto : y.protocol = .bgp
  nonRouting : y.nonRouting = false
  nextHop : y.nextHop = .ip l.session.remoteIp

theorem learned_of {i : Nat} {l : BgpLink} (hl : l ∈ links i) {ks : RouterState} {xs : Array Route}
    (hxs : (R l.sender).exports ks l.session.reverse = .ok xs) {x y : Route} (hx : x ∈ xs)
    (hy : Bgp.importRoute (R i).config l.session x = .ok (some y)) :
    ∃ r' ∈ ks.bgpBest, Learned i l r' y := by
  have f := linkFacts hl
  have g := routerFacts f.lt
  obtain ⟨r', hr', hex⟩ := exports_from hxs g.exp f.addp (by simpa using f.gen) hx
  refine ⟨r', hr', ?_⟩
  rw [exportRoute_simple (simpleExport_of f.shape)] at hex
  cases hpre : Bgp.preExport l.session.reverse r' with
  | none => rw [hpre] at hex; cases hex
  | some pre =>
    rw [hpre] at hex
    simp only [Except.ok.injEq, Option.some.injEq] at hex
    subst hex
    obtain ⟨attrs, b, hattrs, hpb, hpa, hpc, hpn, hpnet, hpp, hpnr⟩ := preExport_some hpre
    obtain ⟨xa, nhip, hxa, hcont, hnh, rfl⟩ := importRoute_none f.imp hy
    have hrev : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using f.ebgp
    simp [Bgp.postExport, hpn, Route.nextHopIp?, hrev, hpb] at hxa hnh
    subst hxa hnh
    have hloc : l.session.reverse.localAs = asn l.sender := by
      simpa [Bgp.Session.reverse] using f.remoteAs
    have hlocal : l.session.localAs = asn i := f.localAs
    refine ⟨?_, ⟨attrs, _, hattrs, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩, ?_, ?_, ?_⟩
    · simp [Bgp.postExport, hpnet]
    · simp [hloc, hpa]
    · simp [f.sendC, f.sendE, Bgp.dropNonTransitive, CommunitySet.filter]
    · rw [← hlocal]; exact hcont
    · simp [f.ebgp]
    · simp [Bgp.postExport, hpnr]
    · simp [Bgp.Session.reverse]

/-- The candidates `bgpCandidates_from` describes, with the policy of a redistributed route. -/
theorem bgpCandidates_from' {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech pol, (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]) ∧
      name.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol mech x = .ok (some y)) ∨
    (∃ a ∈ r.announcements, Bgp.announcementRoute r.config p a = .ok (some y)) ∨
    (∃ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ∃ xs,
      k.exports (X l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
        Bgp.importRoute r.config l.session x = .ok (some y)) ∨
    (∃ a ∈ input, ∃ e, r.externalPeers.find? (·.1 == a.1) = some e ∧
      Bgp.importRoute r.config e.2 a.2 = .ok (some y)) ∨
    (∃ ys, Bgp.aggregateRoutes r.config p
      (if r.config.generateBgpAggregatesFromMainRib then old.main
        else exposed (Bgp.ribSettings p) old.bgp old.bgpBest) oldMain = .ok ys ∧ y ∈ ys) := by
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
    · obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy
      exact Or.inr (Or.inl ⟨a, Array.mem_toList_iff.mp ha, mem_ret_toArray hzs hy⟩)
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      split at hzs
      · rename_i k hk
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact Or.inr (Or.inr (Or.inl ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx,
          mem_ret_toArray hws hy⟩))
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · obtain ⟨⟨ip, x⟩, ha, zs, hzs, hy⟩ := mem_collect hextl hy
      simp only [] at hzs
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · rename_i ip' s he'
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(ip, x), Array.mem_toList_iff.mp ha, (ip', s), he',
          mem_ret_toArray hzs hy⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨aggs, haggs, hy⟩)))

/-! ## The parts of an update -/

theorem states_eq (Y : Fin network.size → RouterState) {k : Nat} (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

theorem getFin (N : Network) (i : Fin N.size) : N.routers[i] = N.routers[i.val]! := by
  simp [getElem!_pos, i.isLt]

theorem fin_lt (i : Fin network.size) : i.val < nR := by
  have h := i.isLt
  simp only [nR]
  exact h

theorem lt_size {k : Nat} (h : k < nR) : k < network.size := by
  rw [size_eq]; rw [nR_eq] at h; exact h

structure Parts (i : Fin network.size) (Y : Fin network.size → RouterState) (st : RouterState) : Prop where
  upd : network.system.update i Y #[] = st
  cands : ∃ p cands, (R i).bgp = some p ∧
    (R i).bgpCandidates network.routers p (network.states Y) (Y i) (Rib.ofRoutes (Y i).main) #[] =
      .ok cands ∧
    (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands
  main : ∃ others, st.main = mainRib ((R i).base ++ others)

theorem parts (i : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, Parts i Y st := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok i Y #[] (by simp)
  rw [getFin] at hst
  change (R i.val).step _ _ _ = _ at hst
  have g := routerFacts (fin_lt i)
  obtain ⟨_, _, _, _, _, _, hb, _, _, _, _, hmain⟩ := step_parts hst
  have hold : network.states Y (R i.val).index = Y i := by
    rw [g.index, states_eq Y i.isLt]
  rw [hold] at hb
  obtain ⟨p, hp, _⟩ := g.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hb
  refine ⟨st, hupd, ⟨p, cands, hp, hc, hsel⟩, ?_⟩
  rw [hmain]
  simp only [Array.append_assoc]
  exact ⟨_, rfl⟩

/-- A candidate for the destination is `edge0_0`'s own route, or learned from a neighbor. -/
theorem cand_cases (i : Fin network.size) (Y : Fin network.size → RouterState) {p : BgpProcess}
    {cands : Array Route} (hp : (R i).bgp = some p)
    (hc : (R i).bgpCandidates network.routers p (network.states Y) (Y i) (Rib.ofRoutes (Y i).main) #[] =
      .ok cands) {y : Route} (hy : y ∈ cands) (hyd : y.network = FatTree.dst) :
    (i.val = o ∧ ∃ b, y.bgp = some b ∧ b.asPath = #[] ∧ b.communities = {} ∧ b.receivedFrom = .self) ∨
    (∃ l ∈ links i, ∃ hl : l.sender < network.size, ∃ r' ∈ (Y ⟨l.sender, hl⟩).bgpBest,
      Learned i l r' y) := by
  have g := routerFacts (fin_lt i)
  obtain ⟨p', hp', hagg, _, _, hind, hnod⟩ := g.bgp
  rw [hp] at hp'; cases hp'
  rcases bgpCandidates_from' hc hy with ⟨name, mech, pol, hnm, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
  · left
    rw [g.exp] at hnm
    simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨nm, hnm', hfind⟩ := Option.bind_eq_some_iff.mp hpol
      have hst := Configuration.keepsAttr_find g.keeps hfind
      obtain ⟨h1, h3⟩ := redistribute_attr hred g.keeps hst
      by_cases hio : i.val = o
      · exact ⟨hio, h1⟩
      · exfalso
        have hn := hnod hio
        simp only [noDstRedist, hpol] at hn
        simp only [Bool.and_eq_true] at hn
        obtain ⟨hsafe, hacc⟩ := hn
        have hb := redistribute_bound hred hsafe
        revert hacc hb
        cases (accCall (R i).config policyFuel pol).accepted with
        | none => simp
        | some rs =>
          intro hacc hb
          obtain ⟨r, hr, hm⟩ := hb
          simp only [List.all_eq_true, Bool.not_eq_true'] at hacc
          have := hacc r hr
          rw [← h3, hyd] at hm
          rw [hm] at this; cases this
    · rw [hind] at hpol; simp at hpol
  · rw [g.ann] at ha; simp at ha
  · right
    have hl' : l ∈ links i := by rw [links]; exact hl
    have f := linkFacts hl'
    have hls := lt_size f.lt
    have hk' : k = R l.sender := by
      simp [R, getElem!_def, hk]
    rw [hk'] at hxs
    rw [states_eq Y hls] at hxs
    obtain ⟨r', hr', hlearn⟩ := learned_of hl' hxs hx himp
    exact ⟨l, hl', hls, r', hr', hlearn⟩
  · simp at ha
  · exfalso
    obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
    rw [hagg] at ha; simp at ha

/-! ## The invariant -/

/-- Every route for the destination among a router's best paths has an AS path that is a walk
to `edge0_0` (empty at `edge0_0`) and no communities. -/
def Inv (i : Nat) (x : RouterState) : Prop :=
  ∀ r ∈ x.bgpBest, r.network = FatTree.dst → ∃ b, r.bgp = some b ∧ Walk i b.asPath.toList ∧
    b.communities = {} ∧ (i = o → b.asPath = #[])

theorem inv_empty (i : Nat) : Inv i {} := by
  intro r hr; simp at hr

theorem containsAs_eq (p : AsPath) (a : Nat) :
    Bgp.AsPath.containsAs p a = p.toList.any (Bgp.AsSet.contains · a) := by
  simp [Bgp.AsPath.containsAs]

/-- A learned candidate whose sender keeps `Inv` has a walk as AS path, and is not at
`edge0_0`. -/
theorem learned_walk {i : Fin network.size} {l : BgpLink} (hl : l ∈ links i) {r' y : Route}
    (hr' : r'.network = FatTree.dst → ∃ b, r'.bgp = some b ∧ Walk l.sender b.asPath.toList ∧
      b.communities = {} ∧ (l.sender = o → b.asPath = #[]))
    (hlearn : Learned i l r' y) (hyd : y.network = FatTree.dst) :
    ∃ b attrs, y.bgp = some b ∧ r'.bgp = some attrs ∧ Walk i b.asPath.toList ∧
      Walk l.sender attrs.asPath.toList ∧ b.communities = {} ∧ i.val ≠ o ∧
      b.asPath = #[AsSet.single (asn l.sender)] ++ attrs.asPath := by
  obtain ⟨attrs, b, hattrs, hb, hpath, hcomm, _, _, _, _, _, hcont⟩ := hlearn.attrs
  obtain ⟨b', hb', hw, _, _⟩ := hr' (by rw [← hlearn.net, hyd])
  rw [hattrs] at hb'; cases hb'
  have hwi : Walk i b.asPath.toList := by
    rw [hpath]
    simp only [Array.toList_append, List.cons_append, List.nil_append]
    exact ⟨l, hl, rfl, hw⟩
  refine ⟨b, attrs, hb, hattrs, hwi, hw, hcomm, ?_, hpath⟩
  intro hio
  rw [containsAs_eq, hpath, hio] at hcont
  simp only [Array.toList_append, List.any_append, Bool.or_eq_false_iff] at hcont
  by_cases hj : l.sender = o
  · simp [hj, Bgp.AsSet.contains, AsSet.single] at hcont
  · rw [walk_contains_o _ _ hw hj] at hcont
    simp at hcont

theorem inv_step (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k (Y k)) : Inv i (network.system.update i Y #[]) := by
  obtain ⟨st, hP⟩ := parts i Y
  rw [hP.upd]
  obtain ⟨p, cands, hp, hc, hsel⟩ := hP.cands
  intro r hr hrd
  have hrc : r ∈ cands := mem_selectBgp (Or.inr (by rw [← hsel]; exact hr))
  rcases cand_cases i Y hp hc hrc hrd with ⟨hio, b, hb, hp', hc', _⟩ | ⟨l, hl, hls, r', hr', hlearn⟩
  · refine ⟨b, hb, ?_, hc', fun _ => hp'⟩
    rw [hp']; exact hio
  · obtain ⟨b, attrs, hb, _, hw, _, hcomm, hio, _⟩ :=
      learned_walk hl (hY ⟨l.sender, hls⟩ r' hr') hlearn hrd
    exact ⟨b, hb, hw, hcomm, fun h => absurd h hio⟩

end FatTree.Plain.K12.Sol
