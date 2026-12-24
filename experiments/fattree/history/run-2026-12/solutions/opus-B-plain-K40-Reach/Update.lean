import experiments.fattree.runs.trial.Core

/-!
# A router's update, and the candidates for the destination
-/

namespace FatTree.PlainReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

variable {N : Network} {P : Params}

theorem states_val (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

/-- What a router's update is made of, for a router that passes the checks. -/
theorem step_shape {v : Fin N.size} (hF : RouterFacts N P v) {Y : Fin N.size → RouterState}
    {st : RouterState} (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    ∃ p cands, N.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
        .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands ∧
      st.main = mainRib (N.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨p, hp, hmp, _⟩ := hF.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts h
  rw [hF.index, states_val] at hospf hisis hbgp hstat hgens
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, cands, hp, hmp, hc, hsel, ?_⟩
  rw [hmain]
  simp only [Router.ospfStep, hF.ospf, pure, Except.pure, Except.ok.injEq] at hospf
  subst hospf
  simp only [Router.isisStep, hF.isis, pure, Except.pure, Except.ok.injEq] at hisis
  subst hisis
  simp only [Router.activeStatics, hF.stat, Array.toList_empty, Router.collect, pure,
    Except.pure, Except.ok.injEq] at hstat
  subst hstat
  simp only [Router.generated, hF.gen, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq] at hgens
  subst hgens
  simp only [hp, exposed, hmp, Array.append_empty, Bool.not_false, ↓reduceIte]

/-- A route a router imports from a neighbor's export. -/
theorem received_moved (hF : ∀ w, RouterFacts N P w) {v : Fin N.size} {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) {k : Router} (hk : N.routers[l.sender]? = some k)
    {ks : RouterState} {xs : Array Route} (hxs : k.exports ks l.session.reverse = .ok xs)
    {x : Route} (hx : x ∈ xs) {y : Route}
    (hy : Bgp.importRoute N.routers[v].config l.session x = .ok (some y)) :
    ∃ r ∈ ks.bgpBest, ∃ attrs, r.bgp = some attrs ∧ Moved l.session r y attrs := by
  have lf := (hF v).links l hl
  have hk' : k = N.routers[l.sender]'lf.lt := by
    rw [Array.getElem?_eq_getElem lf.lt] at hk; exact (Option.some.inj hk).symm
  subst hk'
  obtain ⟨pk, hpk, _⟩ := (hF ⟨l.sender, lf.lt⟩).bgp
  obtain ⟨r, hr, pre, hpre, rfl⟩ := (mem_exports lf.exp hpk hxs).mp hx
  have heb : l.session.reverse.isEbgp = true := lf.ebgp
  obtain ⟨attrs, hattrs, hpn, hpg, hpnh, hpp, a, ha, hapath, hacomm⟩ := preExport_facts hpre heb
  obtain ⟨hen, heg, hep, henh, b, hb, hbpath, hbw, hblp, _, hbcomm⟩ :=
    postExport_facts heb hpnh hpp ha r.nextHopIp?
  obtain ⟨b', nh, hb', hloop, hnh, hyn, hyg, hyp, hynh, a', ha', ha'path, ha'w, ha'lp, ha'm, ha'rf,
    ha'c⟩ := importRoute_facts lf.imp lf.ebgp hy
  rw [hb] at hb'
  cases hb'
  have hnh' : nh = l.session.remoteIp := by
    have h1 : (Bgp.postExport l.session.reverse r.nextHopIp? pre).nextHopIp? =
        some l.session.remoteIp := by
      generalize Bgp.postExport l.session.reverse r.nextHopIp? pre = X at henh ⊢
      simp [Route.nextHopIp?, henh, Bgp.Session.reverse]
    rw [h1] at hnh; exact (Option.some.inj hnh).symm
  refine ⟨r, hr, attrs, hattrs, ⟨?_, ?_, hyp, ?_, ⟨a', ha', ?_, ?_, ?_, ha'm, ha'rf, ?_⟩, ?_⟩⟩
  · rw [hyn, hen, hpn]
  · rw [hyg, heg, hpg]
  · rw [hynh, hnh']
  · rw [ha'path, hbpath, hapath]; rfl
  · rw [ha'w, hbw]
  · rw [ha'lp, hblp]
  · intro hc; rw [ha'c]; exact hbcomm (by rw [hacomm]; exact hc)
  · rw [hbpath, hapath] at hloop; exact hloop

/-- **Where the candidates for the destination come from**: the origin's own route, or a
route a neighbor selected, moved over the session. -/
theorem cand_dst (hF : ∀ w, RouterFacts N P w) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N P w (Y w)) {v : Fin N.size} {p : BgpProcess}
    (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
      .ok cands)
    {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) :
    (v.val = P.o ∧ localOkB y = true) ∨
    (∃ l ∈ N.routers[v].bgpLinks, ∃ hl : l.sender < N.size,
      ∃ r ∈ (Y ⟨l.sender, hl⟩).bgpBest, r.network = dst ∧ ∃ attrs, r.bgp = some attrs ∧
        Good P l.sender r ∧ Moved l.session r y attrs) := by
  rcases cands_from hc hy with ⟨nm, hnm, pol, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
  · left
    have hxd : x.network = dst := by rw [← redistribute_network hred, hyd]
    rcases (hY v).2.1 x hx hxd with hb | hb
    · obtain ⟨ho, rfl⟩ := (hF v).base x hb hxd
      refine ⟨ho, ?_⟩
      have h7 := ((hF v).origin ho).2.2.2.2.2.2.1
      simp only [redistOkB, hp, List.all_eq_true] at h7
      have := h7 nm hnm
      obtain ⟨name, mech⟩ := nm
      simp only [] at hpol this hred
      simp only [hpol, hred] at this
      exact this
    · obtain ⟨_, hxb, hxg, _⟩ := (hY v).2.2 x hb hxd
      have : x.isBgpRoute = true := by simp [Route.isBgpRoute, hxb, hxg]
      rw [redistribute_bgpRoute this] at hred
      cases hred
  · rw [(hF v).ann] at ha; simp at ha
  · right
    have lf := (hF v).links l hl
    obtain ⟨r, hr, attrs, hattrs, hm⟩ := received_moved hF hl hk hxs hx himp
    rw [states_val (v := ⟨l.sender, lf.lt⟩)] at hr
    have hrd : r.network = dst := by rw [← hm.network, hyd]
    exact ⟨l, hl, lf.lt, r, hr, hrd, attrs, hattrs, (hY ⟨l.sender, lf.lt⟩).2.2 r hr hrd, hm⟩
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
    obtain ⟨p', hp', _, hagg⟩ := (hF v).bgp
    rw [hp] at hp'; cases hp'
    rw [hagg] at ha; simp at ha

/-- Every candidate for the destination is a route the router may select. -/
theorem cand_good (hF : ∀ w, RouterFacts N P w) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N P w (Y w)) {v : Fin N.size} {p : BgpProcess}
    (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
      .ok cands)
    {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) : Good P v y := by
  rcases cand_dst hF hY hp hc hy hyd with ⟨ho, hloc⟩ | ⟨l, hl, hlt, r, hr, hrd, attrs, hattrs, hg, hm⟩
  · simp only [localOkB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hloc
    obtain ⟨⟨_, hgen⟩, hb⟩ := hloc
    split at hb
    · rename_i a ha
      simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hb
      obtain ⟨⟨hpath, _⟩, hcomm⟩ := hb
      refine ⟨a, ha, hgen, hcomm, by rw [hpath]; exact valid_nil P, ?_⟩
      rw [((hF v).origin ho).1]; exact Nat.zero_le _
    · cases hb
  · have lf := (hF v).links l hl
    obtain ⟨a0, ha0, hg0, hc0, hv0, hd0⟩ := hg
    rw [hattrs] at ha0; cases ha0
    obtain ⟨a, ha, hpath, _, _, _, _, hcomm⟩ := hm.bgpAttrs
    refine ⟨a, ha, by rw [hm.generated, hg0], hcomm hc0, ?_, ?_⟩
    · rw [hpath]
      exact valid_cons hv0 (by rw [lf.asRemote]; exact hd0) (fun h => lf.asRemote0 (lf.asRemote ▸ h))
    · rw [hpath]; simp; have := lf.tri; omega

end FatTree.PlainReach
