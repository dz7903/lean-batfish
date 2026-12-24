import experiments.fattree.runs.trial.Core

/-!
# The verification conditions of the CB-graph

For one update of one router: the invariant is kept (`inv_update`), the main RIB resolves the
sessions' addresses (`conn_update`), a router that originates the destination selects a route
for it of length 0 (`origin_update`), and a router whose neighbor one hop closer to `edge0_0`
selects a short route selects one too (`link_update`).
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

variable {N : Network} (hN : networkB N = true)
include hN

/-- An update, in parts. -/
theorem update_parts (v : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st p cands, N.system.update v Y #[] = st ∧ N.routers[v].bgp = some p ∧
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main)
        (Y v).bgp cands ∧
      st.main = mainRib (N.routers[v].base ++
        (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter (!·.nonRouting)) := by
  have hf := routerFacts hN v
  obtain ⟨st, hst, hupd⟩ := update_ok N (stepCheck_of hN) v Y #[] (by simp)
  obtain ⟨p, hp, _⟩ := hf.bgp
  obtain ⟨hbgp, hmain⟩ := step_main hst hf.ospf hf.isis hf.stat hf.gen
  have hold : N.states Y N.routers[v].index = Y v := by
    rw [hf.index, states_eq Y v.isLt]
  rw [hold] at hbgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨st, p, cands, hupd, hp, hc, hres, ?_⟩
  rw [hmain, hp]

/-- The candidates for the destination. -/
theorem cand_dst {v : Fin N.size} {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w))
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands) :
    ∀ y ∈ cands, y.network = FatTree.dst → (RedistShape y ∧ distR N v = 0) ∨ Imp N Y v y := by
  have hf := routerFacts hN v
  obtain ⟨_, hp', hagg, _⟩ := hf.bgp
  rw [hp] at hp'; cases hp'
  obtain ⟨orig, recv, horig, _, hrecv, rfl⟩ := bgpCandidates_parts hc hf.ann hagg
  intro y hy hdst
  rcases Array.mem_append.mp (mem_evictSameSource hy) with hy | hy
  · obtain ⟨nm, hnm, pol, hpol, z, hz, hred⟩ := horig y (mem_localBest hy)
    exact Or.inl (orig_shape hN (hY v) hp hnm hpol hz hred hdst)
  · obtain ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ := hrecv y (Array.mem_filter.mp hy).1
    exact Or.inr (recv_imp hN hY hl hk hxs hx himp hdst)

/-- **The invariant is kept.** -/
theorem inv_update (v : Fin N.size) (Y : Fin N.size → RouterState) (hY : ∀ w, Inv N w (Y w)) :
    Inv N v (N.system.update v Y #[]) := by
  obtain ⟨st, p, cands, hupd, hp, hc, hres, hmain⟩ := update_parts hN v Y
  rw [hupd]
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).2 := by rw [← hres]
  have hkept : st.bgp = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).1 := by rw [← hres]
  refine ⟨fun b hb hdst => ?_, fun y hy hdst hnb => ?_⟩
  · rw [hbest] at hb
    rcases cand_dst hN hY hp hc b (mem_selectBgp (Or.inr hb)) hdst with ⟨h, hd⟩ | h
    · rw [hd]; exact redist_good h
    · exact h.good
  · rw [hmain] at hy
    rcases Array.mem_append.mp (mem_mainRib hy) with hy | hy
    · exact hy
    · obtain ⟨hy, hnr⟩ := Array.mem_filter.mp hy
      have hyc : y ∈ cands := by
        rcases mem_exposed hy with hy | hy
        · rw [hkept] at hy; exact mem_selectBgp (Or.inl hy)
        · rw [hbest] at hy; exact mem_selectBgp (Or.inr hy)
      rcases cand_dst hN hY hp hc y hyc hdst with ⟨⟨_, _, _, _, _, _, _, hnr'⟩, _⟩ | h
      · rw [hnr'] at hnr; cases hnr
      · rw [h.bgpRoute] at hnb; cases hnb

/-- **The main RIB resolves the sessions' addresses** after any update. -/
theorem conn_update (v : Fin N.size) (Y : Fin N.size → RouterState) :
    Q N v .conn (N.system.update v Y #[]) := by
  have hf := routerFacts hN v
  obtain ⟨st, p, cands, hupd, hp, _, _, hmain⟩ := update_parts hN v Y
  rw [hupd]
  refine ⟨fun l hl => ?_, fun c hc hdst hnb => ?_⟩
  · obtain ⟨c, hc, htop, hcov⟩ := (hf.links l hl).conn
    rw [hmain]
    have hnf : c.nonForwarding = false := by
      simp only [topB, Bool.and_eq_true, Bool.not_eq_true'] at htop; exact htop.2
    refine resolvable_mainRib (mem_mainRib_top (Array.mem_append_left _ hc) htop) hnf
      (len := c.network.len) c.network.len.isLt ?_
    simp only [coversB, beq_iff_eq] at hcov
    exact hcov
  · obtain ⟨_, hp', _, _, hbase⟩ := hf.bgp
    rw [hmain]
    exact mem_mainRib_top (Array.mem_append_left _ hc) (hbase c hc hdst hnb).1

omit hN in
theorem prefCmp_redist {c s : Route} {ac as : BgpAttrs} (hcb : c.bgp = some ac)
    (hsb : s.bgp = some as) (hcw : ac.weight = 0) (hsw : as.weight = 32768) :
    Bgp.prefCmp c s = -1 ∧ Bgp.prefCmp s c = 1 := by
  constructor <;> simp [Bgp.prefCmp, hcb, hsb, hcw, hsw, Bgp.cmpHigher]

omit hN in
theorem prefCmp_imp {c s : Route} {ac as : BgpAttrs} (hcb : c.bgp = some ac)
    (hsb : s.bgp = some as) (hcw : ac.weight = 0) (hsw : as.weight = 0)
    (hcl : ac.localPreference = 100) (hsl : as.localPreference = 100)
    (hcp : c.protocol = .bgp) (hsp : s.protocol = .bgp)
    (hlen : as.asPath.length < ac.asPath.length) :
    Bgp.prefCmp c s = -1 ∧ Bgp.prefCmp s c = 1 := by
  have h1 : ¬ ac.asPath.length < as.asPath.length := by omega
  constructor <;> simp [Bgp.prefCmp, hcb, hsb, hcw, hsw, hcl, hsl, hcp, hsp, Bgp.cmpHigher,
    Bgp.cmpLower, Bgp.aggregatePreference, hlen, h1]

omit hN in
theorem good_length {d : Nat} {y : Route} (h : Good d y) :
    ∃ a, y.bgp = some a ∧ a.asPath.length = y.asPath.size := by
  obtain ⟨a, hb, _, _, _, hconf, _⟩ := h
  exact ⟨a, hb, by rw [length_eq_size hconf]; simp [Route.asPath, hb]⟩

/-- **Selection**: when a candidate for the destination is short enough, every best path for
the destination is, and there is one. -/
theorem select_reach {v : Fin N.size} {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w))
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands) {main : Rib} {old : Array Route}
    (hs : ∃ s ∈ cands, s.network = FatTree.dst ∧ s.asPath.size ≤ distR N v) :
    (∀ b ∈ (selectBgp (Bgp.ribSettings p) main old cands).2, b.network = FatTree.dst →
      b.asPath.size ≤ distR N v) ∧
    ∃ b ∈ (selectBgp (Bgp.ribSettings p) main old cands).2, b.network = FatTree.dst := by
  have hf := routerFacts hN v
  obtain ⟨_, hp', _, htb, _⟩ := hf.bgp
  rw [hp] at hp'; cases hp'
  obtain ⟨s, hs, hsn, hss⟩ := hs
  refine ⟨selectBgp_dominant (S := fun x => x.asPath.size ≤ distR N v) ⟨s, hs, hsn, hss⟩ ?_, ?_⟩
  · intro c hc' hcn hcS s hs' hsn' hsS igp arr
    have hloc : ∀ a b : Route, ¬ ((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
        (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
        (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal) = true := by
      intro a b; simp [htb]
    rcases cand_dst hN hY hp hc c hc' hcn with ⟨⟨_, _, hcp, _⟩, _⟩ | hci
    · exfalso; apply hcS; simp [Route.asPath, *]
    obtain ⟨ac, hcb, hcw, hcl⟩ := hci.pref
    obtain ⟨ac', hcb', hclen⟩ := good_length hci.good
    rw [hcb] at hcb'; cases hcb'
    have key : Bgp.prefCmp c s = -1 ∧ Bgp.prefCmp s c = 1 := by
      rcases cand_dst hN hY hp hc s hs' hsn' with ⟨⟨as, hsb, _, hsw, _⟩, _⟩ | hsi
      · exact prefCmp_redist hcb hsb hcw hsw
      · obtain ⟨as, hsb, hsw, hsl⟩ := hsi.pref
        obtain ⟨as', hsb', hslen⟩ := good_length hsi.good
        rw [hsb] at hsb'; cases hsb'
        refine prefCmp_imp hcb hsb hcw hsw hcl hsl hci.proto hsi.proto ?_
        omega
    refine ⟨?_, ?_⟩
    · rw [Bgp.comparePreference_eq_prefCmp _ igp arr c s (hloc c s) (by omega)]; omega
    · rw [Bgp.comparePreference_eq_prefCmp _ igp arr s c (hloc s c) (by omega)]; omega
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := main)
      (old := old) hs
    exact ⟨b, hb, hbn.trans hsn⟩

/-- **The CB-root of the destination**: a router that originates the destination, once its main
RIB has the destination's connected route, selects a route for it of length 0. -/
theorem origin_update (v : Fin N.size) (Y : Fin N.size → RouterState) (hY : ∀ w, Inv N w (Y w))
    (hown : Q N v .conn (Y v))
    (hx0 : ∃ x0 ∈ N.routers[v].base, x0.network = FatTree.dst ∧ x0.isBgpRoute = false ∧
      ∃ p, N.routers[v].bgp = some p ∧ redistSomeB N.routers[v].config p x0 = true) :
    Q N v .reach (N.system.update v Y #[]) := by
  have hf := routerFacts hN v
  obtain ⟨st, p, cands, hupd, hp, hc, hres, _⟩ := update_parts hN v Y
  rw [hupd]
  obtain ⟨x0, hx0b, hx0n, hx0nb, p', hp', hsome⟩ := hx0
  rw [hp] at hp'; cases hp'
  obtain ⟨_, hp'', hagg, _⟩ := hf.bgp
  rw [hp] at hp''; cases hp''
  obtain ⟨orig, recv, horig, hmem, _, hcands⟩ := bgpCandidates_parts hc hf.ann hagg
  have hx0m := hown.2 x0 hx0b hx0n hx0nb
  obtain ⟨nm, hnm, pol, hpol, y0, hy0⟩ : ∃ nm ∈ policiesOf N.routers[v].config p, ∃ pol,
      nm.1.bind N.routers[v].config.routingPolicies.find? = some pol ∧ ∃ y0,
      Bgp.redistribute N.routers[v].config p pol nm.2 x0 = .ok (some y0) := by
    unfold redistSomeB at hsome
    rw [List.any_eq_true] at hsome
    obtain ⟨⟨name, mech⟩, hnm, h⟩ := hsome
    simp only [] at h
    split at h
    · cases h
    · rename_i pol hpol
      split at h
      · rename_i y0 hy0
        exact ⟨(name, mech), hnm, pol, hpol, y0, hy0⟩
      · cases h
  have hy0o := hmem nm hnm pol hpol x0 hx0m y0 hy0
  obtain ⟨y1, hy1, hy1n⟩ := localBest_nonempty (p := p) hy0o
  have hy1d : y1.network = FatTree.dst := by rw [hy1n, redistribute_network hy0, hx0n]
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source (Array.mem_append_left _ hy1)
  rw [← hcands] at hy
  have hyn : y.network = FatTree.dst := by
    have := congrArg (·.1) hyk; simp only [sourceKey] at this; rw [this, hy1d]
  obtain ⟨nm1, hnm1, pol1, hpol1, z1, hz1, hred1⟩ := horig y1 (mem_localBest hy1)
  obtain ⟨⟨a1, hb1, _, _, hrf1, _⟩, _⟩ := orig_shape hN (hY v) hp hnm1 hpol1 hz1 hred1 hy1d
  have hys : y.asPath.size ≤ distR N v := by
    rcases cand_dst hN hY hp hc y hy hyn with ⟨⟨a, hb, hpath, _⟩, _⟩ | hyi
    · simp [Route.asPath, hb, hpath]
    · exfalso
      obtain ⟨l, _, hrf, _⟩ := hyi.link
      have := congrArg (·.2.1) hyk
      simp only [sourceKey] at this
      rw [hrf, hb1] at this
      simp [hrf1] at this
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).2 := by rw [← hres]
  simp only [Q]
  rw [hbest]
  exact select_reach hN hY hp hc ⟨y, hy, hyn, hys⟩

/-- **The CB-edge**: over a session from a neighbor one hop closer to `edge0_0`, once the
neighbor's best paths for the destination are short, and the router's main RIB resolves its
sessions' addresses, the router's best paths for the destination are short too. -/
theorem link_update (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (hlt : l.sender < N.size) (hd : distR N l.sender + 1 = distR N v)
    (Y : Fin N.size → RouterState) (hY : ∀ w, Inv N w (Y w))
    (hsrc : Q N ⟨l.sender, hlt⟩ .reach (Y ⟨l.sender, hlt⟩)) (hown : Q N v .conn (Y v)) :
    Q N v .reach (N.system.update v Y #[]) := by
  have hf := routerFacts hN v
  have hlf := hf.links l hl
  obtain ⟨st, p, cands, hupd, hp, hc, hres, _⟩ := update_parts hN v Y
  rw [hupd]
  obtain ⟨k, hk, _, ⟨pk, hpk⟩, pol, hpol, hshape⟩ := hlf.sender
  -- The neighbor's best path and its export.
  obtain ⟨hsrc1, b, hb, hbn⟩ := hsrc
  have hbs := hsrc1 b hb hbn
  obtain ⟨attrs0, hb0, hc0, _, hw0⟩ := (hY ⟨l.sender, hlt⟩).1 b hb hbn
  obtain ⟨e, he, hE⟩ := exportRoute_plain (by rw [← hlf.ebgp]; rfl) hlf.mode hlf.sc hlf.sx hpol
    hshape hb0 hc0
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hb' : b ∈ (N.states Y l.sender).bgpBest := by rw [states_eq Y hlt]; exact hb
  have hex := exports_mem' hxs hpk hlf.noAdd hlf.inact hb' he
  -- Its import.
  obtain ⟨a, ha, hasp, _, _, _⟩ := hE.attrs
  have hsize0 : attrs0.asPath.size ≤ distR N l.sender := by
    simpa [Route.asPath, hb0] using hbs
  have hra : l.session.reverse.localAs = asOfR N l.sender := hlf.remoteAs
  have hcon : Bgp.AsPath.containsAs a.asPath l.session.localAs = false := by
    rw [hasp, hra, hlf.localAs]
    refine containsAs_cons ?_ (not_contains_of_walk hw0 ?_)
    · intro h
      have : distR N l.sender = distR N v := by simp only [distR, h]
      omega
    · show attrs0.asPath.size ≤ distR N v
      omega
  have himp := importRoute_plain (c := N.routers[v].config) hlf.ebgp hlf.noImport ha hE.nextHop
  rw [hcon] at himp
  simp only [Bool.false_eq_true, ↓reduceIte] at himp
  have hres' : resolvedIn (Rib.ofRoutes (Y v).main)
      (importedRoute l.session l.session.reverse.localIp e a) = true := by
    simp only [resolvedIn, importedRoute]
    exact hown.1 l hl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e hex _ himp hres'
  have hyn : y.network = FatTree.dst := by
    have := congrArg (·.1) hyk
    simp only [sourceKey, importedRoute] at this
    rw [this, hE.network, hbn]
  have hys : y.asPath.size ≤ distR N v := by
    rcases cand_dst hN hY hp hc y hy hyn with ⟨⟨ay, hby, hpath, _⟩, _⟩ | hyi
    · simp [Route.asPath, hby, hpath]
    · obtain ⟨l', hl', hrf, r0, hr0, hr0n, hsz⟩ := hyi.link
      have := congrArg (·.2.1) hyk
      simp only [sourceKey, importedRoute] at this
      rw [hrf] at this
      simp at this
      have hsame := hlf.uniq l' hl' this
      rw [hsame, states_eq Y hlt] at hr0
      have h2 : r0.asPath.size ≤ distR N l.sender := hsrc1 r0 hr0 hr0n
      omega
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).2 := by rw [← hres]
  simp only [Q]
  rw [hbest]
  exact select_reach hN hY hp hc ⟨y, hy, hyn, hys⟩

end FatTree.Plain.K20.Proof
