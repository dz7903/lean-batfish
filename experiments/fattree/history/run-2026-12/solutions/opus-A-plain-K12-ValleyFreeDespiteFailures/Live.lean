import experiments.fattree.runs.trial.Step

/-!
# Updates that make progress

`P i x`: router `i` keeps its connected routes in its main RIB, selects a route for the
destination, and every route it selects for it has an AS path of length `dist i`. An update of
`edge0_0` gives `P`; an update of a router that reads a neighbor one step closer in state `P`
gives `P`.
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model Reasoning Policy

def BaseIn (i : Nat) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ (R i).base, baseZero (R i) c = true → c ∈ mainRib rs

def P (i : Nat) (x : RouterState) : Prop :=
  BaseIn i x ∧ (∃ r ∈ x.bgpBest, r.network = FatTree.dst) ∧
    ∀ r ∈ x.bgpBest, r.network = FatTree.dst → r.asPath.length = dist i

theorem base_of_parts {i : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    (hP : Parts i Y st) : BaseIn i st := by
  obtain ⟨others, hm⟩ := hP.main
  refine ⟨_, hm, fun c hc hz => ?_⟩
  simp only [baseZero, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hz
  exact mem_mainRib_zero (Array.mem_append_left _ hc) hz.1.1.1 hz.1.1.2 hz.1.2

theorem base_step (i : Fin network.size) (Y : Fin network.size → RouterState) :
    BaseIn i (network.system.update i Y #[]) := by
  obtain ⟨st, hP⟩ := parts i Y
  rw [hP.upd]
  exact base_of_parts hP

theorem resolvable_of {i : Nat} {x : RouterState} {ip : Ip} (hB : BaseIn i x)
    (hcov : coversB (R i) ip = true) : Bgp.resolvable (Rib.ofRoutes x.main) ip = true := by
  obtain ⟨rs, hm, hin⟩ := hB
  simp only [coversB, Array.any_eq_true', List.any_eq_true, List.mem_range, Bool.and_eq_true] at hcov
  obtain ⟨c, hc, hz, len, hlen, hnet⟩ := hcov
  have hlen' : len < 33 := hlen
  simp only [hlen', dite_true, beq_iff_eq] at hnet
  have hz' := hz
  simp only [baseZero, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hz'
  rw [hm]
  exact resolvable_mainRib (hin c hc hz) hz'.2 hlen' hnet

theorem asPath_of {r : Route} {b : BgpAttrs} (h : r.bgp = some b) : r.asPath = b.asPath := by
  simp [Route.asPath, h]

theorem dist_o : dist o = 0 := ((routerFacts (i := o) (by rw [nR_eq]; decide)).orig rfl).2

theorem ne_o_of_dist {i : Nat} (h : dist i ≠ 0) : i ≠ o := by
  intro he; subst he; exact h dist_o

/-- Learned candidates at a router other than `edge0_0` have the default weight and local
preference, and at least `dist i` ASes. -/
theorem cand_learned (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k (Y k)) {p : BgpProcess} {cands : Array Route}
    (hp : (R i).bgp = some p)
    (hc : (R i).bgpCandidates network.routers p (network.states Y) (Y i) (Rib.ofRoutes (Y i).main) #[] =
      .ok cands) (hio : i.val ≠ o) {y : Route} (hy : y ∈ cands) (hyd : y.network = FatTree.dst) :
    ∃ b, y.bgp = some b ∧ b.weight = 0 ∧ b.localPreference = 100 ∧ y.protocol = .bgp ∧
      b.originMechanism = .learned ∧ dist i ≤ b.asPath.length ∧
      ∃ l ∈ links i, ∃ hls : l.sender < network.size, b.receivedFrom = .ip l.session.remoteIp ∧
        ∃ r' ∈ (Y ⟨l.sender, hls⟩).bgpBest, ∃ attrs, r'.network = FatTree.dst ∧
          r'.bgp = some attrs ∧ b.asPath = #[AsSet.single (asn l.sender)] ++ attrs.asPath := by
  rcases cand_cases i Y hp hc hy hyd with ⟨hio', _⟩ | ⟨l, hl, hls, r', hr', hlearn⟩
  · exact absurd hio' hio
  · obtain ⟨b, attrs, hb, hattrs, hw, _, _, _, hpath⟩ :=
      learned_walk hl (hY ⟨l.sender, hls⟩ r' hr') hlearn hyd
    obtain ⟨attrs', b', hattrs', hb', _, _, hw0, hlp, hmech, hrf, _, _⟩ := hlearn.attrs
    rw [hb] at hb'; cases hb'
    rw [hattrs] at hattrs'; cases hattrs'
    refine ⟨b, hb, hw0, hlp, hlearn.proto, hmech, ?_, l, hl, hls, hrf, r', hr', attrs, ?_, hattrs, hpath⟩
    · have := walk_len _ _ hw
      rw [length_of_walk hw]; exact this
    · rw [← hlearn.net, hyd]

theorem recv_step (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k (Y k)) {l : BgpLink} (hl : l ∈ links i)
    (hls : l.sender < network.size) (hd : dist i = dist l.sender + 1) (hB : BaseIn i (Y i))
    (hPj : P l.sender (Y ⟨l.sender, hls⟩)) : P i (network.system.update i Y #[]) := by
  obtain ⟨st, hP⟩ := parts i Y
  rw [hP.upd]
  obtain ⟨p, cands, hp, hc, hsel⟩ := hP.cands
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
    rw [← hsel]
  have hio : i.val ≠ o := ne_o_of_dist (by omega)
  have f := linkFacts hl
  have gj := routerFacts f.lt
  -- The route the neighbor sends.
  obtain ⟨r', hr', hr'd⟩ := hPj.2.1
  have hr'len := hPj.2.2 r' hr' hr'd
  obtain ⟨b', hb', hw0, hcomm', _⟩ := hY ⟨l.sender, hls⟩ r' hr' hr'd
  have hw' : Walk l.sender b'.asPath.toList := hw0
  have hrev : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using f.ebgp
  obtain ⟨pre, hpre⟩ := preExport_isSome hb' hcomm' hrev f.mode
  have hex := exportRoute_simple (simpleExport_of f.shape) r'
  rw [hpre] at hex
  have hli : l ∈ (R i).bgpLinks := hl
  have hk : network.routers[l.sender]? = some (R l.sender) := by
    simp [R, getElem!_def, hls]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hli hk
  obtain ⟨pj, hpj, _⟩ := gj.bgp
  have hxs' := hxs
  rw [states_eq Y hls] at hxs'
  have he := exports_mem' hxs' hpj f.addp f.adv hr' hex
  obtain ⟨attrs, bpre, hattrs, hbpre, hpa, _, hpn, hpnet, _, _⟩ := preExport_some hpre
  rw [hb'] at hattrs; cases hattrs
  generalize he_def : Bgp.postExport l.session.reverse r'.nextHopIp? pre = e at hex he
  have heb : e.bgp = some { bpre with
      asPath := #[AsSet.single l.session.reverse.localAs] ++ bpre.asPath, weight := 0,
      communities := {}, localPreference := 100, pathId := none } := by
    rw [← he_def]
    simp [Bgp.postExport, hbpre, hrev, f.sendC, f.sendE, Bgp.dropNonTransitive,
      CommunitySet.filter, BgpAttrs.defaultLocalPreference]
  have hnh : e.nextHopIp? = some l.session.remoteIp := by
    rw [← he_def]
    simp [Bgp.postExport, hpn, Route.nextHopIp?, hrev, Bgp.Session.reverse, f.ebgp]
  have hloc : l.session.reverse.localAs = asn l.sender := by
    simpa [Bgp.Session.reverse] using f.remoteAs
  have hlenj : b'.asPath.toList.length = dist l.sender := by
    rw [← length_of_walk hw', ← asPath_of hb']; exact hr'len
  have hcont : Bgp.AsPath.containsAs
      (#[AsSet.single l.session.reverse.localAs] ++ bpre.asPath) l.session.localAs = false := by
    rw [containsAs_eq, hloc, f.localAs, hpa]
    simp only [Array.toList_append, List.any_append, Bool.or_eq_false_iff]
    refine ⟨?_, walk_not_contains hw' hlenj (fin_lt i) (by omega)⟩
    have hne : asn i.val ≠ asn l.sender := fun h => f.ne (asn_inj f.lt (fin_lt i) h.symm)
    simp [Bgp.AsSet.contains, AsSet.single, hne]
  obtain ⟨z, hz, hznh, hzp, hznet, hzrf, _⟩ := importRoute_eq' (c := (R i).config) f.imp heb hcont hnh
  have hres : resolvedIn (Rib.ofRoutes (Y i).main) z = true := by
    simp only [resolvedIn, hznh]
    simp [resolvable_of hB f.covers, f.ebgp, hzp]
  obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hc).2 l hli (R l.sender) hk xs hxs e he z hz hres
  have hyd : y.network = FatTree.dst := by
    have := congrArg (·.1) hkey
    simp only [sourceKey] at this
    rw [this, hznet, ← he_def]
    simp [Bgp.postExport, hpnet, hr'd]
  -- That candidate has `dist i` ASes.
  obtain ⟨by', hby, _, _, _, _, _, l', hl', hls', hrf, r'', hr'', attrs'', hr''d, hattrs'', hpath''⟩ :=
    cand_learned i Y hY hp hc hio hy hyd
  have hsame : l'.sender = l.sender := by
    have := congrArg (·.2.1) hkey
    simp only [sourceKey, hby, hzrf, Option.map_some] at this
    rw [hrf] at this
    simp only [Option.some.injEq, ReceivedFrom.ip.injEq] at this
    exact f.uniq l' hl' this
  have hylen : by'.asPath.length = dist i := by
    have hfin : (⟨l'.sender, hls'⟩ : Fin network.size) = ⟨l.sender, hls⟩ := Fin.ext hsame
    rw [hfin] at hr''
    have := hPj.2.2 r'' hr'' hr''d
    rw [asPath_of hattrs''] at this
    rw [hpath'', length_cons_single, this, hd]
  -- Dominance.
  let S : Route → Prop := fun x => ∃ b, x.bgp = some b ∧ b.asPath.length = dist i
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y i).main)
    (old := (Y i).bgp) (cands := cands) (p := FatTree.dst) (S := S) ⟨y, hy, hyd, by', hby, hylen⟩
    (by
      intro c hcm hcd hcS s hsm hsd hsS igp arr
      obtain ⟨bc, hbc, hwc, hlc, hpc, hmc, hgec, _⟩ := cand_learned i Y hY hp hc hio hcm hcd
      obtain ⟨bs, hbs, hws, hls', hps, hms, _, _⟩ := cand_learned i Y hY hp hc hio hsm hsd
      obtain ⟨bs', hbs', hlens⟩ := hsS
      rw [hbs] at hbs'; cases hbs'
      have hgt : bs.asPath.length < bc.asPath.length := by
        have : bc.asPath.length ≠ dist i := fun h => hcS ⟨bc, hbc, h⟩
        omega
      obtain ⟨h1, h2⟩ := prefCmp_shorter hbs hbc hws hwc hls' hlc hps hpc hgt
      exact Bgp.beats_of_prefCmp _ (by simp [hbs, hms, BgpAttrs.isTrackableLocal])
        (by simp [hbc, hmc, BgpAttrs.isTrackableLocal]) h1 h2 igp arr)
  refine ⟨base_of_parts hP, ?_, ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
    exact ⟨b, by rw [hbest]; exact hb, hbn.trans hyd⟩
  · intro x hx hxd
    obtain ⟨b, hb, hlen⟩ := hdom x (by rw [← hbest]; exact hx) hxd
    rw [asPath_of hb]; exact hlen


end FatTree.Plain.K12.Sol
