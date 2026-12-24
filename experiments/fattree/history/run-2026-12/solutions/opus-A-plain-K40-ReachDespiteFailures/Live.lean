import experiments.fattree.runs.trial.Update

set_option linter.unusedSimpArgs false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

variable {P : Params}

/-- Router state `x` selects a route for the destination, and every route it selects for it has
an AS path of at most `L` ASes. -/
def Short (P : Params) (L : Nat) (x : RouterState) : Prop :=
  (∃ y ∈ x.bgpBest, y.network = P.dst) ∧ ∀ y ∈ x.bgpBest, y.network = P.dst → y.asPath.size ≤ L

theorem prefCmp_len {c s : Route} {bc bs : BgpAttrs} (hc : c.bgp = some bc) (hs : s.bgp = some bs)
    (hwc : bc.weight = 0) (hws : bs.weight = 0) (hlc : bc.localPreference = 100)
    (hls : bs.localPreference = 100) (hpc : c.protocol = .bgp) (hps : s.protocol = .bgp)
    (hlen : AsPath.length bs.asPath < AsPath.length bc.asPath) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  unfold Bgp.prefCmp
  simp only [hc, hs, Option.getD_some, hwc, hws, hlc, hls, hpc, hps]
  have h1 : Bgp.cmpHigher 0 0 = 0 := by simp [Bgp.cmpHigher]
  have h2 : Bgp.cmpHigher 100 100 = 0 := by simp [Bgp.cmpHigher]
  have h3 : Bgp.cmpHigher (Bgp.aggregatePreference .bgp) (Bgp.aggregatePreference .bgp) = 0 := by
    simp [Bgp.cmpHigher]
  have h4 : Bgp.cmpLower (AsPath.length bc.asPath) (AsPath.length bs.asPath) = -1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher, hlen]
  have h5 : Bgp.cmpLower (AsPath.length bs.asPath) (AsPath.length bc.asPath) = 1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher, hlen]; omega
  simp [h1, h2, h3, h4, h5]

theorem isTrackable_learned {y : Route} {b : BgpAttrs} (hb : y.bgp = some b)
    (hm : b.originMechanism = .learned) : (y.bgp.getD {}).isTrackableLocal = false := by
  simp [hb, BgpAttrs.isTrackableLocal, hm]

/-- `edge0_0` selects its own route once its main RIB has its server subnet. -/
theorem short_e00 (hH : Hyps P) (Y : Fin P.N.size → RouterState)
    (hY : ∀ j : Fin P.N.size, Inv P j.val (Y j)) (hI : Init P P.e00 (Y P.e00)) :
    Short P 0 (P.N.system.update P.e00 Y #[]) := by
  obtain ⟨st, hs, hst⟩ := update_eq hH P.e00 Y
  rw [hst]
  have hR := hH.routers P.e00
  obtain ⟨cands, hc, hbest, _⟩ := step_struct hR Y hs
  obtain ⟨_, _, hI⟩ := hI
  obtain ⟨m, hm, hmb, hmn⟩ := hI P.x0 hH.x0base hH.x0admin hH.x0nr
  rw [hH.x0dst] at hmn
  obtain ⟨_, rfl⟩ := hR.baseDst m hmb hmn
  obtain ⟨y', hy', hy'n⟩ := orig_mem hc (name := (procOf P.N.routers[P.e00.val]).redistributionPolicy)
    (mech := .redistribute) (by simp [origPolicies, hR.ribExport]) hH.pol0 hm hH.redist
  rw [hH.y0dst] at hy'n
  have hall : ∀ y ∈ st.bgpBest, y.network = P.dst → y = P.y0 := by
    intro y hy hd
    rw [hbest] at hy
    rcases cand_class hH P.e00 Y hY hc (mem_selectBgp (Or.inr hy)) hd with ⟨_, h⟩ |
        ⟨l, hl, L, hok, hD, _, _, hnot⟩
    · exact h
    · exact (recv_not_e00 hH hl rfl hok hD hnot).elim
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings (procOf P.N.routers[P.e00.val]))
      (main := Rib.ofRoutes (Y P.e00).main) (old := (Y P.e00).bgp) hy'
    refine ⟨b, by rw [hbest]; exact hb, by rw [hbn, hy'n]⟩
  · intro y hy hd
    rw [hall y hy hd]
    have := hH.y0path
    cases hb : P.y0.bgp with
    | none => rw [hb] at this; cases this
    | some a => rw [hb] at this; simp [Route.asPath, hb, Option.some.inj this]


/-- **One hop.** A router that reads a neighbor selecting short routes for the destination
selects routes at most one AS longer, when its own AS is not among the ASes that can appear. -/
theorem short_hop (hH : Hyps P) (i : Fin P.N.size) (Y : Fin P.N.size → RouterState)
    (hY : ∀ j : Fin P.N.size, Inv P j.val (Y j)) (hI : Init P i (Y i)) (hi : i ≠ P.e00)
    {l : BgpLink} (hl : l ∈ P.N.routers[i.val].bgpLinks) {L : Nat}
    (hk : Short P L (P.N.states Y l.sender)) (hLD : L ≤ P.D i.val) :
    Short P (L + 1) (P.N.system.update i Y #[]) := by
  obtain ⟨st, hs, hst⟩ := update_eq hH i Y
  rw [hst]
  have hR := hH.routers i
  have hL := hR.links l hl
  obtain ⟨cands, hc, hbest, _⟩ := step_struct hR Y hs
  -- The neighbor's route and what the router makes of it.
  obtain ⟨⟨w, hw, hwd⟩, hwL⟩ := hk
  obtain ⟨_, a, Lw, hb, hcomm, hpath, hok, hD, _⟩ :=
    (states_inv Y hY l.sender).2 w hw hwd
  have hwsize : Lw.length ≤ L := by
    have := hwL w hw hwd
    simp [Route.asPath, hb, hpath, pathOf_size] at this
    exact this
  have hks := hH.routers ⟨l.sender, hL.lt⟩
  have hk' : P.N.routers[l.sender]? = some P.N.routers[l.sender]! := by
    rw [getElem!_pos P.N.routers l.sender hL.lt, getElem?_pos P.N.routers l.sender hL.lt]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk'
  have hbgpk : (P.N.routers[l.sender]!).bgp = some (procOf P.N.routers[l.sender]!) := by
    rw [getElem!_pos P.N.routers l.sender hL.lt]; exact bgp_eq hks
  have hx : sentRoute l.session.reverse w a ∈ xs :=
    exports_mem' hxs hbgpk hL.noAddPath hL.adv hw (export_eq hL.plain hb hcomm)
  have hloc : l.session.reverse.localAs = rAsN P.N l.sender := hL.remoteAs
  have hnotin : rAsN P.N i.val ∉ (rAsN P.N l.sender :: Lw) := by
    intro hm
    rcases List.mem_cons.mp hm with h | h
    · exact hL.asNe h
    · have := okN_lt hok _ h
      have : P.D i.val < Lw.length := this
      omega
  have hcont : Bgp.AsPath.containsAs (sentRoute l.session.reverse w a).bgp.get!.asPath
      l.session.localAs = false := by
    simp only [sentRoute, Option.get!_some]
    rw [hpath, hloc, pathOf_cons, hL.localAs]
    cases h : Bgp.AsPath.containsAs (pathOf (rAsN P.N l.sender :: Lw)) (rAsN P.N i.val)
    · rfl
    · exact absurd ((containsAs_pathOf _ _).mp h) hnotin
  have himp := import_eq (c := P.N.routers[i.val].config) hL.ebgp hL.noImp
    (z := sentRoute l.session.reverse w a) (by simp [sentRoute]) hcont
    (nh := l.session.reverse.localIp) (by simp [sentRoute, Route.nextHopIp?])
  -- Its next hop resolves.
  have hres : resolvedIn (Rib.ofRoutes (Y i).main)
      (recvRoute l.session (sentRoute l.session.reverse w a) (sentRoute l.session.reverse w a).bgp.get! l.session.reverse.localIp) = true := by
    obtain ⟨rs, hrs, hI⟩ := hI
    obtain ⟨b, hbb, hb0, hbnr, hbnet⟩ := hL.resolv
    obtain ⟨m, hm, hmb, hmn⟩ := hI b hbb hb0 hbnr
    rw [hrs] at hm ⊢
    unfold resolvedIn
    simp only [recvRoute]
    have := resolvable_mainRib hm (hR.baseFwd m hmb) (ip := l.session.remoteIp)
      (len := b.network.len.val) b.network.len.isLt (by rw [hmn, hbnet]; rfl)
    simp [Bgp.Session.reverse, this]
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hc).2 l hl _ hk' xs hxs _ hx _ himp hres
  have hy'd : y'.network = P.dst := by
    have := congrArg Prod.fst hkey
    simp only [sourceKey, recvRoute, sentRoute, preRoute] at this
    rw [this, hwd]
  -- The candidate from the same neighbor is short.
  have hy'S : y'.asPath.size ≤ L + 1 := by
    rcases cand_class hH i Y hY hc hy' hy'd with ⟨h, _⟩ | ⟨l', hl', L', hok', hD', ⟨w', hw', hw'd, hw'p⟩, hsh, _⟩
    · exact absurd h hi
    obtain ⟨b', hb', _, _, _, hrf, _, hp'⟩ := hsh.bgp
    have hip : l'.session.remoteIp = l.session.remoteIp := by
      have := congrArg (fun k => k.2.1) hkey
      simp only [sourceKey, hb', recvRoute, Option.map_some, hrf] at this
      have := Option.some.inj this
      simp [Bgp.Session.reverse] at this
      exact this
    have hsnd := hL.uniq l' hl' hip
    rw [hsnd] at hw'
    have := hwL w' hw' hw'd
    rw [hw'p, pathOf_size] at this
    simp [Route.asPath, hb', hp', pathOf_size]
    omega
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings (procOf P.N.routers[i.val]))
      (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy'
    exact ⟨b, by rw [hbest]; exact hb, by rw [hbn, hy'd]⟩
  · rw [hbest]
    refine selectBgp_dominant (S := fun c => c.asPath.size ≤ L + 1) ⟨y', hy', hy'd, hy'S⟩ ?_
    intro c hc' hcd hcS s hs' hsd hsS igp arr
    rcases cand_class hH i Y hY hc hc' hcd with ⟨h, _⟩ | ⟨lc, _, Lc, _, _, _, hshc, _⟩
    · exact absurd h hi
    rcases cand_class hH i Y hY hc hs' hsd with ⟨h, _⟩ | ⟨ls, _, Ls, _, _, _, hshs, _⟩
    · exact absurd h hi
    obtain ⟨bc, hbc, hwc, hlc, hmc, _, _, hpc⟩ := hshc.bgp
    obtain ⟨bs, hbs, hws, hls, hms, _, _, hps⟩ := hshs.bgp
    have hlen : AsPath.length bs.asPath < AsPath.length bc.asPath := by
      simp only [Route.asPath, hbc, hbs, Option.map_some, Option.getD_some, hpc, hps,
        pathOf_size] at hcS hsS
      rw [hpc, hps, pathOf_length, pathOf_length]
      omega
    obtain ⟨h1, h2⟩ := prefCmp_len hbc hbs hwc hws hlc hls hshc.proto hshs.proto hlen
    exact Bgp.beats_of_prefCmp _ (isTrackable_learned hbs hms) (isTrackable_learned hbc hmc)
      h1 h2 igp arr

end FatTreeProof
