import experiments.fattree.runs.trial.Invariant

/-! # The CB-roots and CB-edges: what one update reaches -/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  FatTree

/-- `localBest` keeps a route of every network it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {z : Route} (hz : z ∈ rs) :
    ∃ z' ∈ localBest p rs, z'.network = z.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hz := Array.mem_toList_iff.mpr hz
  suffices ∀ (l : List Route) (acc : Array Route), (z ∈ l ∨ ∃ y ∈ acc, y.network = z.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = z.network from this _ _ (Or.inl hz)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- What the step keeps.
    have keep : ∀ y ∈ acc, ∃ y' ∈ (match acc.findIdx? fun (o : Route) => o.network == a.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned ==
              (a.bgp.map BgpAttrs.originMechanism).getD .learned with
        | none => acc.push a
        | some i => if localBest.less p ((a.bgp.map BgpAttrs.originMechanism).getD .learned) a acc[i]!
            then acc.set! i a else acc), y'.network = y.network := by
      intro y hy
      split
      · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
      · rename_i i hi
        split
        · obtain ⟨hil, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
          by_cases hij : i = j
          · subst hij
            refine ⟨a, ?_, ?_⟩
            · simp only [Array.set!_eq_setIfInBounds]
              exact Array.mem_setIfInBounds hil
            · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
              exact hpi.1.symm
          · refine ⟨(acc.setIfInBounds i a)[j]'(by simp [hj]), ?_, ?_⟩
            · simp only [Array.set!_eq_setIfInBounds]; exact Array.getElem_mem _
            · rw [Array.getElem_setIfInBounds hj, if_neg hij]
        · exact ⟨y, hy, rfl⟩
    rcases h with h | ⟨y, hy, hyz⟩
    · rcases List.mem_cons.mp h with rfl | h
      · right
        split
        · exact ⟨z, Array.mem_push_self, rfl⟩
        · rename_i i hi
          obtain ⟨hil, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi
          split
          · refine ⟨z, ?_, rfl⟩
            simp only [Array.set!_eq_setIfInBounds]
            exact Array.mem_setIfInBounds hil
          · exact ⟨acc[i], Array.getElem_mem _, hpi.1⟩
      · exact Or.inl h
    · right
      obtain ⟨y', hy', hyy⟩ := keep y hy
      exact ⟨y', hy', hyy.trans hyz⟩

end FatTreeVF

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  FatTree

section
variable {N : Network} {o : Fin N.size}

theorem canonical_contains {k : Nat} {p : AsPath} (hc : Canonical N k p) {b : Nat}
    (h : Bgp.AsPath.containsAs p b = true) : dAs b ∈ (canonD k).map (·.2) := by
  unfold Bgp.AsPath.containsAs at h
  obtain ⟨s, hs, hsb⟩ := Array.any_eq_true'.mp h
  have hmem : segLab N s ∈ p.toList.map (segLab N) :=
    List.mem_map_of_mem (Array.mem_toList_iff.mpr hs)
  rw [hc] at hmem
  obtain ⟨⟨t, d⟩, htd, heq⟩ := List.mem_map.mp hmem
  unfold segLab at heq
  split at heq
  · rename_i a' hl _
    simp only [Option.some.injEq, lab, Prod.mk.injEq] at heq
    have hb : b = a' := by
      simp only [Bgp.AsSet.contains, Array.contains_iff_mem] at hsb
      rw [← Array.mem_toList_iff, hl] at hsb
      simpa using hsb
    subst hb
    exact List.mem_map.mpr ⟨(t, d), htd, heq.2⟩
  · cases heq

/-- The update of a router whose step succeeds, and the step. -/
theorem update_step (hS : N.stepCheck = true) (v : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update v Y #[] = st := by
  obtain ⟨st, h1, h2⟩ := update_ok N hS v Y #[] (by simp)
  exact ⟨st, h1, h2⟩

/-- **CB-root for `.m`**: after any update, the main RIB resolves the router's neighbors (and
`o` has the destination). -/
theorem root_m (hN : netCheck N o = true) (hS : N.stepCheck = true) (v : Fin N.size)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N o w (Y w)) :
    Q N o v .m (N.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, h, hu⟩ := update_step hS v Y
  rw [hu]
  have F := routerFacts hN v
  have hinv := inv_step hN hY h
  obtain ⟨p, hp, cands, hc, hsel, hmain⟩ := step_shape hN h
  have hfwd := (AllFwd.tables hinv.fwd).1
  refine ⟨fun l hl => ?_, fun hvo => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b, hb, hbn, hbr⟩ :=
      linkCheck_spec (F.links l hl)
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := N.routers[v].base ++
        (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter (!·.nonRouting))
      ⟨b, Array.mem_append_left _ hb, rfl, hbr⟩
    rw [hmain]
    rw [← hmain] at hy
    have hyf := hfwd y hy
    rw [hmain] at hy
    exact resolvable_mainRib hy hyf b.network.len.isLt (hyn.trans hbn)
  · subst hvo
    obtain ⟨p', _, ⟨b, hb, hbd, hbr⟩, _⟩ := originCheck_spec (F.origin rfl).1
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := N.routers[v].base ++
        (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter (!·.nonRouting))
      ⟨b, Array.mem_append_left _ hb, rfl, hbr⟩
    exact ⟨y, hmain ▸ hy, hyn.trans hbd⟩

end

end FatTreeVF

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  FatTree

section
variable {N : Network} {o : Fin N.size}

theorem sourceKey_network {a b : Route} (h : sourceKey a = sourceKey b) : a.network = b.network :=
  congrArg Prod.fst h

/-- From the selected routes, under the invariant: if one has length `dist v`, `Q v .q`. -/
theorem q_of_good {v : Fin N.size} {x : RouterState} (hx : Inv N o v x)
    (hlen : ∀ r ∈ x.bgpBest, r.network = dst → r.asPath.length = dist N v)
    (hex : ∃ r ∈ x.bgpBest, r.network = dst) : Q N o v .q x := by
  obtain ⟨r, hr, hrd⟩ := hex
  exact ⟨⟨r, hr, hrd, hlen r hr hrd⟩, hlen⟩

/-- **CB-root for `o`'s `.q`**: once its main RIB has the destination, `o` selects its own
route. -/
theorem root_q (hN : netCheck N o = true) (hS : N.stepCheck = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N o x) (hY : ∀ w, Inv N o w (Y w))
    (hm : Q N o o .m (Y o)) : Q N o o .q (N.system.update o Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, h, hu⟩ := update_step hS o Y
  rw [hu]
  have F := routerFacts hN o
  have hinv := inv_step hN hY h
  obtain ⟨p, hp, cands, hc, hsel, _⟩ := step_shape hN h
  have hdo := (F.origin rfl).2
  refine q_of_good hinv (fun r hr hrd => ?_) ?_
  · have := (hinv.best r hr hrd).origin
    simp only [if_true] at this
    rw [this, hdo]; rfl
  · obtain ⟨y, hy, hyd⟩ := hm.2 rfl
    have hyb := (hY o).main y hy hyd
    simp only [if_true] at hyb
    obtain ⟨p', hp', _, hb⟩ := originCheck_spec (F.origin rfl).1
    rw [hp] at hp'; cases hp'
    obtain ⟨_, hsome, _, _⟩ := hb y hyb hyd
    unfold redistSome at hsome
    split at hsome
    · cases hsome
    · rename_i pol hpol
      split at hsome
      · rename_i z hz
        -- `z` is originated
        unfold Router.bgpCandidates at hc
        obtain ⟨originated, horig, hc⟩ := bind_ok hc
        obtain ⟨_, _, hc⟩ := bind_ok hc
        obtain ⟨_, _, hc⟩ := bind_ok hc
        obtain ⟨_, _, hc⟩ := bind_ok hc
        obtain ⟨_, _, hc⟩ := bind_ok hc
        simp only [pure, Except.pure, Except.ok.injEq] at hc
        obtain ⟨zs, hzs⟩ := collect_each horig (x := (p.redistributionPolicy, .redistribute))
          (by split <;> simp)
        have hzs' := hzs
        simp only [hpol] at hzs'
        have hz2 : Bgp.redistribute N.routers[(o : Nat)].config p pol .redistribute y =
          .ok (some z) := hz
        have hzz : z ∈ zs := collect_mem hzs' (x := y) (Array.mem_toList_iff.mpr hy) (zs := #[z])
          (by simp [hz2, bind, Except.bind, pure, Except.pure]) (by simp)
        have hzo : z ∈ originated := collect_mem horig (x := (p.redistributionPolicy, .redistribute)) (by split <;> simp) hzs hzz
        obtain ⟨z', hz', hz'n⟩ := localBest_network p hzo
        obtain ⟨w, hw, hwk⟩ := evictSameSource_source
          (Array.mem_append_left _ (Array.mem_append_left _ hz'))
        rw [hc] at hw
        obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hw
        have hzd : z.network = dst := (originGood_spec hsome).2.2.2.2.1
        refine ⟨b, ?_, hbn.trans ((sourceKey_network hwk).trans (hz'n.trans hzd))⟩
        have : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y o).main) (Y o).bgp cands).2 := by
          rw [← hsel]
        rw [this]; exact hb
      · cases hsome

end

end FatTreeVF

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  FatTree

section
variable {N : Network} {o : Fin N.size}

theorem containsAs_single_eq {a b : Nat} (h : Bgp.AsPath.containsAs #[AsSet.single a] b = true) :
    a = b := by
  simp [Bgp.AsPath.containsAs, AsSet.single, Bgp.AsSet.contains] at h
  exact h.symm

theorem getD_asPath {r : Route} (h : r.bgp.isSome = true) : (r.bgp.getD {}).asPath = r.asPath := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  simp [Route.asPath, ha]

/-- Shorter AS paths win, other things equal. -/
theorem prefCmp_shorter {s c : Route} (hs : s.bgp.isSome = true) (hc : c.bgp.isSome = true)
    (hw : (s.bgp.getD {}).weight = (c.bgp.getD {}).weight)
    (hlp : (s.bgp.getD {}).localPreference = (c.bgp.getD {}).localPreference)
    (hp : s.protocol = c.protocol) (hlt : s.asPath.length < c.asPath.length) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  unfold Bgp.prefCmp
  simp only [getD_asPath hs, getD_asPath hc, hw, hlp, hp]
  have h1 : Bgp.cmpLower (AsPath.length c.asPath) (AsPath.length s.asPath) = -1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher]; omega
  have h2 : Bgp.cmpLower (AsPath.length s.asPath) (AsPath.length c.asPath) = 1 := by
    simp [Bgp.cmpLower, Bgp.cmpHigher]; omega
  simp [h1, h2, Bgp.cmpHigher]

/-- A candidate for the destination at a router other than `o`. -/
theorem cand_facts (hN : netCheck N o = true) {v : Fin N.size} (hvo : v ≠ o)
    {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N o w (Y w)) {p : BgpProcess} (hp : N.routers[v].bgp = some p)
    {oldMain : Rib} {cands : Array Route}
    (h : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) oldMain #[] = .ok cands)
    {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) :
    Good N o v y ∧ y.protocol = .bgp ∧ (y.bgp.getD {}).weight = 0 ∧
      (y.bgp.getD {}).localPreference = 100 ∧ (y.bgp.getD {}).isTrackableLocal = false ∧
      ∃ l ∈ N.routers[v].bgpLinks, ∃ hs : l.sender < N.size, ∃ r' ∈ (Y ⟨l.sender, hs⟩).bgpBest,
        r'.network = dst ∧ y.asPath.length = r'.asPath.length + 1 ∧
        y.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp) := by
  rcases cand_dst hN hY hp h hy hyd with ⟨hvo', _⟩ | ⟨l, hl, hs, r', hr', hrd, a, ha, hI, hc⟩
  · exact absurd hvo' hvo
  · have hg := good_of_imported hN ((routerFacts hN v).links l hl) hs ((hY _).best r' hr' hrd)
      ha hI hc
    refine ⟨hg, hI.proto, hI.weight, hI.lp, ?_, l, hl, hs, r', hr', hrd, ?_, hI.recv⟩
    · simp [BgpAttrs.isTrackableLocal, hI.mech]
    · rw [hI.path, length_cons_single, asPath_of_bgp ha]

/-- **CB-edge**: once a neighbor one hop closer to `o` selects a shortest route, so does the
router. -/
theorem edge_q (hN : netCheck N o = true) (hS : N.stepCheck = true) {v : Fin N.size}
    {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) (hs : l.sender < N.size)
    (hd : dist N ⟨l.sender, hs⟩ + 1 = dist N v)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N o w (Y w))
    (hsrc : Q N o ⟨l.sender, hs⟩ .q (Y ⟨l.sender, hs⟩)) (hown : Q N o v .m (Y v)) :
    Q N o v .q (N.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, h, hu⟩ := update_step hS v Y
  rw [hu]
  have F := routerFacts hN v
  have hinv := inv_step hN hY h
  obtain ⟨p, hp, cands, hc, hsel, _⟩ := step_shape hN h
  have hvo : v ≠ o := by
    intro hvo
    have := ((routerFacts hN o).origin rfl).2
    rw [← hvo] at this; omega
  obtain ⟨⟨r, hr, hrd, hrlen⟩, hall⟩ := hsrc
  have hg := (hY _).best r hr hrd
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hg.bgp
  have hca : a.communities = {} := by
    have := hg.comm; simp only [Route.communities, ha, Option.map_some, Option.getD_some] at this
    exact this
  have hlc := F.links l hl
  obtain ⟨_, _, _, _, _, hasn, _, _, _, _, _, hadd, hai, _, _, _, hdown, _⟩ := linkCheck_spec hlc
  obtain ⟨_, e, hexp, _, hacc⟩ := transfer hlc ha hca
  have hnc : Bgp.AsPath.containsAs (#[AsSet.single (asn N ⟨l.sender, hs⟩)] ++ a.asPath)
      (asn N v) = false := by
    rw [containsAs_append]
    cases h1 : Bgp.AsPath.containsAs #[AsSet.single (asn N ⟨l.sender, hs⟩)] (asn N v)
    · cases h2 : Bgp.AsPath.containsAs a.asPath (asn N v)
      · rfl
      · exfalso
        have hcan := hg.canon hrlen
        rw [asPath_of_bgp ha] at hcan
        exact (hdown hd).2 (canonical_contains hcan h2)
    · exact absurd (containsAs_single_eq h1) hasn
  obtain ⟨y, himp, hI⟩ := hacc hnc
  obtain ⟨pu, hpu, _⟩ := (routerFacts hN ⟨l.sender, hs⟩).bgp
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hs
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxs' := hxs
  rw [states_lt hs] at hxs'
  have he : e ∈ xs := exports_mem' hxs' hpu hadd hai hr hexp
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) y = true := by
    simp [resolvedIn, hI.nh, hown.1 l hl]
  obtain ⟨y', hy', hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e he y himp hres
  have hy'd : y'.network = dst := (sourceKey_network hyk).trans (hI.net.trans hrd)
  have hS' : y'.asPath.length = dist N v := by
    obtain ⟨_, _, _, _, _, l', hl', hs', r', hr', hrd', hlen', hrecv'⟩ :=
      cand_facts hN hvo hY hp hc hy' hy'd
    have hrecv : y'.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp) := by
      rw [← hI.recv]; exact congrArg (fun k => k.2.1) hyk
    rw [hrecv'] at hrecv
    have hip : l'.session.remoteIp = l.session.remoteIp := by simpa using hrecv
    have hsnd := F.uniq l' hl' l hl hip
    have : (⟨l'.sender, hs'⟩ : Fin N.size) = ⟨l.sender, hs⟩ := Fin.ext hsnd
    rw [this] at hr'
    rw [hlen', hall r' hr' hrd', hd]
  have hbest : st.bgpBest =
      (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    rw [← hsel]
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (p := dst) (S := fun c => c.asPath.length = dist N v)
    ⟨y', hy', hy'd, hS'⟩ (fun c hc1 hcd hcS s hs1 hsd hsS igp arr => by
      obtain ⟨hgc, hpc, hwc, hlpc, htc, _⟩ := cand_facts hN hvo hY hp hc hc1 hcd
      obtain ⟨hgs, hps, hws, hlps, hts, _⟩ := cand_facts hN hvo hY hp hc hs1 hsd
      have hlow := hgc.lower
      obtain ⟨h1, h2⟩ := prefCmp_shorter hgs.bgp hgc.bgp (hws.trans hwc.symm)
        (hlps.trans hlpc.symm) (hps.trans hpc.symm) (by omega)
      exact Bgp.beats_of_prefCmp _ hts htc h1 h2 igp arr)
  rw [← hbest] at hdom
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy'
  rw [← hbest] at hb
  exact q_of_good hinv hdom ⟨b, hb, hbn.trans hy'd⟩

end

end FatTreeVF
