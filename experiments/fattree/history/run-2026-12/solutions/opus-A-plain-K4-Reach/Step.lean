import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.BlockCheck
import experiments.fattree.runs.trial.Helpers

/-! # One update of a router -/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model FatTree Reasoning

/-- Router `i` in state `x` sends what it selects: the route is local or active. -/
def Keep (i : Nat) (x : RouterState) (r : Route) : Prop :=
  (N.routers[i]!.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
  (Rib.ofRoutes x.main).isActive r = true

/-- Router `i` has converged as far as needed: it selects a bounded route that it sends, and
every route it holds for the destination is bounded. -/
def Good (i : Nat) (x : RouterState) : Prop :=
  (∃ r ∈ x.bgpBest, r.network = dst ∧ r ∈ U i ∧ bnd i r = true ∧ r.isBgpRoute = true ∧
    Keep i x r) ∧
  (∀ r ∈ x.bgpBest ++ x.main, r.network = dst → bnd i r = true)

/-- The main RIB was computed by an update: it is built from the router's base routes. -/
def PostMain (i : Nat) (x : RouterState) : Prop :=
  ∃ rest, x.main = mainRib (N.routers[i]!.base ++ rest)

theorem chkOther_of {j : Nat} (hj : j < 20) (h12 : j ≠ 12) : chkOther j = true := by
  have := List.all_eq_true.mp chkOther_ok j (List.mem_range.mpr hj)
  simpa [h12] using this

theorem index_of {j : Nat} (hj : j < 20) : N.routers[j]!.index = j := by
  have h := chkIndex_ok
  simp only [chkIndex, Bool.and_eq_true, beq_iff_eq] at h
  have := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

theorem bgp_of {j : Nat} (hj : j < 20) : ∃ p, N.routers[j]!.bgp = some p := by
  have h := chkIndex_ok
  simp only [chkIndex, Bool.and_eq_true, beq_iff_eq] at h
  have := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at this
  exact this.2

theorem size_eq : N.size = 20 := by
  have h := chkIndex_ok
  simp only [chkIndex, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem blockCheck_of {j : Nat} (hj : j < 20) : N.blockRouterCheck blk U menu0 N.routers[j]! = true := by
  have h := Array.all_eq_true'.mp blockCheck_ok
  have hj' : j < N.routers.size := by rw [show N.routers.size = N.size from rfl, size_eq]; exact hj
  rw [getElem!_pos N.routers j hj']
  exact h _ (Array.getElem_mem hj')

theorem bgpBlock_of {j : Nat} (hj : j < 20) : bgpBlockB N blk U menu0 N.routers[j]! = true := by
  have h := blockCheck_of hj
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at h
  exact h.2

theorem resolves_of_base {j : Nat} {x : RouterState} (hp : PostMain j x) {nh : Ip}
    (h : baseRes j nh = true) : Bgp.resolvable (Rib.ofRoutes x.main) nh = true := by
  obtain ⟨rest, hrest⟩ := hp
  simp only [baseRes, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨c, hc, ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hnet⟩⟩ := h
  rw [hrest]
  exact resolvable_mainRib (mem_mainRib_of_zero (Array.mem_append_left _ hc) hnr ha hm) hnf
    c.network.len.isLt hnet

set_option maxHeartbeats 4000000 in
theorem good_step_other {j : Nat} (hj : j < 20) (h12 : j ≠ 12) {X : Nat → RouterState}
    {st : RouterState} (hstep : N.routers[j]!.step N.routers X #[] = .ok st)
    (hkeep : ∀ k, KeepsBlock blk (U k) (X k)) (hpost : PostMain j (X j))
    (hgood : ∀ k, k < 20 → dd k + 1 = dd j → Good k (X k)) : Good j st := by
  have hc := chkOther_of hj h12
  have hidx := index_of hj
  have hbB := bgpBlock_of hj
  have hbB' := hbB
  simp only [chkOther, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbase, hann⟩, hproc⟩, hUj⟩, himpPol⟩, hdistinct⟩, hlink⟩, hshortAll⟩, hdom⟩ := hc
  generalize hr : N.routers[j]! = r at *
  cases hp : r.bgp with
  | none => rw [hp] at hproc; cases hproc
  | some p =>
  rw [hp] at hproc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hproc
  obtain ⟨haggs, hmulti⟩ := hproc
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hstep
  rw [hidx] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X j).main) (X j).bgp cands).2 :=
    congrArg Prod.snd hsel
  have hfits : Every (Fits blk (U j)) cands := by
    have := bgpCandidates_block (menu := menu0) hp hcands hbB (by rw [hidx]; exact hkeep j)
      (by simp) (fun l _ => hkeep l.sender)
    rwa [hidx] at this
  -- the link from a router one step closer
  obtain ⟨l, hl, hll⟩ := Array.any_eq_true'.mp hlink
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hll
  obtain ⟨⟨⟨hdl, hlt⟩, hlive⟩, hshort⟩ := hll
  have hlt' : l.sender < N.routers.size := by
    rw [show N.routers.size = N.size from rfl, size_eq]; exact hlt
  have hk : N.routers[l.sender]? = some N.routers[l.sender]! := by
    rw [getElem!_pos N.routers l.sender hlt']; exact Array.getElem?_eq_getElem hlt'
  obtain ⟨⟨r0, hr0, hr0net, hr0U, hr0bnd, hr0bgp, hr0keep⟩, hB⟩ := hgood l.sender hlt hdl
  have hl0 := Array.all_eq_true'.mp hlive r0 hr0U
  have hr0blk : blk r0.network = true := by simp [blk, hr0net]
  simp only [hr0blk, hr0bnd, hr0bgp, Bool.and_self, Bool.not_true, Bool.false_or] at hl0
  obtain ⟨e, he, z, hz, nh, hnh, hres⟩ : ∃ e, Bgp.exportRoute N.routers[l.sender]!.config
      l.session.reverse r0 = .ok (some e) ∧ ∃ z, Bgp.importRoute r.config l.session e = .ok (some z) ∧
      ∃ nh, z.nextHop = .ip nh ∧ baseRes j nh = true := by
    rw [hr] at hl0
    split at hl0
    · rename_i e he
      split at hl0
      · rename_i z hz
        split at hl0
        · rename_i nh hnh
          exact ⟨e, he, z, hz, nh, hnh, hl0⟩
        · cases hl0
      · cases hl0
    · cases hl0
  have hlinkB := Array.all_eq_true'.mp (by simp only [bgpBlockB, Bool.and_eq_true] at hbB'; exact hbB'.2) l hl
  rw [hk] at hlinkB
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlinkB
  obtain ⟨⟨hap, hgenl⟩, hinUl⟩ := hlinkB
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨pk, hpk⟩ := bgp_of hlt
  have hexp : e ∈ xs := exports_mem' hxs hpk hap hr0 hr0keep he
  have hresolved : resolvedIn (Rib.ofRoutes (X j).main) z = true := by
    unfold resolvedIn; rw [hnh]; simp [resolves_of_base hpost hres]
  obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hexp z hz hresolved
  have hynet : y.network = dst := by
    have h1 := congrArg Prod.fst hyz
    simp only [sourceKey] at h1
    rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, hr0net]
  have hzrf : z.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp) :=
    importRoute_receivedFrom (by
      have := Array.all_eq_true'.mp himpPol l hl
      simpa using this) hz
  have hyrf : y.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp) := by
    have h2 := congrArg (fun q => q.2.1) hyz
    simp only [sourceKey] at h2
    rw [h2, hzrf]
  have hyshort : plen y ≤ dd j := by
    rcases bgpCandidates_from hcands hy with
      ⟨pol, mech, x, hx, hred⟩ | ⟨a, ha, _⟩ | ⟨l', hl', k', hk', xs', hxs', x', hx', himp⟩ |
      ⟨a, ha, _⟩ | ⟨ys, _, hyys⟩
    · -- redistributed: the old main RIB holds only BGP routes for the destination
      have hxnet : x.network = dst := by rw [← redistribute_network hred, hynet]
      have hxU : x ∈ U j := (Every.ofKeeps (hkeep j)).1 x hx (by simp [InBlock, blk, hxnet])
      have := Array.all_eq_true'.mp hUj x hxU
      simp only [blk, hxnet, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
      exact (redistribute_bgp this.1.1.1 hred).elim
    · simp only [Array.isEmpty_iff] at hann; rw [hann] at ha; simp at ha
    · -- received: over the same link, so from a bounded route of the neighbor
      have hrf' := importRoute_receivedFrom (by
        have := Array.all_eq_true'.mp himpPol l' hl'
        simpa using this) himp
      rw [hyrf] at hrf'
      have hip : l'.session.remoteIp = l.session.remoteIp := by simpa using hrf'.symm
      have hsame : l'.sender = l.sender := by
        have := Array.all_eq_true'.mp (Array.all_eq_true'.mp hdistinct l' hl') l hl
        simpa [hip] using this
      rw [hsame, hk] at hk'
      cases hk'
      have hlinkB' := Array.all_eq_true'.mp (by simp only [bgpBlockB, Bool.and_eq_true] at hbB'; exact hbB'.2) l' hl'
      rw [hsame, hk] at hlinkB'
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlinkB'
      obtain ⟨⟨hap', hgenl'⟩, _⟩ := hlinkB'
      have hshort' := Array.all_eq_true'.mp hshortAll l' hl'
      rw [hsame, hdl] at hshort'
      simp only [bne_self_eq_false, Bool.false_or] at hshort'
      rw [hsame] at hxs'
      have hx'net : x'.network = dst := by rw [← (importRoute_network himp).1, hynet]
      obtain ⟨x, hxm, hxin, hxe⟩ := exports_inBlock (block := blk)
        (U := (X l.sender).bgpBest ++ (X l.sender).main) hxs'
        (fun y hy _ => Array.mem_append_left _ hy) (fun y hy _ => Array.mem_append_right _ hy) hap'
        (fun g hg => (Array.all_eq_true'.mp hgenl') g hg) hx' (by simp [InBlock, blk, hx'net])
      have hxnet : x.network = dst := by simpa [InBlock, blk] using hxin
      have hxb := hB x hxm hxnet
      have hxU : x ∈ U l.sender := by
        have hk2 := Every.ofKeeps (hkeep l.sender)
        rcases Array.mem_append.mp hxm with h | h
        · exact hk2.2.2.1 x h hxin
        · exact hk2.1 x h hxin
      have hsh := Array.all_eq_true'.mp hshort' x (hsame ▸ hxU)
      rw [hsame] at hsh
      simp only [blk, hxnet, beq_self_eq_true, hxb, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, Bool.or_eq_true] at hsh
      obtain ⟨h1, h2⟩ := hsh
      rcases hxe with hxe | ⟨hxb', hxe⟩
      · rw [hxe] at h1
        simp only [impLen, hr, himp, decide_eq_true_eq] at h1
        exact h1
      · rcases h2 with h2 | h2
        · rw [hxb'] at h2; cases h2
        · unfold genPol at h2
          rw [hxe] at h2
          simp only [impLen, hr, himp, decide_eq_true_eq] at h2
          exact h2
    · simp at ha
    · obtain ⟨a, ha, hya⟩ := aggregateRoutes_network ‹_› y hyys
      have := Array.all_eq_true'.mp haggs a ha
      simp [outsideB, blk, ← hya, hynet] at this
  have hfitsDst : ∀ c ∈ cands, c.network = dst → c ∈ U j := fun c hc hn =>
    hfits c hc (by simp [InBlock, blk, hn])
  have hUfacts : ∀ c ∈ U j, c.network = dst →
      c.isBgpRoute = true ∧ c.nonRouting = false ∧ c.admin = 20 ∧ c.metric = 0 := by
    intro c hc hn
    have := Array.all_eq_true'.mp hUj c hc
    simp only [blk, hn, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  -- the bounded candidates win
  have hwin := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (X j).main)
    (old := (X j).bgp) (p := dst) (S := fun c => plen c ≤ dd j) ⟨y, hy, hynet, hyshort⟩ (by
      intro c hc hcn hcs s hs hsn hss igp arr
      have hd := Array.all_eq_true'.mp hdom c (hfitsDst c hc hcn)
      simp only [blk, hcn, beq_self_eq_true, Bool.true_and, Bool.not_eq_true', Bool.or_eq_true,
        decide_eq_false_iff_not, Nat.not_lt] at hd
      rcases hd with hd | hd
      · exact absurd hd (by omega)
      · have hs' := Array.all_eq_true'.mp hd s (Array.mem_filter.mpr ⟨hfitsDst s hs hsn, by
          simp [blk, hsn, hss]⟩)
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs'
        exact Bgp.beats_of_prefCmp _ h4 h3 h1 h2 igp arr)
  rw [← hbest] at hwin
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := Rib.ofRoutes (X j).main)
    (old := (X j).bgp) hy
  rw [← hbest] at hb
  rw [hynet] at hbn
  have hbest_cands : ∀ x ∈ st.bgpBest, x ∈ cands := fun x hx =>
    mem_selectBgp (Or.inr (hbest ▸ hx))
  -- the main RIB
  obtain ⟨others, hothers, hmain'⟩ := step_main_block (menu := menu0) (block := blk) (U := U) hstep
    (by rw [← hr]; exact blockCheck_of hj) hbase (by rw [hidx]; exact hkeep j)
    (fun l _ => hkeep l.sender) (fun l _ => hkeep l.sender)
  have hexposed : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmulti]
  rw [hp] at hmain'
  simp only [hexposed] at hmain'
  have hmainDst : ∀ x ∈ st.main, x.network = dst → x ∈ st.bgpBest := by
    intro x hx hxn
    rw [hmain'] at hx
    rcases Array.mem_append.mp (mem_mainRib hx) with h | h
    · exact absurd (by simp [InBlock, blk, hxn]) (hothers x h)
    · exact (Array.mem_filter.mp h).1
  have hbU := hfitsDst b (hbest_cands b hb) hbn
  obtain ⟨hbbgp, hbnr, hba, hbm⟩ := hUfacts b hbU hbn
  refine ⟨⟨b, hb, hbn, hbU, ?_, hbbgp, Or.inr ?_⟩, ?_⟩
  · simp [bnd, hwin b hb hbn]
  · rw [hmain']
    apply isActive_mainRib
    apply mem_mainRib_of_sameKey (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩)) hbnr
    intro x hx hxn _
    rcases Array.mem_append.mp hx with h | h
    · exact absurd (by simp [InBlock, blk, hxn, hbn]) (hothers x h)
    · have hx' := (Array.mem_filter.mp h).1
      obtain ⟨_, _, hxa, hxm⟩ := hUfacts x (hfitsDst x (hbest_cands x hx') (hxn.trans hbn)) (hxn.trans hbn)
      simp [Rib.mainPreference, hxa, hxm, hba, hbm]
  · intro x hx hxn
    have hx' : x ∈ st.bgpBest := by
      rcases Array.mem_append.mp hx with h | h
      · exact h
      · exact hmainDst x h hxn
    simp [bnd, hwin x hx' hxn]


set_option maxHeartbeats 4000000 in
theorem good_step_12 {X : Nat → RouterState} {st : RouterState}
    (hstep : N.routers[12]!.step N.routers X #[] = .ok st)
    (hkeep : ∀ k, KeepsBlock blk (U k) (X k)) (hpost : PostMain 12 (X 12)) : Good 12 st := by
  have hc := chk12_ok
  have hidx := index_of (j := 12) (by decide)
  have hbB := bgpBlock_of (j := 12) (by decide)
  obtain ⟨rest, hrest⟩ := hpost
  simp only [chk12, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hCb, hCblk⟩, hCnr⟩, hCa⟩, hCm⟩, hexpRib⟩, hLbgp⟩, hLblk⟩, hLrf⟩, hU12⟩,
    hsk⟩, hann⟩, hproc⟩ := hc
  generalize hr : N.routers[12]! = r at *
  cases hp : r.bgp with
  | none => rw [hp] at hproc; cases hproc
  | some p =>
  rw [hp] at hproc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hproc
  obtain ⟨⟨⟨⟨⟨⟨haggs, horigAll⟩, hredL⟩, hloc1⟩, hloc2⟩, hpc1⟩, hpc2⟩ := hproc
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hstep
  rw [hidx] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X 12).main) (X 12).bgp cands).2 :=
    congrArg Prod.snd hsel
  have hfits : Every (Fits blk (U 12)) cands := by
    have := bgpCandidates_block (menu := menu0) hp hcands hbB (by rw [hidx]; exact hkeep 12)
      (by simp) (fun l _ => hkeep l.sender)
    rwa [hidx] at this
  have hfitsDst : ∀ c ∈ cands, c.network = dst → c ∈ U 12 := fun c hc hn =>
    hfits c hc (by simp [InBlock, blk, hn])
  have hU12' : ∀ c ∈ U 12, c.network = dst → c = Cr ∨ c = Lr := by
    intro c hc hn
    have := Array.all_eq_true'.mp hU12 c hc
    simpa [blk, hn] using this
  have hCmain : Cr ∈ (X 12).main := by
    rw [hrest]
    exact mem_mainRib_of_zero (Array.mem_append_left _ (Array.contains_iff_mem.mp hCb)) hCnr hCa hCm
  have hCnet : Cr.network = dst := by simpa [blk] using hCblk
  have hLnet : Lr.network = dst := by simpa [blk] using hLblk
  -- the origin's route is a candidate
  have hLc : Lr ∈ cands := by
    have hcands' := hcands
    unfold Router.bgpCandidates at hcands'
    obtain ⟨originated, horig, h⟩ := bind_ok hcands'
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    have hpols : (if r.config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) = bgpOrigination r.config p := rfl
    rw [hpols] at horig
    -- every originated route for the destination is `Lr`
    have honly : ∀ y ∈ originated, y.network = dst → y = Lr := by
      intro y hy hyn
      obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hyz⟩ := mem_collect horig hy
      have ho := List.all_eq_true.mp horigAll (name, mech) hnm
      simp only [] at hzs ho
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hyz
      · rename_i pol hpol
        rw [hpol] at ho
        obtain ⟨x, hx, ws, hws, hyw⟩ := mem_collect hzs hyz
        have hred := mem_ret_toArray hws hyw
        have hxn : x.network = dst := by rw [← redistribute_network hred, hyn]
        have hxU := (Every.ofKeeps (hkeep 12)).1 x (Array.mem_toList_iff.mp hx) (by simp [InBlock, blk, hxn])
        rcases hU12' x hxU hxn with rfl | rfl
        · simpa [hpol, hred] using ho
        · exact (redistribute_bgp hLbgp hred).elim
    have hLorig : Lr ∈ originated := by
      have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈ bgpOrigination r.config p := by
        simp [bgpOrigination, hexpRib]
      obtain ⟨zs, hzs⟩ := collect_each horig hmem
      cases hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? with
      | none => rw [hpol] at hredL; cases hredL
      | some pol =>
        simp only [hpol] at hredL
        cases hy : Bgp.redistribute r.config p pol .redistribute Cr with
        | error _ => rw [hy] at hredL; cases hredL
        | ok o =>
          cases o with
          | none => rw [hy] at hredL; cases hredL
          | some y =>
            rw [hy] at hredL
            have hyL : y = Lr := by simpa using hredL
            subst hyL
            refine collect_mem horig hmem hzs ?_
            simp only [hpol] at hzs
            exact collect_mem hzs (x := Cr) (Array.mem_toList_iff.mpr hCmain) (zs := #[Lr])
              (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
    obtain ⟨y, hy, hyk⟩ := localBest_key p hLorig
    have hyn : y.network = dst := by
      have := congrArg Prod.fst hyk; simp only [lkey] at this; rw [this, hLnet]
    have hyL := honly y (mem_localBest hy) hyn
    subst hyL
    obtain ⟨y', hy', hy'k⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
      (Array.mem_append_left _ (Array.mem_append_left _ hy))
    rw [h] at hy'
    have hy'n : y'.network = dst := by
      have := congrArg Prod.fst hy'k; simp only [sourceKey] at this; rw [this, hLnet]
    rcases hU12' y' (hfitsDst y' hy' hy'n) hy'n with rfl | rfl
    · exact absurd hy'k (by simpa [sourceKeyB, sourceKey] using hsk)
    · exact hy'
  have hwin := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (X 12).main)
    (old := (X 12).bgp) (p := dst) (S := fun c => c = Lr) ⟨Lr, hLc, hLnet, rfl⟩ (by
      intro c hc hcn hcs s _ _ hss igp arr
      subst hss
      rcases hU12' c (hfitsDst c hc hcn) hcn with rfl | rfl
      · rw [Bgp.comparePreference_eq_prefCmp _ igp arr _ _ (by rw [hlocB, Bool.not_eq_true'] at hloc1; simp only [hloc1]; decide) (by omega),
          Bgp.comparePreference_eq_prefCmp _ igp arr _ _ (by rw [hlocB, Bool.not_eq_true'] at hloc2; simp only [hloc2]; decide) (by omega)]
        exact ⟨hpc1, hpc2⟩
      · exact absurd rfl hcs)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := Rib.ofRoutes (X 12).main)
    (old := (X 12).bgp) hLc
  have hbL := hwin b hb (hbn.trans hLnet)
  subst hbL
  rw [← hbest] at hb
  refine ⟨⟨Lr, hb, hLnet, hfitsDst Lr hLc hLnet, by simp [bnd], hLbgp, Or.inl ?_⟩, ?_⟩
  · rw [← hr] at hexpRib; simp [hexpRib, hLrf]
  · intro x _ _; simp [bnd]

end FatTreeTrial
