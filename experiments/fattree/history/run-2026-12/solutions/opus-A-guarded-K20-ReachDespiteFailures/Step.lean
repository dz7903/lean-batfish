import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Generic

/-!
# One update: invariants and progress

Stated for any network `N` with the facts the checks give, so that nothing here evaluates the
concrete network.
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree FatTree.Trial

/-- The facts about the network that the checks establish. -/
structure Facts (N : Network) : Prop where
  step : N.stepCheck = true
  block : ∀ r ∈ N.routers, N.blockRouterCheck blk U menu r = true
  fwd : ∀ r ∈ N.routers, fwdRouterB r = true
  idx : ∀ i (h : i < N.size), N.routers[i].index = i
  bgp : ∀ r ∈ N.routers, ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
    r.config.exportBgpFromBgpRib = true
  noSelf : ∀ i (h : i < N.size), ∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i
  nonE00 : ∀ i (h : i < N.size), i ≠ e00 → N.routers[i].base.all (outsideB blk ·.network) = true ∧
    (∀ x ∈ U i, blk x.network = true → x.nonRouting = false) ∧ Cdef ∉ U i
  e00Lt : e00 < N.size
  cBase : Cdef ∈ (N.routers[e00]'e00Lt).base
  cBlk : blk Cdef.network = true
  cNR : Cdef.nonRouting = false
  e00U : ∀ x ∈ U e00, blk x.network = true →
    (x.bgp.map (·.receivedFrom) = some .self ∧ x.nonRouting = true) ∨ x = Cdef
  orig : ∃ p, (N.routers[e00]'e00Lt).bgp = some p ∧
    ∃ nm ∈ bgpOrigination (N.routers[e00]'e00Lt).config p, ∃ pol,
      nm.1.bind (N.routers[e00]'e00Lt).config.routingPolicies.find? = some pol ∧
      ∃ y, Bgp.redistribute (N.routers[e00]'e00Lt).config p pol nm.2 Cdef = .ok (some y) ∧
        y.network = dst
  admin : ∀ p, (N.routers[e00]'e00Lt).bgp = some p →
    (N.routers[e00]'e00Lt).config.keepsAdmin = true ∧ (N.routers[e00]'e00Lt).announcements = #[] ∧
    p.aggregates = #[] ∧
    (∀ e ∈ (N.routers[e00]'e00Lt).externalPeers,
      1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) ∧
    (∀ l ∈ (N.routers[e00]'e00Lt).bgpLinks,
      1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) ∧
    Cdef.admin = 0

/-- The invariant of every router. -/
def Inv (i : Nat) (x : RouterState) : Prop := KeepsBlock blk (U i) x ∧ AllFwd x

/-- The router has updated: its main RIB is built, with a route for each of its own networks. -/
def Upd (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  (∃ rs, x.main = mainRib rs) ∧
    ∀ c ∈ N.routers[i].base, c.nonRouting = false → ∃ y ∈ x.main, y.network = c.network

/-- The router selects a route for the destination that it sends on. -/
def Good (x : RouterState) : Prop :=
  ∃ y ∈ x.bgpBest, y.network = dst ∧ y ≠ Cdef ∧
    ((∃ rs, x.main = mainRib rs ∧ y ∈ x.main) ∨ y.bgp.map (·.receivedFrom) = some .self)

theorem blk_dst : blk dst = true := by simp [blk]

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem states_val {N : Network} (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

theorem states_inv {N : Network} {Y : Fin N.size → RouterState} (hY : ∀ j : Fin N.size, Inv j.val (Y j)) :
    ∀ m, Inv m (N.states Y m) := by
  intro m
  show Inv m (if h : m < N.size then Y ⟨m, h⟩ else {})
  by_cases h : m < N.size
  · rw [dif_pos h]; exact hY ⟨m, h⟩
  · rw [dif_neg h]; exact ⟨keepsBlock_empty, allFwd_empty⟩

theorem quiet_input : ∀ a ∈ (#[] : Input), a.2.nextHopIp?.isSome = true := by simp

theorem inv_update {N : Network} (F : Facts N) {Y : Fin N.size → RouterState}
    (hY : ∀ j : Fin N.size, Inv j.val (Y j)) (i : Fin N.size) :
    Inv i.val (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_ok N F.step i Y #[] quiet_input
  rw [heq]
  have hidx : N.routers[i].index = i.val := F.idx i i.isLt
  have hs := states_inv hY
  constructor
  · have := step_block (U := U) (menu := menu) hst (F.block _ (Array.getElem_mem _))
      (by rw [hidx]; exact (hs _).1) (by simp)
      (fun l _ => (hs _).1) (fun l _ => (hs _).1) (fun l _ => (hs _).1)
    rwa [hidx] at this
  · exact step_fwd hst (F.fwd _ (Array.getElem_mem _)) (fun k => (hs k).2) (by simp)

theorem upd_update {N : Network} (F : Facts N) (Y : Fin N.size → RouterState) (i : Fin N.size) :
    Upd N i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_ok N F.step i Y #[] quiet_input
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨⟨_, hmain⟩, fun c hc hnr => ?_⟩
  rw [hmain]
  apply mainRib_nonempty
  exact ⟨c, by simp; exact Or.inl hc, rfl, hnr⟩


theorem routerOk {N : Network} (F : Facts N) (i : Fin N.size) :
    RouterOk N.routers (fun c => Policy.defaultNames c) N.routers[i] := by
  apply routerOk_of
  have := F.step
  simp only [Network.stepCheck, Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

theorem inv_fits {k : Nat} {x : RouterState} (h : Inv k x) {y : Route} (hy : y ∈ x.bgpBest)
    (hn : y.network = dst) : y ∈ U k :=
  (Every.ofKeeps h.1).2.2.1 y hy (by show blk y.network = true; rw [hn]; exact blk_dst)

/-- What router `i` receives over a working link from a good neighbor `k` gives it a candidate
for the destination. -/
theorem cand_of_good {N : Network} (F : Facts N) {Y : Fin N.size → RouterState}
    (hY : ∀ j : Fin N.size, Inv j.val (Y j)) (i k : Fin N.size) (hupd : Upd N i (Y i))
    (hk : Good (Y k)) (hhop : hopOK N i.val k.val = true) {p : BgpProcess}
    (hp : N.routers[i].bgp = some p) {cands : Array Route}
    (hcands : N.routers[i].bgpCandidates N.routers p (N.states Y) (Y i)
      (Rib.ofRoutes (Y i).main) #[] = .ok cands) :
    ∃ c ∈ cands, c.network = dst := by
  obtain ⟨y, hyb, hyn, hyC, hkeep⟩ := hk
  have hyU := inv_fits (hY k) hyb hyn
  -- The link and the check of the hop.
  unfold hopOK at hhop
  rw [Array.getElem?_eq_getElem i.isLt, Array.getElem?_eq_getElem k.isLt] at hhop
  simp only [] at hhop
  split at hhop
  case h_2 => cases hhop
  rename_i l hl
  have hlmem := Array.mem_of_find?_eq_some hl
  have hlk : l.sender = k.val := by simpa using Array.find?_some hl
  have hall := Array.all_eq_true'.mp hhop y hyU
  have hblk : blk y.network = true := by rw [hyn]; exact blk_dst
  have hyC' : (y == Cdef) = false := by simpa using hyC
  simp only [hblk, hyC', Bool.not_true, Bool.false_or] at hall
  unfold hopRoute at hall
  split at hall
  case h_2 => cases hall
  rename_i e he
  split at hall
  case h_2 => cases hall
  rename_i z hz
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  obtain ⟨hzn, hnh⟩ := hall
  -- The neighbor's exports.
  have hk' : N.routers[l.sender]? = some (N.routers[k.val]'k.isLt) := by
    rw [hlk]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hlmem hk'
  obtain ⟨k'', hk'', hex⟩ := (routerOk F i).bgpLinks l hlmem
  rw [hk'] at hk''
  cases hk''
  have hap := hex.noAddPath
  obtain ⟨pk, hpk, _, hfb⟩ := F.bgp _ (Array.getElem_mem (i := k.val) k.isLt)
  have hsk : N.states Y l.sender = Y k := by rw [hlk]; exact states_val Y k
  have hxs0 := hxs
  rw [hsk] at hxs
  have hexs : e ∈ xs := by
    rcases hkeep with ⟨rs, hm, hym⟩ | hself
    · refine exports_mem hxs hpk hap hyb ?_ he
      rw [hm]; exact isActive_mainRib (hm ▸ hym)
    · exact exports_mem_self hxs hpk hap hyb hfb hself he
  -- The next hop resolves.
  have hres : resolvedIn (Rib.ofRoutes (Y i).main) z = true := by
    unfold resolvedIn
    unfold nhOK at hnh
    split
    · rename_i nh hnhz
      rw [hnhz] at hnh
      simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hnh
      obtain ⟨c, hc, ⟨⟨hcnr, hcnf⟩, hcn⟩⟩ := hnh
      obtain ⟨⟨rs, hm⟩, hb⟩ := hupd
      obtain ⟨w, hw, hwn⟩ := hb c hc hcnr
      have hwf : w.nonForwarding = false := (hY i).2.tables.1 w hw
      rw [hm] at hw ⊢
      rw [resolvable_mainRib hw hwf c.network.len.isLt (by rw [hwn]; exact hcn)]
      simp
    · rfl
  obtain ⟨c, hc, hkey⟩ := (bgpCandidates_mem hcands).2 l hlmem _ hk' xs hxs0 e hexs z hz hres
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hkey
  simp only [sourceKey] at this
  rw [this, hzn]


theorem nonRouting_of_mainRib {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

/-- A router other than `edge0_0` that reads a good neighbor over a working link becomes good. -/
theorem good_update {N : Network} (F : Facts N) {Y : Fin N.size → RouterState}
    (hY : ∀ j : Fin N.size, Inv j.val (Y j)) (i k : Fin N.size) (hi : i.val ≠ e00)
    (hupd : Upd N i (Y i)) (hk : Good (Y k)) (hhop : hopOK N i.val k.val = true) :
    Good (N.system.update i Y #[]) := by
  have hinv := inv_update F hY i
  obtain ⟨st, hst, heq⟩ := update_ok N F.step i Y #[] quiet_input
  rw [heq] at hinv ⊢
  obtain ⟨p, hp, hmp, _⟩ := F.bgp _ (Array.getElem_mem (i := i.val) i.isLt)
  have hp' : N.routers[i].bgp = some p := hp
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  have hidx : N.routers[i].index = i.val := F.idx i i.isLt
  rw [hidx, states_val] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp' hbgp
  obtain ⟨c, hc, hcn⟩ := cand_of_good F hY i k hupd hk hhop hp' hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hc
  have hbest := congrArg Prod.snd hsel
  simp only [] at hbest
  rw [← hbest] at hb
  obtain ⟨hbase, hnr, hnC⟩ := F.nonE00 i i.isLt hi
  have hs := states_inv hY
  obtain ⟨others, hoth, hmain⟩ := step_main_block (U := U) (menu := menu) hst
    (F.block _ (Array.getElem_mem _)) hbase (by rw [hidx]; exact (hs _).1)
    (fun l _ => (hs _).1) (fun l _ => (hs _).1)
  rw [hp'] at hmain
  simp only [] at hmain
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  rw [hexp] at hmain
  have hbd : b.network = dst := hbn.trans hcn
  have hbU := inv_fits hinv hb hbd
  have hbnr := hnr b hbU (by rw [hbd]; exact blk_dst)
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ st.main, y.network = dst := by
    rw [hmain]; apply mainRib_nonempty; exact ⟨b, by simp [hb, hbnr], hbd, hbnr⟩
  have hy' := hy
  rw [hmain] at hy'
  rcases Array.mem_append.mp (mem_mainRib hy') with ho | hf
  · exact absurd (by show blk y.network = true; rw [hyn]; exact blk_dst) (hoth y ho)
  · have hyb := (Array.mem_filter.mp hf).1
    refine ⟨y, hyb, hyn, ?_, Or.inl ⟨_, hmain, hy⟩⟩
    intro hyC
    exact hnC (hyC ▸ inv_fits hinv hyb hyn)

/-- `edge0_0`, once it has updated, selects its own route for the destination. -/
theorem good_update_e00 {N : Network} (F : Facts N) {Y : Fin N.size → RouterState}
    (hY : ∀ j : Fin N.size, Inv j.val (Y j)) (hupd : Upd N ⟨e00, F.e00Lt⟩ (Y ⟨e00, F.e00Lt⟩)) :
    Good (N.system.update ⟨e00, F.e00Lt⟩ Y #[]) := by
  have hinv := inv_update F hY ⟨e00, F.e00Lt⟩
  obtain ⟨st, hst, heq⟩ := update_ok N F.step ⟨e00, F.e00Lt⟩ Y #[] quiet_input
  rw [heq] at hinv ⊢
  obtain ⟨p, hp, nm, hnm, pol, hpol, y0, hy0, hy0n⟩ := F.orig
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  have hidx : (N.routers[e00]'F.e00Lt).index = e00 := F.idx e00 F.e00Lt
  have hsv := states_val Y ⟨e00, F.e00Lt⟩
  simp only [] at hsv
  change Router.bgpStep N.routers (N.routers[e00]'F.e00Lt) (N.states Y)
    (N.states Y (N.routers[e00]'F.e00Lt).index)
    (Rib.ofRoutes (N.states Y (N.routers[e00]'F.e00Lt).index).main) #[] = _ at hbgp
  rw [hidx, hsv] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  -- The connected route is in the main RIB it reads.
  have hCmain : Cdef ∈ (Y ⟨e00, F.e00Lt⟩).main := by
    obtain ⟨⟨rs, hm⟩, hb⟩ := hupd
    obtain ⟨w, hw, hwn⟩ := hb Cdef F.cBase F.cNR
    have hwU : w ∈ U e00 := (Every.ofKeeps (hY ⟨e00, F.e00Lt⟩).1).1 w hw
      (by show blk w.network = true; rw [hwn]; exact F.cBlk)
    have hwnr : w.nonRouting = false := nonRouting_of_mainRib (hm ▸ hw)
    rcases F.e00U w hwU (by rw [hwn]; exact F.cBlk) with ⟨_, h⟩ | h
    · rw [hwnr] at h; cases h
    · exact h ▸ hw
  -- A candidate for the destination: its own route.
  have hcands' := hcands
  unfold Router.bgpCandidates at hcands
  obtain ⟨originated, horig, h⟩ := bind_ok hcands
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hy0o : y0 ∈ originated := by
    have hnm' : nm ∈ (if (N.routers[e00]'F.e00Lt).config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    refine collect_mem horig hnm' hzs ?_
    obtain ⟨nm1, nm2⟩ := nm
    simp only [] at hzs hpol
    rw [hpol] at hzs
    simp only [] at hzs
    refine collect_mem hzs (x := Cdef) (Array.mem_toList_iff.mpr hCmain) (zs := #[y0]) ?_ (by simp)
    simp [hy0, bind, Except.bind, pure, Except.pure]
  obtain ⟨y1, hy1, hy1n⟩ := localBest_net p originated hy0o
  obtain ⟨c, hc, hkey⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  have hcn : c.network = dst := by
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this, hy1n, hy0n]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y ⟨e00, F.e00Lt⟩).main) (old := (Y ⟨e00, F.e00Lt⟩).bgp) hc
  have hbc := mem_selectBgp (Or.inr hb)
  have hbest := congrArg Prod.snd hsel
  simp only [] at hbest
  rw [← hbest] at hb
  have hbd : b.network = dst := hbn.trans hcn
  have hbU := inv_fits hinv hb hbd
  obtain ⟨hka, hann, hagg, hext, hlink, hCadm⟩ := F.admin p hp
  have hadm := bgpCandidates_admin hcands' hka hann hagg hext hlink
  rcases F.e00U b hbU (by rw [hbd]; exact blk_dst) with ⟨hself, hbnr⟩ | hbC
  · refine ⟨b, hb, hbd, ?_, Or.inr hself⟩
    intro hbC; rw [hbC, F.cNR] at hbnr; cases hbnr
  · have := hadm b hbc (by rw [hbC]; exact F.cNR)
    rw [hbC, hCadm] at this
    cases this

end FatTree.Guarded.K20.Trial
