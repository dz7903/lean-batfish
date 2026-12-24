import experiments.fattree.runs.trial.Basic

/-! One router's update. -/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model

variable {N : Network}

theorem main_form (hs : c_simple N = true) (hm : c_misc N = true) (i : Fin N.size)
    {X : Nat → RouterState} {st : RouterState}
    (h : N.routers[i].step N.routers X #[] = .ok st) :
    st.main = mainRib (N.routers[i].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨ho, hi, hcs, hgen, _⟩ := simple_at hs i
  obtain ⟨_, _, _, _, _, _, ⟨p, hp, _, hmp⟩, _⟩ := misc_at hm i
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, _, hstat, hgens, _, _, hmain⟩ := step_parts h
  have h1 : ospfRes = (#[], #[], #[], #[], #[]) := by
    unfold Router.ospfStep at hospf; rw [ho] at hospf
    simp [pure, Except.pure] at hospf; exact hospf.symm
  have h2 : isisRes = (#[], #[], #[]) := by
    unfold Router.isisStep at hisis; rw [hi] at hisis
    simp [pure, Except.pure] at hisis; exact hisis.symm
  have h3 : stat = #[] := by
    unfold Router.activeStatics at hstat; rw [hcs] at hstat
    simp [Router.collect, pure, Except.pure] at hstat; exact hstat
  have h4 : gens = #[] := by
    unfold Router.generated at hgens; rw [hgen] at hgens
    simp [pure, Except.pure] at hgens; exact hgens
  rw [hmain, h1, h2, h3, h4, hp]
  simp [exposed, hmp]


theorem bgp_sel (hm : c_misc N = true) (i : Fin N.size)
    {X : Nat → RouterState} {st : RouterState}
    (h : N.routers[i].step N.routers X #[] = .ok st) :
    ∃ p cands, N.routers[i].bgp = some p ∧
      N.routers[i].bgpCandidates N.routers p X (X N.routers[i].index)
        (Rib.ofRoutes (X N.routers[i].index).main) #[] = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X N.routers[i].index).main)
        (X N.routers[i].index).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, ⟨p, hp, _, _⟩, _⟩ := misc_at hm i
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, he⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨p, cands, hp, hc, by rw [← he]⟩

theorem best_network {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {x : Route}
    (hx : x ∈ (selectBgp st main old cands).2) :
    bestAt st main old cands x.network = some x := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  have hn := (arrivalOrder_network (mem_keepBest (mem_bestPath hp))).2
  rw [hn]; exact hp

theorem best_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {x y : Route}
    (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  have h1 := best_network hx
  have h2 := best_network hy
  rw [hn, h2] at h1
  exact (Option.some.inj h1).symm

theorem cands_admin (hm : c_misc N = true) (i : Fin N.size) {p : BgpProcess}
    (hp : N.routers[i].bgp = some p) {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route}
    (h : N.routers[i].bgpCandidates N.routers p X old oldMain #[] = .ok cands) :
    ∀ y ∈ cands, y.nonRouting = false → 20 ≤ y.admin := by
  obtain ⟨_, hka, hann, hext, _, _, ⟨p', hp', hagg, _⟩, hl⟩ := misc_at hm i
  rw [hp] at hp'; cases hp'
  refine bgpCandidates_admin h hka hann hagg ?_ ?_
  · intro e he; rw [hext] at he; simp at he
  · intro l hlm; exact hl l hlm

theorem best_admin (hm : c_misc N = true) (i : Fin N.size)
    {X : Nat → RouterState} {st : RouterState}
    (h : N.routers[i].step N.routers X #[] = .ok st) :
    ∀ b ∈ st.bgpBest, b.nonRouting = false → 20 ≤ b.admin := by
  obtain ⟨p, cands, hp, hc, hb⟩ := bgp_sel hm i h
  intro b hbm hnr
  rw [hb] at hbm
  exact cands_admin hm i hp hc b (mem_selectBgp (Or.inr hbm)) hnr


/-! ## The invariant: routes for the destination are among `UDf` -/

abbrev Inv (N : Network) (Y : Fin N.size → RouterState) : Prop :=
  ∀ k : Fin N.size, KeepsBlock blkD (UDf k.val) (Y k)

theorem keeps_states {Y : Fin N.size → RouterState} (hP : Inv N Y) :
    ∀ n, KeepsBlock blkD (UDf n) (N.states Y n) := by
  intro n
  unfold Network.states
  split
  · exact hP ⟨n, ‹_›⟩
  · exact keepsBlock_empty

theorem upd (hstep : N.stepCheck = true) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update i Y #[] = st :=
  update_ok N hstep i Y #[] (by simp)

theorem step_keeps (hidx : c_index N = true) (hblk : c_blockD N = true) (i : Fin N.size)
    {Y : Fin N.size → RouterState} (hP : Inv N Y) {st : RouterState}
    (h : N.routers[i].step N.routers (N.states Y) #[] = .ok st) :
    KeepsBlock blkD (UDf i.val) st := by
  have := step_block (block := blkD) (U := UDf) (menu := noMenu) h (all_at hblk i)
    (keeps_states hP _) (by simp) (fun l _ => keeps_states hP _) (fun l _ => keeps_states hP _)
    (fun l _ => keeps_states hP _)
  rwa [index_eq hidx] at this

/-! ## Next hops resolve after an update -/

abbrev Res (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  ∀ ip ∈ needIp N.routers[i], Bgp.resolvable (Rib.ofRoutes x.main) ip = true

theorem res_of_step (hs : c_simple N = true) (hm : c_misc N = true) (hbase : c_base N = true)
    (i : Fin N.size) {X : Nat → RouterState} {st : RouterState}
    (h : N.routers[i].step N.routers X #[] = .ok st) : Res N i st := by
  intro ip hip
  have hb := all_at hbase i
  simp only [Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true'] at hb
  obtain ⟨⟨_, hneed⟩, hfwd⟩ := hb
  obtain ⟨y0, hy0, hc0⟩ := hneed ip hip
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc0
  obtain ⟨⟨⟨hnr0, _⟩, had0⟩, hnet0⟩ := hc0
  rw [main_form hs hm i h]
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := N.routers[i].base ++ st.bgpBest.filter (!·.nonRouting))
    ⟨y0, Array.mem_append_left _ hy0, rfl, hnr0⟩
  have hmin := mainRib_min hy y0 (Array.mem_append_left _ hy0) hyn.symm hnr0
  have hya : y.admin = 0 := by omega
  have hf : y.nonForwarding = false := by
    rcases Array.mem_append.mp (mem_mainRib hy) with hyb | hyb
    · have := hfwd y hyb
      simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with h' | h'
      · exact absurd hya h'
      · exact h'
    · have ⟨hyb, hynr⟩ := Array.mem_filter.mp hyb
      have := best_admin hm i h y hyb (by simpa using hynr)
      omega
  exact resolvable_mainRib hy hf (len := 31) (by decide) (by rw [hyn, hnet0]; rfl)


/-! ## A router that has a candidate for the destination selects one, and can send it -/

abbrev HasDst (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, candB b = true ∧ b ∈ UDf i.val ∧
    ((Rib.ofRoutes x.main).isActive b = true ∨ selfB b = true)

theorem hasDst_of_cand (hidx : c_index N = true) (hblk : c_blockD N = true)
    (hs : c_simple N = true) (hm : c_misc N = true) (hsel : c_sel N = true) (i : Fin N.size)
    {Y : Fin N.size → RouterState} (hP : Inv N Y) {st : RouterState}
    (h : N.routers[i].step N.routers (N.states Y) #[] = .ok st)
    (hc : ∀ p cands, N.routers[i].bgp = some p →
      N.routers[i].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[i].index)
        (Rib.ofRoutes (N.states Y N.routers[i].index).main) #[] = .ok cands →
      ∃ y ∈ cands, y.network = FatTree.dst) :
    HasDst N i st := by
  obtain ⟨p, cands, hp, hc', hb⟩ := bgp_sel hm i h
  obtain ⟨y, hy, hyn⟩ := hc p cands hp hc'
  obtain ⟨b, hbm, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (old := (N.states Y N.routers[i].index).bgp) hy
  rw [← hb] at hbm
  have hkeep := step_keeps hidx hblk i hP h
  have hbd : b.network = FatTree.dst := by rw [hbn, hyn]
  have hbU : b ∈ UDf i.val :=
    (Every.ofKeeps hkeep).2.2.1 b hbm (show blkD b.network = true by simp [blkD, hbd])
  have hcand : candB b = true := by
    unfold candB
    cases hnr : b.nonRouting
    · have := best_admin hm i h b hbm hnr
      simp [hbd, this]
    · simp [hbd]
  refine ⟨b, hbm, hcand, hbU, ?_⟩
  have hsl := all_at hsel i
  simp only [Bool.or_eq_true, Bool.and_eq_true, Array.all_eq_true'] at hsl
  rw [index_eq hidx] at hsl
  rcases hsl with hA | ⟨hbase, hB⟩
  · right
    have := hA b hbU
    simpa [hcand] using this
  · left
    have hnr : b.nonRouting = false := by
      have := hB b hbU
      simpa [hcand] using this
    have hmem : b ∈ mainRib (N.routers[i].base ++ st.bgpBest.filter (!·.nonRouting)) := by
      apply mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hbm, by simp [hnr]⟩)) hnr
      intro z hz hzn _
      rcases Array.mem_append.mp hz with hz | hz
      · exfalso
        have := outside_of_outsideB (hbase z hz)
        exact this (show blkD z.network = true by simp [blkD, hzn, hbd])
      · have hz := (Array.mem_filter.mp hz).1
        rw [hb] at hz hbm
        exact best_unique hz hbm hzn
    rw [main_form hs hm i h]
    exact isActive_mainRib hmem

end FatTree.Irregular.K20.Sol
