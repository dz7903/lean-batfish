import experiments.fattree.runs.trial.Defs

/-!
# One router's update, for `reach` (4 pods, `guarded`)

The invariant (`Inv`: the block of the destination and usable routes), the main RIB of a router
that has updated once (`Started`), and what an update gives a router whose parent selects a
route for the destination (`Good`).
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

/-! ## The computed checks -/

theorem indexB_true : indexB = true := by native_decide
theorem stepCheck_true : N.stepCheck = true := by native_decide
theorem blockB_true : blockB = true := by native_decide
theorem fwdB_true : fwdB = true := by native_decide
theorem bgpB_true : bgpB = true := by native_decide
theorem otherB_true : otherB = true := by native_decide
theorem originB_true : originB = true := by native_decide

theorem index_eq (i : Fin N.size) : N.routers[i].index = i.val := by
  have := indexB_true
  simp only [indexB, List.all_eq_true, beq_iff_eq] at this
  exact this i (List.mem_finRange i)

theorem blockCheck (i : Fin N.size) : N.blockRouterCheck blk U menu0 N.routers[i] = true := by
  have := blockB_true
  simp only [blockB, Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

theorem fwdCheck (i : Fin N.size) : fwdRouterB N.routers[i] = true := by
  have := fwdB_true
  simp only [fwdB, Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

theorem bgpFacts (i : Fin N.size) : N.routers[i].announcements = #[] ∧
    ∃ p, N.routers[i].bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false := by
  have := bgpB_true
  simp only [bgpB, Array.all_eq_true'] at this
  have h := this _ (Array.getElem_mem i.isLt)
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at h
  obtain ⟨⟨hann, _⟩, hp⟩ := h
  refine ⟨hann, ?_⟩
  split at hp
  · rename_i p hp'
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at hp
    exact ⟨p, hp', hp.1, hp.2⟩
  · cases hp

/-! ## States as an update reads them -/

def Inv (i : Fin N.size) (x : RouterState) : Prop := KeepsBlock blk (U i.val) x ∧ AllFwd x

theorem states_keeps (Y : Fin N.size → RouterState) (h : ∀ k, Inv k (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact (h _).1
  · exact keepsBlock_empty

theorem states_fwd (Y : Fin N.size → RouterState) (h : ∀ k, Inv k (Y k)) (k : Nat) :
    AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · exact (h _).2
  · simp [AllFwd, RouterState.routes, Every]

theorem states_fin (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  simp [Network.states]

theorem update_eq (i : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update i Y #[] = st :=
  update_ok N stepCheck_true i Y #[] (by simp)

theorem keeps_step (i : Fin N.size) (Y : Fin N.size → RouterState) (h : ∀ k, Inv k (Y k))
    {st : RouterState} (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) :
    KeepsBlock blk (U i.val) st := by
  have := step_block (menu := menu0) hst (blockCheck i) (states_keeps Y h _) (by simp)
    (fun l _ => states_keeps Y h _) (fun l _ => states_keeps Y h _) (fun l _ => states_keeps Y h _)
  rwa [index_eq] at this

theorem inv_update (i : Fin N.size) (Y : Fin N.size → RouterState) (h : ∀ k, Inv k (Y k)) :
    Inv i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  exact ⟨keeps_step i Y h hst, step_fwd hst (fwdCheck i) (states_fwd Y h) (by simp)⟩

/-! ## Started routers -/

/-- The main RIB has a route for the prefix of each routing base route. -/
def Started (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧
    ∀ c ∈ N.routers[i].base, c.nonRouting = false → ∃ y ∈ x.main, y.network = c.network

theorem started_update (i : Fin N.size) (Y : Fin N.size → RouterState) :
    Started i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun c hc hnr => ?_⟩
  rw [hmain]
  exact mainRib_nonempty ⟨c, by simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc)))), rfl, hnr⟩

theorem resolved_of (i : Fin N.size) {x : RouterState} (hS : Started i x) (hF : AllFwd x)
    {z : Route} (hz : resolvedB N.routers[i] z = true) :
    resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold resolvedIn
  unfold resolvedB at hz
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Bool.or_eq_true, beq_iff_eq, Array.any_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at hz
    rcases hz with hz | ⟨j, hj, ⟨hnr, hnet⟩⟩
    · simp [hz]
    · obtain ⟨rs, hmain, hbase⟩ := hS
      obtain ⟨y, hy, hyn⟩ := hbase _ (Array.getElem_mem hj) hnr
      have hf := hF.tables.1 y hy
      rw [hmain] at hy ⊢
      have hnet' : y.network = Prefix.make nh ⟨(N.routers[i].base[j].network.len).val,
          (N.routers[i].base[j].network.len).isLt⟩ := by
        rw [hyn]; exact hnet
      simp [resolvable_mainRib hy hf _ hnet']
  · rfl

/-! ## Routers that select a route for the destination -/

/-- Router `i` selects a route for the destination, one of `U i`, that it sends on. -/
def Good (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, b.network = dst ∧ b ∈ U i.val ∧ NonCand b = false ∧
    ((N.routers[i].config.exportBgpFromBgpRib && (b.bgp.map (·.receivedFrom)) == some .self) = true ∨
      (Rib.ofRoutes x.main).isActive b = true)

theorem otherFacts (i : Fin N.size) (hi : i.val ≠ 12) :
    N.routers[i].base.all (outsideB blk ·.network) = true ∧
    (∀ u ∈ U i.val, blk u.network = true → u.nonRouting = false) ∧
    ∃ l ∈ N.routers[i].bgpLinks, lvl l.sender < lvl i.val ∧ linkOkB i.val l = true := by
  have := otherB_true
  simp only [otherB, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at this
  rcases this i (List.mem_finRange i) with h | ⟨⟨hb, hu⟩, hl⟩
  · exact absurd h hi
  refine ⟨hb, fun u hu' hblk => ?_, ?_⟩
  · simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hu
    rcases hu u hu' with h | h
    · rw [h] at hblk; cases hblk
    · exact h
  · simp only [Array.any_eq_true', Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨l, hl, h1, h2⟩ := hl
    exact ⟨l, hl, h1, h2⟩

theorem good_of_cands (i : Fin N.size) (Y : Fin N.size → RouterState) (h : ∀ k, Inv k (Y k))
    {st : RouterState} (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st)
    {p : BgpProcess} (hp : N.routers[i].bgp = some p) {cands : Array Route}
    (hc : N.routers[i].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[i].index)
      (Rib.ofRoutes (N.states Y N.routers[i].index).main) #[] = .ok cands)
    (hsel : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[i].index).main) (N.states Y N.routers[i].index).bgp cands)
    (hex : ∃ y ∈ cands, y.network = dst) : Good i st := by
  obtain ⟨hann, p', hp', hagg, hmp⟩ := bgpFacts i
  rw [hp] at hp'; cases hp'
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[i].index).main) (N.states Y N.routers[i].index).bgp
      cands).2 := by rw [← hsel]
  have hkeeps := keeps_step i Y h hst
  have hinU : ∀ m ∈ st.bgpBest, m.network = dst → m ∈ U i.val := by
    intro m hm hmd
    exact hkeeps.1 m (Array.mem_append_right _ hm) (by simp [InBlock, blk, hmd])
  have hnc : ∀ m ∈ st.bgpBest, NonCand m = false := by
    intro m hm
    rw [hbest] at hm
    exact bgpCandidates_cand hc hann hagg (mem_selectBgp (Or.inr hm))
  obtain ⟨y, hy, hyd⟩ := hex
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (old := (N.states Y N.routers[i].index).bgp) hy
  rw [← hbest, hyd] at *
  by_cases hi : i.val = 12
  · -- `edge0_0`: what it selects it originated.
    refine ⟨b, hb, hbn, hinU b hb hbn, hnc b hb, Or.inl ?_⟩
    have := originB_true
    simp only [originB, Bool.and_eq_true] at this
    have hall := this.1.2
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hall
    have hi' : edgeIdx = i := Fin.ext hi.symm
    subst hi'
    rcases hall b (hinU b hb hbn) with (h1 | h1) | h1
    · simp [blk, hbn] at h1
    · rw [hnc b hb] at h1; cases h1
    · exact h1
  · obtain ⟨hbase, hnr, _⟩ := otherFacts i hi
    obtain ⟨others, hout, hmain⟩ := step_main_block (menu := menu0) hst (blockCheck i) hbase
      (states_keeps Y h _) (fun l _ => states_keeps Y h _) (fun l _ => states_keeps Y h _)
    simp only [hp, exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
    have hbnr := hnr b (hinU b hb hbn) (by simp [blk, hbn])
    obtain ⟨m, hm, hmd⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
      ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
    have hmo := mem_of_mainRib hm
    rcases Array.mem_append.mp hmo with hmo | hmo
    · exact absurd (by simp [InBlock, blk, hmd]) (hout m hmo)
    · have hmb := (Array.mem_filter.mp hmo).1
      refine ⟨m, hmb, hmd, hinU m hmb hmd, hnc m hmb, Or.inr ?_⟩
      rw [hmain]
      exact isActive_mainRib hm

end FatTree.Guarded.K4.Trial
