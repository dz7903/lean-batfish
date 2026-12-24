import experiments.fattree.runs.trial.Update

/-!
# Updates that select a route for the destination

`edge0_0` selects the destination once it has updated twice (`good_update_origin`); another
router selects it when it updates after its parent of a lower level does
(`good_update_child`).
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

theorem good_update_child (i : Fin N.size) (hi : i.val ≠ 12) (Y : Fin N.size → RouterState)
    (h : ∀ k, Inv k (Y k)) (hstart : Started i (Y i))
    (hpar : ∀ k : Fin N.size, lvl k.val < lvl i.val → Good k (Y k)) :
    Good i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  obtain ⟨_, p, hp, _⟩ := bgpFacts i
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  apply good_of_cands i Y h hst hp hc hsel
  obtain ⟨_, _, l, hl, hlvl, hok⟩ := otherFacts i hi
  unfold linkOkB at hok
  have hri : N.routers[i.val]? = some N.routers[i] := by simp
  cases hk : N.routers[l.sender]? with
  | none => simp [hk] at hok
  | some k =>
    simp only [hri, hk, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hok
    obtain ⟨hap, hok⟩ := hok
    obtain ⟨hks, hkk⟩ := Array.getElem?_eq_some_iff.mp hk
    let kf : Fin N.size := ⟨l.sender, hks⟩
    have hkk' : N.routers[kf] = k := hkk
    obtain ⟨b, hb, hbd, hbU, hbnc, hkeep⟩ := hpar kf hlvl
    have hb' := hok b hbU
    simp only [blk, hbd, beq_self_eq_true, Bool.not_true, hbnc, Bool.false_or] at hb'
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
    rw [show N.states Y l.sender = Y kf from states_fin Y kf] at hxs
    obtain ⟨_, pk, hpk, _⟩ := bgpFacts kf
    rw [hkk'] at hpk hkeep
    split at hb'
    · rename_i e he
      split at hb'
      · rename_i z hz
        simp only [Bool.and_eq_true, beq_iff_eq] at hb'
        obtain ⟨hzd, hzres⟩ := hb'
        have he' := exports_mem' hxs hpk hap hb hkeep he
        have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
          rw [index_eq, states_fin]
          exact resolved_of i hstart (h i).2 hzres
        obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs
          (by rw [show N.states Y l.sender = Y kf from states_fin Y kf]; exact hxs) e he' z hz hres
        exact ⟨y, hy, (congrArg (·.1) hyk).trans hzd⟩
      · cases hb'
    · cases hb'

theorem good_update_origin (Y : Fin N.size → RouterState) (h : ∀ k, Inv k (Y k))
    (hstart : Started edgeIdx (Y edgeIdx)) : Good edgeIdx (N.system.update edgeIdx Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq edgeIdx Y
  rw [heq]
  obtain ⟨_, p, hp, _⟩ := bgpFacts edgeIdx
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  apply good_of_cands edgeIdx Y h hst hp hc hsel
  have ho := originB_true
  simp only [originB, Bool.and_eq_true] at ho
  obtain ⟨⟨hbase, _⟩, horig⟩ := ho
  simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbase
  obtain ⟨c, hc', hcd, hcnr⟩ := hbase
  obtain ⟨rs, hmain, hb⟩ := hstart
  obtain ⟨y, hy, hyn⟩ := hb c hc' hcnr
  have hynr : y.nonRouting = false := by
    rw [hmain] at hy; exact nonRouting_of_mainRib hy
  have hyd : y.network = dst := hyn.trans hcd
  have hyU : y ∈ U 12 :=
    (h edgeIdx).1.1 y (Array.mem_append_left _ (Array.mem_append_left _ hy))
      (by simp [InBlock, blk, hyd])
  rw [hp] at horig
  simp only [List.any_eq_true] at horig
  obtain ⟨⟨name, mech⟩, hnm, hpol⟩ := horig
  split at hpol
  · rename_i pol hpol'
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hpol
    rcases hpol y hyU with (h1 | h1) | h1
    · simp [blk, hyd] at h1
    · rw [hynr] at h1; cases h1
    · split at h1
      · rename_i w hw
        have hy' : y ∈ (N.states Y N.routers[edgeIdx].index).main := by
          rw [index_eq, states_fin]; exact hy
        obtain ⟨y', hy'c, hy'n⟩ := bgpCandidates_originated hc hnm hpol' hy' hw
        exact ⟨y', hy'c, hy'n.trans (beq_iff_eq.mp h1)⟩
      · cases h1
  · cases hpol

end FatTree.Guarded.K4.Trial
