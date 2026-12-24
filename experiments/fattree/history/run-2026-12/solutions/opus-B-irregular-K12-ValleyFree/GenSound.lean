import experiments.fattree.runs.trial.GenChecks

/-!
# The checks give `Hyps`
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree
  IndexedCBGraph

section
variable {N : Network} {U Rr : Nat → Array Route} {e00 : Fin N.size}

theorem all_fin {p : Fin N.size → Bool} (h : (List.finRange N.size).all p = true)
    (i : Fin N.size) : p i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

theorem mem_edgesL {e : Edge N.size Bool} (he : e ∈ edgesL N U Rr e00) :
    e.prem = true ∧ e.concl = true ∧ e.own = [false] ∧ EdgeSpec N U Rr e00 e.src e.dst := by
  simp only [edgesL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
  obtain ⟨v, l, hl, he⟩ := he
  split at he
  · rename_i hlt
    split at he
    · rename_i hok
      cases he
      refine ⟨rfl, rfl, rfl, ?_⟩
      simp only [edgeOkB, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
        Array.all_eq_true', Bool.or_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨hv, hsv⟩, hvb⟩, hkb⟩, hadd⟩, htr⟩ := hok
      have hk : N.routers[l.sender]? = some N.routers[(⟨l.sender, hlt⟩ : Fin N.size)] := by simp
      rw [hk] at hkb htr
      refine ⟨hv, fun h => hsv (by rw [← Fin.val_eq_of_eq h]), l, Array.mem_toList_iff.mp hl, rfl,
        hvb, hkb, hadd, fun x hx hxd hxb => ?_⟩
      have := htr x hx
      rcases this with (h1 | h1) | this
      · simp [hxd] at h1
      · simp [hxb] at h1
      simp only [] at this
      unfold throughB at this
      split at this
      · rename_i ex hex
        split at this
        · rename_i z hz
          exact ⟨ex, z, hex, hz, Array.contains_iff_mem.mp this⟩
        · cases this
      · cases this
    · cases he
  · cases he

theorem hyps_of (h1 : idxB N = true) (h2 : N.stepCheck = true) (h3 : blockB N U = true)
    (h4 : fwdB N = true) (h5 : connB N Rr = true) (h6 : baseB N e00 = true)
    (h7 : uBgpB N U e00 = true) (h8 : mpB N = true) (h9 : ePolB N e00 = true)
    (h10 : eB N U e00 = true) (h11 : vfAllB N U = true) :
    Hyps N U Rr e00 (edgesL N U Rr e00) where
  idx i := by simpa using all_fin h1 i
  step := h2
  block i := all_fin h3 i
  fwd i := all_fin h4 i
  conn v z hz nh hnh := by
    have := Array.all_eq_true'.mp (all_fin h5 v) z hz
    simp only [hnh, List.any_eq_true, List.mem_finRange, true_and, Array.any_eq_true',
      Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    obtain ⟨len, c, hc, hnr, hnet⟩ := this
    exact ⟨len, c, hc, hnr, hnet⟩
  base v c hc hcd := by
    have := Array.all_eq_true'.mp (all_fin h6 v) c hc
    simpa [hcd, and_assoc] using this
  uBgp v hv r hr hrd := by
    have := all_fin h7 v
    simp only [Bool.or_eq_true, beq_iff_eq, hv, false_or, Array.all_eq_true'] at this
    simpa [hrd] using this r hr
  mp v p hp := by
    have := all_fin h8 v
    simp only [hp] at this
    simpa using this
  ePol := by
    unfold ePolB at h9
    split at h9
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, List.any_eq_true] at h9
      obtain ⟨hagg, ⟨name, mech⟩, hmem, h⟩ := h9
      simp only at h
      split at h
      · rename_i pol hpol
        simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨c, hc, hcd, h⟩ := h
        split at h
        · rename_i y hy
          exact ⟨p, hp, hagg, name, mech, pol, c, y, hmem, hpol, hc, hcd, hy⟩
        · cases h
      · cases h
    · cases h9
  eAnn := by
    simp only [eB, Bool.and_eq_true] at h10
    exact Array.isEmpty_iff.mp h10.1.1.1
  eExp := by
    simp only [eB, Bool.and_eq_true] at h10
    exact h10.1.1.2
  eU x hx hxd hdisj := by
    simp only [eB, Bool.and_eq_true, Array.all_eq_true'] at h10
    have := h10.1.2 x hx
    rcases hdisj with h | h <;> simpa [hxd, h] using this
  eRecv l hl k hk := by
    simp only [eB, Bool.and_eq_true, Array.all_eq_true'] at h10
    have := h10.2 l hl
    rw [hk] at this
    exact this
  edges e he := mem_edgesL he
  vf i r hr hrd := by
    have := Array.all_eq_true'.mp (all_fin h11 i) r hr
    simp only [hrd, beq_self_eq_true, Bool.not_true, Bool.false_or] at this
    exact vf_of_vfB this

theorem connected_of_chainsB (h : chainsB N U Rr e00 = true) (v : Fin N.size) :
    Connected (rootsL N e00) (edgesL N U Rr e00) v true := by
  unfold chainsB at h
  have hv := all_fin h v
  have := connected_of_chainsOk (F := []) hv [] (Nat.le_refl _) (by simp)
  simpa using this

/-- **The property** from the checks. -/
theorem valleyFree_of_checks (h1 : idxB N = true) (h2 : N.stepCheck = true)
    (h3 : blockB N U = true) (h4 : fwdB N = true) (h5 : connB N Rr = true)
    (h6 : baseB N e00 = true) (h7 : uBgpB N U e00 = true) (h8 : mpB N = true)
    (h9 : ePolB N e00 = true) (h10 : eB N U e00 = true) (h11 : vfAllB N U = true)
    (h12 : chainsB N U Rr e00 = true) :
    N.system.EventuallyStable (Quiet N) N.init (ValleyFree.Requirement N) :=
  valleyFree_of (hyps_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) (connected_of_chainsB h12)

end

end FatTree.Irregular.K12.Sol
