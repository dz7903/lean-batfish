import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Step

/-!
# The facts follow from the checks
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model FatTree

theorem range_all {n : Nat} {f : Nat → Bool} (h : (List.range n).all f = true) :
    ∀ i, i < n → f i = true := by
  intro i hi
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem getElem!_eq {N : Network} {i : Nat} (h : i < N.size) : N.routers[i]! = N.routers[i] := by
  simp [h]

theorem facts_of (N : Network) (h : allChecksN N = true) : Facts N := by
  simp only [allChecksN, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hstep, hblock⟩, hfwd⟩, hidx⟩, hbgp⟩, hnoself⟩, hnon⟩, he00⟩, _⟩ := h
  simp only [chkE00, Bool.and_eq_true, decide_eq_true_eq] at he00
  obtain ⟨⟨⟨⟨⟨⟨hlt, hbase⟩, hcblk⟩, hcnr⟩, he00U⟩, horig⟩, hadmin⟩ := he00
  have hr : N.routers[e00]! = N.routers[e00]'hlt := getElem!_eq hlt
  rw [hr] at hbase
  unfold origOK at horig
  unfold adminOK at hadmin
  simp only [hr] at horig hadmin
  exact {
    step := hstep
    block := Array.all_eq_true'.mp hblock
    fwd := Array.all_eq_true'.mp hfwd
    idx := fun i hi => by
      have := range_all hidx i hi
      rw [getElem!_eq hi] at this
      simpa using this
    bgp := fun r hr => by
      have := Array.all_eq_true'.mp hbgp r hr
      split at this
      · rename_i p hp
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        exact ⟨p, hp, this.1, this.2⟩
      · cases this
    noSelf := fun i hi l hl => by
      have := range_all hnoself i hi
      rw [getElem!_eq hi] at this
      have := Array.all_eq_true'.mp this l hl
      simpa using this
    nonE00 := fun i hi hne => by
      have := range_all hnon i hi
      rw [getElem!_eq hi] at this
      simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true,
        Bool.not_eq_true'] at this
      obtain ⟨⟨hb, hu⟩, hc⟩ := this
      refine ⟨hb, fun x hx hxb => ?_, fun hC => ?_⟩
      · have := Array.all_eq_true'.mp hu x hx
        simpa [hxb] using this
      · rw [Array.contains_iff_mem.mpr hC] at hc
        cases hc
    e00Lt := hlt
    cBase := Array.contains_iff_mem.mp hbase
    cBlk := hcblk
    cNR := by simpa using hcnr
    e00U := fun x hx hxb => by
      have := Array.all_eq_true'.mp he00U x hx
      simp only [hxb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq] at this
      exact this
    orig := by
      split at horig
      · rename_i p hp
        refine ⟨p, hp, ?_⟩
        obtain ⟨nm, hnm, hok⟩ := List.any_eq_true.mp horig
        refine ⟨nm, hnm, ?_⟩
        split at hok
        · rename_i pol hpol
          refine ⟨pol, hpol, ?_⟩
          split at hok
          · rename_i y hy
            exact ⟨y, hy, by simpa using hok⟩
          · cases hok
        · cases hok
      · cases horig
    admin := fun p hp => by
      rw [hp] at hadmin
      simp only [Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq, beq_iff_eq,
        Array.isEmpty_iff] at hadmin
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hadmin
      exact ⟨h1, h2, h3, h4, h5, h6⟩ }

end FatTree.Guarded.K20.Trial
