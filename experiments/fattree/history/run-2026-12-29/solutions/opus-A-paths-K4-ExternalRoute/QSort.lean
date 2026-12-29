import Lean

/-! # `Array.qsort` permutes its input

The helpers of `Array.qsort` are private in core; `privConst%` refers to them by their
private names (it only builds a constant that already exists). -/

namespace FatTree.Paths.K4.Trial

open Lean Elab Term in
elab "privConst% " id:ident : term => do
  let n := Name.mkNum `_private.Init.Data.Array.QSort.Basic 0 ++ id.getId
  let some ci := (← getEnv).find? n | throwError "not found {n}"
  return mkConst n (ci.levelParams.map fun _ => Level.zero)

theorem loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n)
    (pivot : α) : ∀ (d : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k)
    (w : k ≤ hi), hi - k = d →
    ((privConst% Array.qpartition.loop) lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  intro d
  induction d with
  | zero =>
    intro as i k ilo ik w hd
    rw [(privConst% Array.qpartition.loop.eq_def)]
    have : ¬ k < hi := by omega
    simp only [this, dite_false]
    exact Vector.swap_perm (by omega) (by omega)
  | succ d ih =>
    intro as i k ilo ik w hd
    rw [(privConst% Array.qpartition.loop.eq_def)]
    have h : k < hi := by omega
    simp only [h, dite_true]
    split
    · exact (ih _ _ _ _ _ _ (by omega)).trans (Vector.swap_perm (by omega) (by omega))
    · exact ih _ _ _ _ _ _ (by omega)

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  refine (loop_perm _ _ _ _ _ _ _ _ _ _ _ _ rfl).trans ?_
  have hs : ∀ (v : Vector α n) (c : Bool) (i j : Nat) (hi : i < n) (hj : j < n),
      (if c = true then v.swap i j hi hj else v).Perm v := by
    intro v c i j hi hj
    split
    · exact Vector.swap_perm hi hj
    · exact Vector.Perm.refl _
  exact (hs _ _ _ _ _ _).trans ((hs _ _ _ _ _ _).trans (hs _ _ _ _ _ _))

theorem sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} : ∀ (d : Nat) (as : Vector α n)
    (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), hi - lo ≤ d →
    ((privConst% Array.qsort.sort) lt as lo hi w hlo hhi).Perm as := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro as lo hi w hlo hhi hd
    rw [(privConst% Array.qsort.sort.eq_def)]
    split
    · rename_i h1
      split
      · rename_i mid hmid as' hq
        have hp := qpartition_perm as lt lo hi w hlo hhi
        rw [hq] at hp
        split
        · exact hp
        · rename_i h2
          have h1' := ih (mid - lo) (by omega) as' lo mid (by omega) hlo (by omega) (Nat.le_refl _)
          refine Vector.Perm.trans (ih (hi - (mid + 1)) (by omega) _ (mid + 1) hi (by omega)
            (by omega) hhi (Nat.le_refl _)) (h1'.trans hp)
    · exact Vector.Perm.refl _

theorem mem_qsort {α : Type} (lt : α → α → Bool) (as : Array α) (x : α) :
    x ∈ as.qsort lt ↔ x ∈ as := by
  unfold Array.qsort
  split
  · rfl
  · rename_i h
    have hp := sort_perm lt _ as.toVector (min 0 (as.size - 1))
      (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1))) (by omega) (by omega)
      (by omega) (Nat.le_refl _)
    have hm := hp.mem_iff (a := x)
    simp only [← Vector.mem_toArray_iff] at hm
    simpa using hm

end FatTree.Paths.K4.Trial
