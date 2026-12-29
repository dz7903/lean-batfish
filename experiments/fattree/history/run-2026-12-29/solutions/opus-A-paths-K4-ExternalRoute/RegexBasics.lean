import Lean
import LeanBatfish

/-! # First facts about `Regex.ends`

The helpers of the matcher are private; `rxPriv%` refers to them by their private names (it
only builds the existing constant), and their equations hold by `rfl`. -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish

open Lean Elab Term in
elab "rxPriv% " id:ident : term => do
  let n := Name.mkNum `_private.LeanBatfish.Data.Regex 0 ++ id.getId
  let some ci := (← getEnv).find? n | throwError "not found {n}"
  return mkConst n (ci.levelParams.map fun _ => Level.zero)

deriving instance DecidableEq for LeanBatfish.Regex

theorem ins_cons (y : Nat) (ys : List Nat) (x : Nat) :
    (rxPriv% LeanBatfish.Regex.insertSorted) (y :: ys) x =
      if x < y then x :: y :: ys else if x == y then y :: ys
      else y :: (rxPriv% LeanBatfish.Regex.insertSorted) ys x := rfl

theorem mem_ins (ys : List Nat) (x z : Nat) :
    z ∈ (rxPriv% LeanBatfish.Regex.insertSorted) ys x ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => show z ∈ [x] ↔ _; simp
  | cons y ys ih =>
    rw [ins_cons]
    split
    · simp
    · split
      · rename_i h; simp only [beq_iff_eq] at h; subst h; simp
      · simp only [List.mem_cons, ih]; simp only [or_left_comm]

theorem mem_union (xs ys : List Nat) (z : Nat) :
    z ∈ (rxPriv% LeanBatfish.Regex.union) xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  show z ∈ ys.foldl (rxPriv% LeanBatfish.Regex.insertSorted) xs ↔ _
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, mem_ins, List.mem_cons]; simp only [or_assoc, or_left_comm]

theorem iter_succ (step : Nat → List Nat) (fr : List Nat) (mn : Nat) (mx : Option Nat) (f : Nat)
    (acc : List Nat) :
    (rxPriv% LeanBatfish.Regex.iterate) step fr mn mx (f+1) acc =
      if fr.isEmpty || mx == some 0 then acc else
        (rxPriv% LeanBatfish.Regex.iterate) step
          (if mn - 1 == 0 then (fr.foldl (fun s p => (rxPriv% LeanBatfish.Regex.union) s (step p)) []).filter
              (fun p => !acc.contains p)
            else fr.foldl (fun s p => (rxPriv% LeanBatfish.Regex.union) s (step p)) [])
          (mn - 1) (mx.map (· - 1)) f
          (if mn - 1 == 0 then (rxPriv% LeanBatfish.Regex.union) acc
              (fr.foldl (fun s p => (rxPriv% LeanBatfish.Regex.union) s (step p)) [])
            else acc) := rfl

theorem iter_acc (step : Nat → List Nat) (z : Nat) : ∀ (f : Nat) (fr : List Nat) (mn : Nat)
    (mx : Option Nat) (acc : List Nat), z ∈ acc →
    z ∈ (rxPriv% LeanBatfish.Regex.iterate) step fr mn mx f acc := by
  intro f
  induction f with
  | zero => intro fr mn mx acc h; exact h
  | succ f ih =>
    intro fr mn mx acc h
    rw [iter_succ]
    split
    · exact h
    · apply ih
      split
      · exact (mem_union _ _ _).mpr (Or.inl h)
      · exact h

def dotStar : Regex := .seq .empty (.rep (.chars CharClass.dot) 0 none)

theorem parse_dotstar : (match Regex.parse ".*" with
    | .ok r => decide (r = dotStar)
    | .error _ => false) = true := by native_decide

theorem dotstar' (s : String) : regexFind ".*" s = .ok true := by
  have h := parse_dotstar
  unfold regexFind
  split at h
  · rename_i r hr
    have : r = dotStar := of_decide_eq_true h
    subst this
    rw [hr]
    show Except.ok (dotStar.find s) = Except.ok true
    congr 1
    unfold Regex.find
    simp only [List.any_eq_true, List.mem_range, Bool.not_eq_true', List.isEmpty_iff]
    refine ⟨0, by omega, ?_⟩
    simp only [dotStar, Regex.ends, List.foldl_cons, List.foldl_nil]
    generalize hL : (rxPriv% LeanBatfish.Regex.union) [] _ = L
    have h0 : (0 : Nat) ∈ L := by
      rw [← hL, mem_union]
      exact Or.inr (iter_acc _ _ _ _ _ _ _ (by simp))
    cases L with
    | nil => cases h0
    | cons _ _ => rfl
  · cases h

end FatTree.Paths.K4.Trial
