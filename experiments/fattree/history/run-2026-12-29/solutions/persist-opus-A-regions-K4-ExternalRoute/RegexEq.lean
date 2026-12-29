import experiments.fattree.runs.trial.RegexCopy
import Lean.Elab.Term

/-!
`LeanBatfish/Data/Regex.lean` keeps the auxiliary functions of its matcher private. These
term elaborators name them (they only build a constant: nothing is added to the environment),
to prove them equal to the copies of `RegexCopy.lean`.
-/

open Lean Elab Term in
elab "regexIterate%" : term =>
  return mkConst (.str (.str (.str (.num (.str (.str (.str (.str .anonymous "_private") "LeanBatfish") "Data")
    "Regex") 0) "LeanBatfish") "Regex") "iterate")

open Lean Elab Term in
elab "regexUnion%" : term =>
  return mkConst (.str (.str (.str (.num (.str (.str (.str (.str .anonymous "_private") "LeanBatfish") "Data")
    "Regex") 0) "LeanBatfish") "Regex") "union")

open Lean Elab Term in
elab "regexInsertSorted%" : term =>
  return mkConst (.str (.str (.str (.num (.str (.str (.str (.str .anonymous "_private") "LeanBatfish") "Data")
    "Regex") 0) "LeanBatfish") "Regex") "insertSorted")

namespace Company.Trial.Rx
open LeanBatfish

theorem ins_eq : ∀ (xs : List Nat) (x : Nat), (regexInsertSorted% : List Nat → Nat → List Nat) xs x = insertSorted xs x
  | [], x => rfl
  | y :: ys, x => by
    have h1 : (regexInsertSorted% : List Nat → Nat → List Nat) (y :: ys) x =
        insStep ((regexInsertSorted% : List Nat → Nat → List Nat) ys x) y ys x := rfl
    have h2 : insertSorted (y :: ys) x = insStep (insertSorted ys x) y ys x := rfl
    rw [h1, h2, ins_eq ys x]

theorem union_eq : (regexUnion% : List Nat → List Nat → List Nat) = union := by
  funext xs ys
  have h1 : (regexUnion% : List Nat → List Nat → List Nat) xs ys =
      ys.foldl (regexInsertSorted% : List Nat → Nat → List Nat) xs := rfl
  rw [h1, union]
  have : (regexInsertSorted% : List Nat → Nat → List Nat) = insertSorted := funext fun a => funext fun b => ins_eq a b
  rw [this]

theorem iterate_eq (step : Nat → List Nat) : ∀ fuel F mn mx acc,
    (regexIterate% : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat → List Nat → List Nat)
      step F mn mx fuel acc = iterate step F mn mx fuel acc := by
  intro fuel
  induction fuel with
  | zero => intro F mn mx acc; rfl
  | succ n ih =>
    intro F mn mx acc
    have h1 : (regexIterate% : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat → List Nat → List Nat)
        step F mn mx (n + 1) acc =
        iterStep (fun F' mn' mx' acc' => (regexIterate% : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat →
          List Nat → List Nat) step F' mn' mx' n acc') (regexUnion% : List Nat → List Nat → List Nat) step F mn mx acc := rfl
    have h2 : iterate step F mn mx (n + 1) acc =
        iterStep (fun F' mn' mx' acc' => iterate step F' mn' mx' n acc') union step F mn mx acc := rfl
    rw [h1, h2, union_eq]
    have : (fun F' mn' mx' acc' => (regexIterate% : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat →
          List Nat → List Nat) step F' mn' mx' n acc') = (fun F' mn' mx' acc' => iterate step F' mn' mx' n acc') := by
      funext F' mn' mx' acc'; exact ih _ _ _ _
    rw [this]

theorem ends_eq (s : Array Char) (r : Regex) : ∀ i, Regex.ends s r i = ends s r i := by
  induction r with
  | empty => intro i; rfl
  | chars c => intro i; rfl
  | seq a b iha ihb =>
    intro i
    have h1 : Regex.ends s (.seq a b) i =
        (Regex.ends s a i).foldl (fun acc j => (regexUnion% : List Nat → List Nat → List Nat) acc (Regex.ends s b j)) [] := rfl
    have h2 : ends s (.seq a b) i = (ends s a i).foldl (fun acc j => union acc (ends s b j)) [] := rfl
    rw [h1, h2, union_eq, iha]
    have : Regex.ends s b = ends s b := funext ihb
    rw [this]
  | alt a b iha ihb =>
    intro i
    have h1 : Regex.ends s (.alt a b) i =
        (regexUnion% : List Nat → List Nat → List Nat) (Regex.ends s a i) (Regex.ends s b i) := rfl
    have h2 : ends s (.alt a b) i = union (ends s a i) (ends s b i) := rfl
    rw [h1, h2, union_eq, iha, ihb]
  | rep a mn mx ih =>
    intro i
    have h1 : Regex.ends s (.rep a mn mx) i =
        (regexIterate% : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat → List Nat → List Nat)
          (Regex.ends s a) [i] mn mx (s.size + mn + 1) (repStart mn i) := rfl
    have h2 : ends s (.rep a mn mx) i = iterate (ends s a) [i] mn mx (s.size + mn + 1) (repStart mn i) := rfl
    rw [h1, h2, iterate_eq]
    have : Regex.ends s a = ends s a := funext ih
    rw [this]
  | start => intro i; rfl
  | finish => intro i; rfl

theorem find_eq (r : Regex) (s : String) : Regex.find r s =
    (List.range (s.toList.toArray.size + 1)).any fun i => !(ends s.toList.toArray r i).isEmpty := by
  unfold Regex.find
  simp only [ends_eq]

end Company.Trial.Rx
