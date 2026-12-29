import Lean
import LeanBatfish

/-!
# `Array.qsort` permutes

`CommunitySet.ofArray` sorts with `Array.qsort`, whose recursive helpers are private to the core
library; the regex matcher of `LeanBatfish` (`Regex.union`, `Regex.iterate`, ...) and
`String.intercalate` have private helpers too. To reason about them:

* `core_private% "name"` elaborates to the private constant whose name ends with `name`;
* `unfold_core_private "name"` and `simp_core_private "name"` run `unfold` and `simp only` with it.

They only look a name up in the environment and hand it to the standard tactics, as one would write
it if it were accessible: they add nothing but the equation lemmas `unfold` and `simp` generate, no
axiom, and the kernel checks the result.
-/

open Lean Elab Tactic Meta

/-- The private constant (of the core library or of `LeanBatfish`) whose name ends with `s`. -/
def findCorePrivate (s : String) : MetaM Name := do
  let env ← getEnv
  let some (n, _) := env.constants.toList.find? fun (n, _) =>
      n.isInternal && (toString n).endsWith s
    | throwError "no private constant ending with {s}"
  return n

/-- `unfold` a private definition. -/
elab "unfold_core_private " s:str : tactic => do
  let n ← findCorePrivate s.getString
  evalTactic (← `(tactic| unfold $(mkIdent n)))

/-- `simp only` with the equations of a private definition. -/
elab "simp_core_private " s:str : tactic => do
  let n ← findCorePrivate s.getString
  evalTactic (← `(tactic| simp only [$(mkIdent n):ident]))

/-- A private definition, as a term. -/
elab "core_private% " s:str : term => do
  let n ← findCorePrivate s.getString
  let ci ← getConstInfo n
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  return mkConst n us

namespace Company.Regions.K4.Trial

theorem qpartition_loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n)
    (pivot : α) : ∀ (m : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      hi - k = m → ((core_private% "Array.qpartition.loop") lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  intro m
  induction m with
  | zero =>
    intro as i k ilo ik w hm
    unfold_core_private "Array.qpartition.loop"
    have : ¬ k < hi := by omega
    simp only [this, ↓reduceDIte]
    exact Vector.swap_perm _ _
  | succ m ih =>
    intro as i k ilo ik w hm
    unfold_core_private "Array.qpartition.loop"
    have hk : k < hi := by omega
    simp only [hk, ↓reduceDIte]
    split
    · exact (ih _ _ _ _ _ _ (by omega)).trans (Vector.swap_perm _ _)
    · exact ih _ _ _ _ _ _ (by omega)

theorem perm_ite_swap {α : Type} {n : Nat} {c : Prop} [Decidable c] (v : Vector α n) (i j : Nat)
    (hi : i < n) (hj : j < n) : (if c then v.swap i j hi hj else v).Perm v := by
  split
  · exact Vector.swap_perm _ _
  · exact Vector.Perm.rfl

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) : (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  simp only []
  exact (qpartition_loop_perm lt lo hi hhi _ _ _ lo lo _ _ w rfl).trans
    ((perm_ite_swap _ _ _ _ _).trans ((perm_ite_swap _ _ _ _ _).trans (perm_ite_swap _ _ _ _ _)))

theorem qsort_sort_perm {α : Type} (lt : α → α → Bool) : ∀ (m : Nat) {n : Nat} (as : Vector α n)
    (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), hi - lo ≤ m →
    ((core_private% "Array.qsort.sort") lt as lo hi w hlo hhi).Perm as := by
  intro m
  induction m with
  | zero =>
    intro n as lo hi w hlo hhi hm
    unfold_core_private "Array.qsort.sort"
    have : ¬ lo < hi := by omega
    simp only [this, ↓reduceDIte]
    exact Vector.Perm.rfl
  | succ m ih =>
    intro n as lo hi w hlo hhi hm
    unfold_core_private "Array.qsort.sort"
    split
    · rename_i h1
      split
      · rename_i mid as' heq
        have hp := qpartition_perm as lt lo hi (by omega) hlo hhi
        rw [heq] at hp
        split
        · exact hp
        · rename_i h2
          have hmid := mid.2
          refine Vector.Perm.trans (ih _ _ _ _ _ _ (by omega)) ?_
          refine Vector.Perm.trans (ih _ _ _ _ _ _ (by omega)) hp
    · exact Vector.Perm.rfl

theorem qsort_mem {α : Type} (as : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ as.qsort lt ↔ x ∈ as := by
  unfold Array.qsort
  split
  · exact Iff.rfl
  · simp only []
    rename_i hs
    have := qsort_sort_perm lt _ as.toVector (min 0 (as.size - 1)) (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1))) (by omega) (by omega) (by omega) (Nat.le_refl _)
    have h := Vector.Perm.mem_iff (a := x) this
    simpa [Vector.mem_toArray_iff] using h

theorem dedup_mem (x : LeanBatfish.Community) : ∀ (l : List LeanBatfish.Community) (acc : Array LeanBatfish.Community),
    x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔ x ∈ acc ∨ x ∈ l
  | [], acc => by simp
  | c :: l, acc => by
    rw [List.foldl_cons, dedup_mem x l]
    by_cases h : (acc.back? == some c) = true
    · rw [if_pos h]
      have hc : c ∈ acc := by
        have : acc.back? = some c := by simpa using h
        exact Array.mem_of_back? this
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · rintro (h1 | h1)
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact Or.inl hc
          · exact Or.inr h2
    · rw [if_neg h]
      simp only [Array.mem_push, List.mem_cons]
      constructor
      · rintro ((h1 | rfl) | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | (rfl | h1))
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h1

theorem mem_ofArray (cs : Array LeanBatfish.Community) (x : LeanBatfish.Community) :
    x ∈ (LeanBatfish.CommunitySet.ofArray cs).toArray ↔ x ∈ cs := by
  unfold LeanBatfish.CommunitySet.ofArray
  simp only []
  rw [← Array.foldl_toList, dedup_mem]
  simp [qsort_mem]

theorem contains_ofArray (cs : Array LeanBatfish.Community) (x : LeanBatfish.Community) :
    (LeanBatfish.CommunitySet.ofArray cs).contains x = cs.contains x := by
  unfold LeanBatfish.CommunitySet.contains
  rw [Bool.eq_iff_iff, Array.contains_iff, Array.contains_iff, mem_ofArray]

end Company.Regions.K4.Trial
