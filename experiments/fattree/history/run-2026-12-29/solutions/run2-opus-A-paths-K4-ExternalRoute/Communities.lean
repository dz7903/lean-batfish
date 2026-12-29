import experiments.fattree.runs.trial.QSort
import LeanBatfish

/-!
# Sets of communities keep their elements
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish

theorem mem_dedupFold {xs : List Community} {init : Array Community} {c : Community}
    (h : c ∈ xs ∨ c ∈ init) :
    c ∈ xs.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) init := by
  induction xs generalizing init with
  | nil => simpa using h
  | cons a as ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · right
        split
        · rename_i hb
          have hb : init.back? = some c := by simpa using hb
          exact Array.mem_of_back? hb
        · exact Array.mem_push_self
      · left; exact h
    · right
      split
      · exact h
      · exact Array.mem_push_of_mem _ h

theorem mem_ofArray {xs : Array Community} {c : Community} (h : c ∈ xs) :
    c ∈ (CommunitySet.ofArray xs).toArray := by
  unfold CommunitySet.ofArray
  simp only []
  rw [← Array.foldl_toList]
  exact mem_dedupFold (Or.inl (Array.mem_toList_iff.mpr (mem_qsort h)))

theorem contains_union_left {a b : CommunitySet} {c : Community} (h : a.contains c = true) :
    (a.union b).contains c = true := by
  unfold CommunitySet.union CommunitySet.contains at *
  rw [Array.contains_iff_mem] at *
  exact mem_ofArray (Array.mem_append_left _ h)

theorem mapM_list_mem {α β : Type} {f : α → EvalM β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y := by
  intro xs
  induction xs with
  | nil => intro ys _ x hx; cases hx
  | cons a as ih =>
    intro ys h x hx
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i bs hbs
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, List.mem_cons_self, hb⟩
        · obtain ⟨y, hy, hfy⟩ := ih hbs x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem mapM_array_mem {α β : Type} {f : α → EvalM β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = .ok ys) : ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y := by
  intro x hx
  rw [Array.mapM_eq_mapM_toList] at h
  simp only [Functor.map, Except.map] at h
  split at h
  · cases h
  · rename_i zs hzs
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨y, hy, hfy⟩ := mapM_list_mem hzs x (Array.mem_toList_iff.mpr hx)
    exact ⟨y, by simpa using hy, hfy⟩

theorem mapM_list_mem_rev {α β : Type} {f : α → EvalM β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  intro xs
  induction xs with
  | nil =>
    intro ys h y hy
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; cases hy
  | cons a as ih =>
    intro ys h y hy
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i bs hbs
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, hb⟩
        · obtain ⟨x, hx, hfx⟩ := ih hbs y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem mapM_array_mem_rev {α β : Type} {f : α → EvalM β} {xs : Array α} {ys : Array β}
    (h : xs.mapM f = .ok ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  intro y hy
  rw [Array.mapM_eq_mapM_toList] at h
  simp only [Functor.map, Except.map] at h
  split at h
  · cases h
  · rename_i zs hzs
    simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨x, hx, hfx⟩ := mapM_list_mem_rev hzs y (by simpa using hy)
    exact ⟨x, Array.mem_toList_iff.mp hx, hfx⟩

theorem mem_foldl_append {sets : List CommunitySet} {init : Array Community} {c : Community}
    (h : c ∈ init ∨ ∃ s ∈ sets, c ∈ s.toArray) :
    c ∈ sets.foldl (fun acc s => acc ++ s.toArray) init := by
  induction sets generalizing init with
  | nil => simpa using h
  | cons a as ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨s, hs, hc⟩
    · exact Or.inl (Array.mem_append_left _ h)
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact Or.inl (Array.mem_append_right _ hc)
      · exact Or.inr ⟨s, hs, hc⟩

/-- A union of community sets that includes the route's own keeps its communities. -/
theorem union_input {cc : CommunityContext} {es : Array CommunitySetExpr} {fuel : Nat}
    {cs : CommunitySet} (h : (CommunitySetExpr.union es).eval cc (fuel + 2) = .ok cs)
    (hin : (es.any fun e => match e with | .input => true | _ => false) = true)
    {c : Community} (hc : cc.input.contains c = true) : cs.contains c = true := by
  simp only [CommunitySetExpr.eval, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i sets hsets
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨e, he, hei⟩ := Array.any_eq_true'.mp hin
    have hei : e = .input := by cases e <;> simp_all
    subst hei
    obtain ⟨v, hv, hev⟩ := mapM_array_mem hsets _ he
    simp only [CommunitySetExpr.eval, pure, Except.pure, Except.ok.injEq] at hev
    subst hev
    unfold CommunitySet.contains at hc ⊢
    rw [Array.contains_iff_mem] at hc ⊢
    apply mem_ofArray
    rw [← Array.foldl_toList]
    exact mem_foldl_append (Or.inr ⟨_, Array.mem_toList_iff.mpr hv, hc⟩)

theorem mem_qsort_iff {α : Type} {xs : Array α} {lt : α → α → Bool} {x : α} :
    x ∈ xs.qsort lt → x ∈ xs := by
  unfold Array.qsort
  split
  · exact id
  · rename_i h
    intro hx
    have hp := qsort_sort_perm lt _ xs.toVector (min 0 (xs.size - 1))
      (max (min 0 (xs.size - 1)) (min (xs.size - 1) (xs.size - 1))) (by omega) (by omega) (by omega)
      (Nat.le_refl _)
    have : x ∈ (qsortSort lt xs.toVector (min 0 (xs.size - 1))
      (max (min 0 (xs.size - 1)) (min (xs.size - 1) (xs.size - 1))) (by omega) (by omega)
      (by omega)) := by simpa using hx
    have := hp.mem_iff.mp this
    simpa using this

theorem mem_dedupFold_sub {xs : List Community} {init : Array Community} {c : Community}
    (h : c ∈ xs.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) init) :
    c ∈ xs ∨ c ∈ init := by
  induction xs generalizing init with
  | nil => simpa using h
  | cons a as ih =>
    simp only [List.foldl_cons] at h
    rcases ih h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · split at h
      · exact Or.inr h
      · rcases Array.mem_push.mp h with h | rfl
        · exact Or.inr h
        · exact Or.inl List.mem_cons_self

theorem mem_ofArray_sub {xs : Array Community} {c : Community}
    (h : c ∈ (CommunitySet.ofArray xs).toArray) : c ∈ xs := by
  unfold CommunitySet.ofArray at h
  simp only [] at h
  rw [← Array.foldl_toList] at h
  rcases mem_dedupFold_sub h with h | h
  · exact mem_qsort_iff (Array.mem_toList_iff.mp h)
  · simp at h

theorem mem_foldl_append_sub {sets : List CommunitySet} {init : Array Community} {c : Community}
    (h : c ∈ sets.foldl (fun acc s => acc ++ s.toArray) init) :
    c ∈ init ∨ ∃ s ∈ sets, c ∈ s.toArray := by
  induction sets generalizing init with
  | nil => simpa using h
  | cons a as ih =>
    simp only [List.foldl_cons] at h
    rcases ih h with h | ⟨s, hs, hc⟩
    · rcases Array.mem_append.mp h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨a, List.mem_cons_self, h⟩
    · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hc⟩

/-- An element of a set expression the fabric uses: the route's own communities, or a literal
set without `c`. -/
def cleanElem (c : Community) : CommunitySetExpr → Bool
  | .input => true
  | .literal cs => !cs.contains c
  | _ => false

/-- A union of the route's own communities and literals without `c` has `c` only if the route
has it. -/
theorem union_clean {cc : CommunityContext} {es : Array CommunitySetExpr} {fuel : Nat}
    {cs : CommunitySet} (h : (CommunitySetExpr.union es).eval cc (fuel + 2) = .ok cs)
    {c : Community} (hall : es.all (cleanElem c) = true) (hc : cc.input.contains c = false) :
    cs.contains c = false := by
  simp only [CommunitySetExpr.eval, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i sets hsets
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    unfold CommunitySet.contains at hc ⊢
    rw [Bool.eq_false_iff] at hc ⊢
    intro hmem
    rw [Array.contains_iff_mem] at hmem
    have hmem := mem_ofArray_sub hmem
    rw [← Array.foldl_toList] at hmem
    rcases mem_foldl_append_sub hmem with h0 | ⟨s, hs, hcs⟩
    · simp at h0
    · -- `s` is the value of some element of `es`.
      obtain ⟨e, he, hev⟩ := mapM_array_mem_rev hsets s (Array.mem_toList_iff.mp hs)
      have hce := Array.all_eq_true'.mp hall e he
      cases e with
      | input =>
        simp only [CommunitySetExpr.eval, pure, Except.pure, Except.ok.injEq] at hev
        subst hev
        exact hc (Array.contains_iff_mem.mpr hcs)
      | literal ls =>
        simp only [CommunitySetExpr.eval, pure, Except.pure, Except.ok.injEq] at hev
        subst hev
        simp only [cleanElem, Bool.not_eq_true'] at hce
        rw [Bool.eq_false_iff] at hce
        exact hce (Array.contains_iff_mem.mpr (mem_ofArray_sub hcs))
      | _ => simp [cleanElem] at hce

end FatTree.Paths.K4.Trial
