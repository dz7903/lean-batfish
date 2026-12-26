import experiments.fattree.runs.trial.PolicyAb

/-!
# Membership in community sets

`CommunitySet.ofArray` sorts with `Array.qsort`, whose implementation (`Array.qsort.sort`) is
private to Lean's core library, and no lemma about it is available. `QsortMem` states that
`qsort` keeps the elements of the array; everything else here is proved.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish

/-- `Array.qsort` keeps the elements of an array of communities. -/
def QsortMem : Prop :=
  ∀ (as : Array Community) (lt : Community → Community → Bool) (x : Community),
    x ∈ as.qsort lt ↔ x ∈ as

theorem mem_dedupFold (x : Community) : ∀ (l : List Community) (init : Array Community),
    x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) init ↔
      x ∈ init ∨ x ∈ l
  | [], init => by simp
  | c :: l, init => by
    simp only [List.foldl_cons]
    rw [mem_dedupFold x l]
    split
    · rename_i h
      have hc : c ∈ init := by
        simp only [beq_iff_eq] at h
        rw [Array.back?_eq_getElem?] at h
        exact Array.mem_of_getElem? h
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl hc
          · exact .inr h
    · simp only [Array.mem_push, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h

theorem contains_ofArray (hq : QsortMem) (cs : Array Community) (x : Community) :
    (CommunitySet.ofArray cs).contains x = cs.contains x := by
  unfold CommunitySet.ofArray CommunitySet.contains
  simp only
  rw [Bool.eq_iff_iff, Array.contains_iff_mem, Array.contains_iff_mem, ← Array.foldl_toList,
    mem_dedupFold]
  simp only [Array.mem_toList_iff]
  simp only [Array.not_mem_empty, false_or]
  exact hq _ _ _

theorem contains_addComms (hq : QsortMem) (orig : CommunitySet) (cs : Array Community)
    (x : Community) : (addComms orig cs).contains x = (orig.contains x || cs.contains x) := by
  unfold addComms
  rw [contains_ofArray hq]
  have : Array.foldl (fun x1 x2 => x1 ++ x2.toArray) #[] #[orig, CommunitySet.ofArray cs] =
      orig.toArray ++ (CommunitySet.ofArray cs).toArray := by simp
  rw [this]
  have h2 := contains_ofArray hq cs x
  unfold CommunitySet.contains at h2 ⊢
  rw [Bool.eq_iff_iff]
  simp only [Array.contains_iff_mem, Array.mem_append, Bool.or_eq_true] at h2 ⊢
  rw [← Array.contains_iff_mem (a := x) (xs := (CommunitySet.ofArray cs).toArray), h2,
    Array.contains_iff_mem]

end FatTree.Exits.K40.Trial
