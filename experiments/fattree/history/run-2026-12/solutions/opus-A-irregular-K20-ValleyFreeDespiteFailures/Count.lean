/-!
# Counting: a list meets at most as many disjoint classes as it has elements
-/

namespace FatTree.Sol

theorem filter_or_le {α : Type} (p q : α → Bool) : ∀ L : List α,
    (L.filter (fun j => p j || q j)).length ≤ (L.filter p).length + (L.filter q).length
  | [] => by simp
  | a :: L => by
    have ih := filter_or_le p q L
    cases hp : p a <;> cases hq : q a <;> simp [List.filter_cons, hp, hq] <;> omega

theorem filter_some_le (o : Option Nat) : ∀ L : List Nat, L.Nodup →
    (L.filter (fun j => o == some j)).length ≤ 1
  | [], _ => by simp
  | a :: L, h => by
    have ⟨ha, hL⟩ := List.nodup_cons.mp h
    by_cases hoa : o = some a
    · have : L.filter (fun j => o == some j) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj hoj
        simp only [beq_iff_eq] at hoj
        rw [hoa] at hoj
        cases hoj
        exact ha hj
      simp [List.filter_cons, hoa, this]
      intro b hb hab; subst hab; exact ha hb
    · have := filter_some_le o L hL
      simp [List.filter_cons, hoa, this]

theorem count_le {β : Type} (own : β → Option Nat) (L : List Nat) (hL : L.Nodup) :
    ∀ F : List β, (L.filter (fun j => F.any (fun l => own l == some j))).length ≤ F.length
  | [] => by simp
  | a :: F => by
    have h1 := filter_or_le (fun j => own a == some j) (fun j => F.any (fun l => own l == some j)) L
    have h2 := filter_some_le (own a) L hL
    have h3 := count_le own L hL F
    simp only [List.any_cons, List.length_cons]
    omega

/-- If each of the classes `0, …, m-1` contains an element of `F`, then `F` has at least `m`
elements. -/
theorem classes_le {β : Type} (own : β → Option Nat) (m : Nat) (F : List β)
    (h : ∀ j < m, ∃ l ∈ F, own l = some j) : m ≤ F.length := by
  have hc := count_le own (List.range m) List.nodup_range F
  have : (List.range m).filter (fun j => F.any (fun l => own l == some j)) = List.range m := by
    rw [List.filter_eq_self]
    intro j hj
    obtain ⟨l, hl, ho⟩ := h j (List.mem_range.mp hj)
    simp only [List.any_eq_true, beq_iff_eq]
    exact ⟨l, hl, ho⟩
  rw [this, List.length_range] at hc
  exact hc

end FatTree.Sol
