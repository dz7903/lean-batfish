/-! Link-disjoint paths and few failed links: some path has no failed link. -/

namespace FatTree.Open.K12.Sol

def norm (l : Nat × Nat) : Nat × Nat := (min l.1 l.2, max l.1 l.2)

/-- The links of a path, as normalized pairs. -/
def edges : List Nat → List (Nat × Nat)
  | a :: b :: rest => norm (a, b) :: edges (b :: rest)
  | _ => []

def pwDisj : List (List Nat) → Bool
  | [] => true
  | P :: Ps => Ps.all (fun Q => (edges P).all fun e => !(edges Q).contains e) && pwDisj Ps

/-- Some link of `F` is a link of `P`. -/
def hits (F : List (Nat × Nat)) (P : List Nat) : Bool :=
  (edges P).any fun e => F.any fun l => norm l == e

theorem countP_or_le {α : Type} (p q : α → Bool) (l : List α) :
    l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp <;> omega

theorem count_one (e : Nat × Nat) : ∀ Ps : List (List Nat), pwDisj Ps = true →
    Ps.countP (fun P => (edges P).contains e) ≤ 1
  | [], _ => by simp
  | P :: Ps, h => by
    simp only [pwDisj, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hP, hPs⟩ := h
    have ih := count_one e Ps hPs
    simp only [List.countP_cons]
    by_cases hc : (edges P).contains e = true
    · have : Ps.countP (fun P => (edges P).contains e) = 0 := by
        rw [List.countP_eq_zero]
        intro Q hQ hQe
        have := hP Q hQ e (List.contains_iff_mem.mp hc)
        simp at this; exact this (List.contains_iff_mem.mp hQe)
      rw [this, if_pos hc]; omega
    · rw [if_neg hc]; omega

theorem count_hits (Ps : List (List Nat)) (hd : pwDisj Ps = true) :
    ∀ F : List (Nat × Nat), Ps.countP (hits F) ≤ F.length
  | [] => by simp [hits]
  | l :: F => by
    have h1 := count_one (norm l) Ps hd
    have h2 := count_hits Ps hd F
    have : Ps.countP (hits (l :: F)) =
        Ps.countP (fun P => (edges P).contains (norm l) || hits F P) := by
      congr 1
      funext P
      simp only [hits, List.any_cons]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
      constructor
      · rintro ⟨e, he, h | ⟨l', hl', h'⟩⟩
        · exact Or.inl (h ▸ he)
        · exact Or.inr ⟨e, he, l', hl', h'⟩
      · rintro (h | ⟨e, he, l', hl', h'⟩)
        · exact ⟨_, h, Or.inl rfl⟩
        · exact ⟨e, he, Or.inr ⟨l', hl', h'⟩⟩
    rw [this]
    have := countP_or_le (fun P => (edges P).contains (norm l)) (hits F) Ps
    simp only [List.length_cons]
    omega

theorem exists_free (Ps : List (List Nat)) (hd : pwDisj Ps = true) (F : List (Nat × Nat))
    (hlen : F.length < Ps.length) : ∃ P ∈ Ps, hits F P = false := by
  have h := count_hits Ps hd F
  refine Classical.byContradiction fun hne => ?_
  have hall : ∀ P ∈ Ps, hits F P = true := by
    intro P hP
    cases hh : hits F P
    · exact absurd ⟨P, hP, hh⟩ hne
    · rfl
  have := List.countP_eq_length.mpr hall
  omega

end FatTree.Open.K12.Sol
