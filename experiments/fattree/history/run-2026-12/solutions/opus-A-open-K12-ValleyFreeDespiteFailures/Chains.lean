import experiments.fattree.runs.trial.Defs

/-!
# Link-disjoint chains survive few failures

If a list of paths is pairwise link-disjoint (`disjB`), every failed link cuts at most one of
them, so with fewer failed links than paths some path keeps all its links.
-/

namespace FatTreeProof

/-- The failed link `l` cuts path `p` (in either direction). -/
def killsB {n : Nat} (l : Fin n × Fin n) (p : List (Fin n)) : Bool :=
  (linksOf p).contains l || (linksOf p).contains l.swap

def survB {n : Nat} (F : List (Fin n × Fin n)) (p : List (Fin n)) : Bool :=
  F.all fun l => !killsB l p

theorem nc {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α} (h : l.contains x = false)
    (hm : x ∈ l) : False := by
  rw [List.contains_iff_mem.mpr hm] at h; cases h

theorem not_both_of_disj {n : Nat} {p q : List (Fin n)} (h : disjB p q = true)
    (l : Fin n × Fin n) : ¬ (killsB l p = true ∧ killsB l q = true) := by
  rintro ⟨hp, hq⟩
  simp only [disjB, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [killsB, Bool.or_eq_true, List.contains_iff_mem] at hp hq
  rcases hp with hp | hp
  · obtain ⟨h1, h2⟩ := h l hp
    rcases hq with hq | hq
    · exact nc h1 hq
    · exact nc h2 hq
  · obtain ⟨h1, h2⟩ := h l.swap hp
    rcases hq with hq | hq
    · exact nc h2 (by simpa using hq)
    · exact nc h1 hq

theorem filter_le_one {α : Type} (P : α → Bool) :
    ∀ L : List α, L.Pairwise (fun p q => ¬ (P p = true ∧ P q = true)) → (L.filter P).length ≤ 1
  | [], _ => by simp
  | a :: L, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : P a = true
    · have : L.filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq hPq
        exact h.1 q hq ⟨ha, hPq⟩
      simp [List.filter_cons, ha, this]
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false]
      exact filter_le_one P L h.2

theorem length_filter_split {α : Type} (P : α → Bool) :
    ∀ L : List α, (L.filter (fun x => !P x)).length + (L.filter P).length = L.length
  | [] => by simp
  | a :: L => by
    have := length_filter_split P L
    cases ha : P a <;> simp [List.filter_cons, ha] <;> omega

theorem survivors {n : Nat} (cs : List (List (Fin n)))
    (hd : cs.Pairwise fun p q => disjB p q = true) :
    ∀ F : List (Fin n × Fin n), cs.length ≤ (cs.filter (survB F)).length + F.length
  | [] => by
    have : cs.filter (survB []) = cs := List.filter_eq_self.mpr (fun p _ => rfl)
    rw [this]; simp
  | l :: F => by
    have ih := survivors cs hd F
    have hfil : cs.filter (survB (l :: F)) = (cs.filter (survB F)).filter (fun p => !killsB l p) := by
      rw [List.filter_filter]
      congr 1
    have hpw : (cs.filter (survB F)).Pairwise fun p q => ¬ (killsB l p = true ∧ killsB l q = true) :=
      (hd.sublist List.filter_sublist).imp fun h => not_both_of_disj h l
    have h1 := filter_le_one (killsB l) _ hpw
    have h2 := length_filter_split (killsB l) (cs.filter (survB F))
    rw [hfil]
    simp only [List.length_cons]
    omega

theorem exists_survivor {n : Nat} (cs : List (List (Fin n)))
    (hd : cs.Pairwise fun p q => disjB p q = true) (F : List (Fin n × Fin n))
    (hlen : F.length < cs.length) : ∃ p ∈ cs, survB F p = true := by
  have := survivors cs hd F
  have hne : cs.filter (survB F) ≠ [] := by
    intro h; rw [h] at this; simp at this; omega
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨p, (List.mem_filter.mp hp).1, (List.mem_filter.mp hp).2⟩

theorem not_mem_bothWays_of_surv {N : LeanBatfish.Model.Network} {F : List (Fin N.size × Fin N.size)}
    {p : List (Fin N.size)} (h : survB F p = true) {a b : Fin N.size} (hab : (a, b) ∈ linksOf p) :
    (a, b) ∉ FatTree.bothWays N F := by
  intro hm
  simp only [FatTree.bothWays, List.mem_flatMap] at hm
  obtain ⟨⟨u, v⟩, hl, hm⟩ := hm
  have := List.all_eq_true.mp h (u, v) hl
  simp only [killsB, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', Prod.swap] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact nc this.1 hab
  · exact nc this.2 hab

end FatTreeProof
