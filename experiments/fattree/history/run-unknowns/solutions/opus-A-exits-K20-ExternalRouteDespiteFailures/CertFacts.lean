import experiments.fattree.runs.trial.Cert
import experiments.fattree.runs.trial.Assembly

/-!
# What the computed checks give

`certB` gives the four branches of every edge router that `Facts.branches` asks for, with
`openB` as the open links and `fedB` as the fed cores; `noSelfB` gives `Facts.noSelf`; and
every tenant set allowed by the theorem has the members of one of `tenantSets`.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

theorem inj4 {α : Type} (g : Fin 4 → α) (h01 : g 0 ≠ g 1) (h02 : g 0 ≠ g 2)
    (h03 : g 0 ≠ g 3) (h12 : g 1 ≠ g 2) (h13 : g 1 ≠ g 3) (h23 : g 2 ≠ g 3) :
    ∀ j k, g j = g k → j = k := by
  intro j k h
  match j, k with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
  | 0, 1 => exact absurd h h01
  | 0, 2 => exact absurd h h02
  | 0, 3 => exact absurd h h03
  | 1, 2 => exact absurd h h12
  | 1, 3 => exact absurd h h13
  | 2, 3 => exact absurd h h23
  | 1, 0 => exact absurd h.symm h01
  | 2, 0 => exact absurd h.symm h02
  | 3, 0 => exact absurd h.symm h03
  | 2, 1 => exact absurd h.symm h12
  | 3, 1 => exact absurd h.symm h13
  | 3, 2 => exact absurd h.symm h23

theorem branches_of_valid {N : Network} {S : List Nat} {e : Fin N.size}
    {l : List (Fin N.size × Fin N.size)} (h : validB N S e l = true) :
    ∃ b : Branches N.size,
      (∀ j, fedB N S (b.core j) = true ∧ openB N S (b.core j) (b.agg j) = true ∧
        openB N S (b.agg j) e = true) ∧
      (∀ j k, b.agg j = b.agg k → j = k) ∧ (∀ j k, b.core j = b.core k → j = k) ∧
      (∀ j k, b.agg j ≠ b.core k) ∧ (∀ j, b.agg j ≠ e ∧ b.core j ≠ e) := by
  simp only [validB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hlen, hall⟩, hnd1⟩, hnd2⟩, hcross⟩ := h
  match l, hlen with
  | [x0, x1, x2, x3], _ =>
    let f : Fin 4 → Fin N.size × Fin N.size := fun j =>
      if j.val = 0 then x0 else if j.val = 1 then x1 else if j.val = 2 then x2 else x3
    have hmem : ∀ j, f j ∈ [x0, x1, x2, x3] := by
      intro j; simp only [f]; repeat' split
      all_goals simp
    refine ⟨⟨fun j => (f j).1, fun j => (f j).2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, _⟩, _⟩ := hall (f j) (hmem j)
      exact ⟨h1, h2, h3⟩
    · simp only [List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true] at hnd1
      obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩ := hnd1
      exact inj4 (fun j => (f j).1) h01 h02 h03 h12 h13 h23.1
    · simp only [List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true] at hnd2
      obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩ := hnd2
      exact inj4 (fun j => (f j).2) h01 h02 h03 h12 h13 h23.1
    · intro j k
      exact hcross (f j) (hmem j) (f k) (hmem k)
    · intro j
      obtain ⟨⟨_, h4⟩, h5⟩ := hall (f j) (hmem j)
      exact ⟨h4, h5⟩

theorem noSelf_of {N : Network} (h : noSelfB N = true) (i : Fin N.size) : ¬ Link N i i := by
  rintro ⟨l, hl, hs⟩
  simp only [noSelfB, List.all_eq_true, List.mem_finRange, Array.all_eq_true', bne_iff_ne,
    ne_eq, true_implies] at h
  exact h i l hl hs

theorem branches_of_cert {N : Network} (h : certB N = true) {S : List Nat}
    (hS : S ∈ tenantSets) (e : Fin N.size) (he : IsEdge N e) :
    ∃ b : Branches N.size,
      (∀ j, fedB N S (b.core j) = true ∧ openB N S (b.core j) (b.agg j) = true ∧
        openB N S (b.agg j) e = true) ∧
      (∀ j k, b.agg j = b.agg k → j = k) ∧ (∀ j k, b.core j = b.core k → j = k) ∧
      (∀ j k, b.agg j ≠ b.core k) ∧ (∀ j, b.agg j ≠ e ∧ b.core j ≠ e) := by
  simp only [certB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  rcases h S hS e with h | h
  · simp only [isEdgeB, IsEdge] at h he
    rw [he] at h; cases h
  · exact branches_of_valid h

theorem tenantSets_spec' : ∀ a ∈ List.range 9, ∀ b ∈ List.range 9, 1 ≤ a → 1 ≤ b →
    [a] ∈ tenantSets ∧ (a < b → [a, b] ∈ tenantSets) := by decide

theorem tenantSets_spec (a : Nat) (ha : a < 9) (b : Nat) (hb : b < 9) (h1 : 1 ≤ a) (h2 : 1 ≤ b) :
    [a] ∈ tenantSets ∧ (a < b → [a, b] ∈ tenantSets) :=
  tenantSets_spec' a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) h1 h2

/-- Every tenant set the theorem allows has the members of one of `tenantSets`. -/
theorem normalize (S : List Nat) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    ∃ S' ∈ tenantSets, ∀ t, t ∈ S ↔ t ∈ S' := by
  match S, hne, h2 with
  | [a], _, _ =>
    have ha := hS a (by simp)
    exact ⟨[a], (tenantSets_spec a (by omega) a (by omega) ha.1 ha.1).1, fun t => Iff.rfl⟩
  | [a, b], _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    rcases Nat.lt_trichotomy a b with hab | rfl | hab
    · exact ⟨[a, b], (tenantSets_spec a (by omega) b (by omega) ha.1 hb.1).2 hab,
        fun t => Iff.rfl⟩
    · exact ⟨[a], (tenantSets_spec a (by omega) a (by omega) ha.1 ha.1).1,
        fun t => by simp⟩
    · exact ⟨[b, a], (tenantSets_spec b (by omega) a (by omega) hb.1 ha.1).2 hab,
        fun t => by simp [or_comm]⟩
  | _ :: _ :: _ :: _, _, h => simp at h

end FatTreeProof
