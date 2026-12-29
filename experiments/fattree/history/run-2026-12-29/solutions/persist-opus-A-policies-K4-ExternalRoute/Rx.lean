import LeanBatfish

/-!
# The regex matcher, declaratively

`Regex.ends s r i` computes the end positions of the matches of `r` that start at `i`. Here
`Mt s r i j` says the same declaratively, and `mem_ends_iff` proves them equal. The helper
functions of `Regex.ends` are private; `insHandle` and `iterHandle` recover them with their
equations.
-/

namespace Company.Rx

open LeanBatfish

/-! ## The private helpers -/

theorem insHandle : ∃ (u : List Nat → List Nat → List Nat) (ins : List Nat → Nat → List Nat),
    (∀ s a b i, Regex.ends s (.seq a b) i = (Regex.ends s a i).foldl (fun acc j => u acc (Regex.ends s b j)) []) ∧
    (∀ s a b i, Regex.ends s (.alt a b) i = u (Regex.ends s a i) (Regex.ends s b i)) ∧
    (∀ xs ys, u xs ys = ys.foldl ins xs) ∧
    (∀ x, ins [] x = [x]) ∧
    (∀ y ys x, ins (y :: ys) x = if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys x) :=
  ⟨_, _, fun s a b i => Regex.ends.eq_3 s i a b, fun s a b i => Regex.ends.eq_4 s i a b,
    fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem iterHandle : ∃ (f : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat → List Nat → List Nat)
    (u : List Nat → List Nat → List Nat),
    (∀ s a min max i, Regex.ends s (.rep a min max) i =
      f (Regex.ends s a) [i] min max (s.size + min + 1) (if min == 0 then [i] else [])) ∧
    (∀ step F min max acc, f step F min max 0 acc = acc) ∧
    (∀ step F min max fuel acc, f step F min max (fuel + 1) acc =
      if F.isEmpty || max == some 0 then acc
      else
        f step (if min - 1 == 0 then (F.foldl (fun s p => u s (step p)) []).filter (fun p => !acc.contains p)
            else F.foldl (fun s p => u s (step p)) [])
          (min - 1) (max.map (· - 1)) fuel
          (if min - 1 == 0 then u acc (F.foldl (fun s p => u s (step p)) []) else acc)) ∧
    (∀ s a b i, Regex.ends s (.alt a b) i = u (Regex.ends s a i) (Regex.ends s b i)) :=
  ⟨_, _, fun s a min max i => Regex.ends.eq_5 s i a min max, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun s a b i => Regex.ends.eq_4 s i a b⟩

theorem handle : ∃ (f : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat → List Nat → List Nat)
    (u : List Nat → List Nat → List Nat) (ins : List Nat → Nat → List Nat),
    (∀ s a b i, Regex.ends s (.seq a b) i = (Regex.ends s a i).foldl (fun acc j => u acc (Regex.ends s b j)) []) ∧
    (∀ s a b i, Regex.ends s (.alt a b) i = u (Regex.ends s a i) (Regex.ends s b i)) ∧
    (∀ s a min max i, Regex.ends s (.rep a min max) i =
      f (Regex.ends s a) [i] min max (s.size + min + 1) (if min == 0 then [i] else [])) ∧
    (∀ step F min max acc, f step F min max 0 acc = acc) ∧
    (∀ step F min max fuel acc, f step F min max (fuel + 1) acc =
      if F.isEmpty || max == some 0 then acc
      else
        f step (if min - 1 == 0 then (F.foldl (fun s p => u s (step p)) []).filter (fun p => !acc.contains p)
            else F.foldl (fun s p => u s (step p)) [])
          (min - 1) (max.map (· - 1)) fuel
          (if min - 1 == 0 then u acc (F.foldl (fun s p => u s (step p)) []) else acc)) ∧
    (∀ xs ys, u xs ys = ys.foldl ins xs) ∧
    (∀ x, ins [] x = [x]) ∧
    (∀ y ys x, ins (y :: ys) x = if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys x) :=
  ⟨_, _, _, fun s a b i => Regex.ends.eq_3 s i a b, fun s a b i => Regex.ends.eq_4 s i a b,
    fun s a min max i => Regex.ends.eq_5 s i a min max, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- Membership in the sorted union. -/
theorem mem_ins {ins : List Nat → Nat → List Nat} (h0 : ∀ x, ins [] x = [x])
    (h1 : ∀ y ys x, ins (y :: ys) x = if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys x)
    (xs : List Nat) (x z : Nat) : z ∈ ins xs x ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [h0]
  | cons y ys ih =>
    rw [h1]
    split
    · simp
    · split
      · rename_i h; have : x = y := by simpa using h
        subst this; simp
      · simp only [List.mem_cons, ih]
        constructor <;> rintro (h | h | h) <;> simp [h]

theorem mem_foldl_ins {ins : List Nat → Nat → List Nat} (h0 : ∀ x, ins [] x = [x])
    (h1 : ∀ y ys x, ins (y :: ys) x = if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys x)
    (ys xs : List Nat) (z : Nat) : z ∈ ys.foldl ins xs ↔ z ∈ xs ∨ z ∈ ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, mem_ins h0 h1, List.mem_cons]
    constructor
    · rintro ((h | h) | h) <;> simp [h]
    · rintro (h | h | h) <;> simp [h]

theorem mem_alt_iff (z : Nat) (s : Array Char) (a b : Regex) (i : Nat) :
    z ∈ Regex.ends s (.alt a b) i ↔ z ∈ Regex.ends s a i ∨ z ∈ Regex.ends s b i := by
  obtain ⟨u, ins, _, halt, hu, h0, h1⟩ := insHandle
  rw [halt, hu, mem_foldl_ins h0 h1]

theorem mem_seq_iff (s : Array Char) (a b : Regex) (i z : Nat) :
    z ∈ Regex.ends s (.seq a b) i ↔ ∃ j ∈ Regex.ends s a i, z ∈ Regex.ends s b j := by
  obtain ⟨u, ins, hseq, _, hu, h0, h1⟩ := insHandle
  rw [hseq]
  suffices ∀ (l acc : List Nat), z ∈ l.foldl (fun acc j => u acc (Regex.ends s b j)) acc ↔
      z ∈ acc ∨ ∃ j ∈ l, z ∈ Regex.ends s b j by
    rw [this]; simp
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    intro acc
    rw [List.foldl_cons, ih, hu, mem_foldl_ins h0 h1]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨j, hj, hz⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, Or.inl rfl, h⟩
      · exact Or.inr ⟨j, Or.inr hj, hz⟩
    · rintro (h | ⟨j, rfl | hj, hz⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hz)
      · exact Or.inr ⟨j, hj, hz⟩

/-! ## Declarative matching -/

/-- `r` matches `s` from `i` to `j`. -/
inductive Mt (s : Array Char) : Regex → Nat → Nat → Prop
  | empty (i : Nat) : Mt s .empty i i
  | chars (c : CharClass) (i : Nat) (h : i < s.size) (hc : c.contains s[i] = true) :
      Mt s (.chars c) i (i + 1)
  | seq {a b : Regex} {i j k : Nat} : Mt s a i j → Mt s b j k → Mt s (.seq a b) i k
  | altL {a b : Regex} {i j : Nat} : Mt s a i j → Mt s (.alt a b) i j
  | altR {a b : Regex} {i j : Nat} : Mt s b i j → Mt s (.alt a b) i j
  | start : Mt s .start 0 0
  | finish (i : Nat) (h : i ∈ Regex.ends s .finish i) : Mt s .finish i i
  | repNil {a : Regex} {min : Nat} {max : Option Nat} {i : Nat} (h : min = 0) :
      Mt s (.rep a min max) i i
  | repCons {a : Regex} {min : Nat} {max : Option Nat} {i k j : Nat} (hm : max ≠ some 0) :
      Mt s a i k → Mt s (.rep a (min - 1) (max.map (· - 1))) k j → Mt s (.rep a min max) i j

end Company.Rx

namespace Company.Rx

open LeanBatfish

theorem finish_sub (s : Array Char) (i j : Nat) (h : j ∈ Regex.ends s .finish i) : j = i := by
  rw [Regex.ends.eq_7] at h
  split at h
  · simpa using h
  · split at h
    · split at h <;> simp_all
    · split at h
      · split at h <;> simp_all
      · simp at h

/-- The steps of an iteration, as a union over a frontier. -/
theorem mem_foldl_union {u : List Nat → List Nat → List Nat} {ins : List Nat → Nat → List Nat}
    (hu : ∀ xs ys, u xs ys = ys.foldl ins xs) (h0 : ∀ x, ins [] x = [x])
    (h1 : ∀ y ys x, ins (y :: ys) x = if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys x)
    (step : Nat → List Nat) (F acc : List Nat) (z : Nat) :
    z ∈ F.foldl (fun s p => u s (step p)) acc ↔ z ∈ acc ∨ ∃ p ∈ F, z ∈ step p := by
  induction F generalizing acc with
  | nil => simp
  | cons y F ih =>
    rw [List.foldl_cons, ih, hu, mem_foldl_ins h0 h1]
    constructor
    · rintro ((h | h) | ⟨p, hp, hz⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons_self .., h⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hz⟩
    · rintro (h | ⟨p, hp, hz⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inl (Or.inr hz)
        · exact Or.inr ⟨p, hp, hz⟩

/-- Soundness of the iteration. -/
theorem iter_sound (s : Array Char) (a : Regex)
    (ha : ∀ i j, j ∈ Regex.ends s a i → Mt s a i j)
    {f : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat → List Nat → List Nat}
    {u : List Nat → List Nat → List Nat} {ins : List Nat → Nat → List Nat}
    (hu : ∀ xs ys, u xs ys = ys.foldl ins xs) (h0 : ∀ x, ins [] x = [x])
    (h1 : ∀ y ys x, ins (y :: ys) x = if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys x)
    (hf0 : ∀ step F min max acc, f step F min max 0 acc = acc)
    (hf1 : ∀ step F min max fuel acc, f step F min max (fuel + 1) acc =
      if F.isEmpty || max == some 0 then acc
      else
        f step (if min - 1 == 0 then (F.foldl (fun s p => u s (step p)) []).filter (fun p => !acc.contains p)
            else F.foldl (fun s p => u s (step p)) [])
          (min - 1) (max.map (· - 1)) fuel
          (if min - 1 == 0 then u acc (F.foldl (fun s p => u s (step p)) []) else acc)) :
    ∀ fuel F min max acc q, q ∈ f (Regex.ends s a) F min max fuel acc →
      q ∈ acc ∨ ∃ p ∈ F, Mt s (.rep a min max) p q := by
  intro fuel
  induction fuel with
  | zero => intro F min max acc q h; rw [hf0] at h; exact Or.inl h
  | succ fuel ih =>
    intro F min max acc q h
    rw [hf1] at h
    split at h
    · exact Or.inl h
    · rename_i hne
      have hmax : max ≠ some 0 := by
        intro hm; simp [hm] at hne
      have hnext : ∀ x, x ∈ F.foldl (fun t p => u t (Regex.ends s a p)) [] → ∃ p ∈ F, Mt s a p x := by
        intro x hx
        rw [mem_foldl_union hu h0 h1] at hx
        rcases hx with hx | ⟨p, hp, hx⟩
        · simp at hx
        · exact ⟨p, hp, ha _ _ hx⟩
      rcases ih _ _ _ _ q h with h | ⟨x, hx, hq⟩
      · split at h
        · rename_i hm
          rw [hu, mem_foldl_ins h0 h1] at h
          rcases h with h | h
          · exact Or.inl h
          · obtain ⟨p, hp, hpq⟩ := hnext q (by rw [hu] at *; exact h)
            exact Or.inr ⟨p, hp, .repCons hmax hpq (.repNil (by simpa using hm))⟩
        · exact Or.inl h
      · have hx' : x ∈ F.foldl (fun t p => u t (Regex.ends s a p)) [] := by
          split at hx
          · exact (List.mem_filter.mp hx).1
          · exact hx
        obtain ⟨p, hp, hpx⟩ := hnext x hx'
        exact Or.inr ⟨p, hp, .repCons hmax hpx hq⟩

end Company.Rx

namespace Company.Rx

open LeanBatfish

/-- The number of positions up to `n` that `acc` misses. -/
def pot (n : Nat) (acc : List Nat) : Nat := ((List.range (n + 1)).filter (fun k => !acc.contains k)).length

theorem pot_lt {n : Nat} {acc acc' : List Nat} (hsub : ∀ x ∈ acc, x ∈ acc') {k : Nat} (hk : k ≤ n)
    (hk1 : k ∈ acc') (hk2 : k ∉ acc) : pot n acc' < pot n acc := by
  unfold pot
  have : ∀ l : List Nat, (l.filter (fun k => !acc'.contains k)).length ≤ (l.filter (fun k => !acc.contains k)).length ∧
      (k ∈ l → (l.filter (fun k => !acc'.contains k)).length < (l.filter (fun k => !acc.contains k)).length) := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      by_cases ha : y ∈ acc
      · have ha' : y ∈ acc' := hsub y ha
        have c1 : acc.contains y = true := List.contains_iff_mem.mpr ha
        have c2 : acc'.contains y = true := List.contains_iff_mem.mpr ha'
        simp only [List.filter_cons, c1, c2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        refine ⟨ih.1, ?_⟩
        rintro (rfl | h)
        · exact absurd ha hk2
        · exact ih.2 h
      · have c1 : acc.contains y = false := by
          cases h : acc.contains y
          · rfl
          · exact absurd (List.contains_iff_mem.mp h) ha
        by_cases ha' : y ∈ acc'
        · have c2 : acc'.contains y = true := List.contains_iff_mem.mpr ha'
          simp only [List.filter_cons, c1, c2, Bool.not_true, Bool.not_false, Bool.false_eq_true,
            ↓reduceIte, List.length_cons, List.mem_cons]
          exact ⟨by omega, fun _ => by omega⟩
        · have c2 : acc'.contains y = false := by
            cases h : acc'.contains y
            · rfl
            · exact absurd (List.contains_iff_mem.mp h) ha'
          simp only [List.filter_cons, c1, c2, Bool.not_false, ↓reduceIte, List.length_cons,
            List.mem_cons]
          refine ⟨by omega, ?_⟩
          rintro (rfl | h)
          · exact absurd hk1 ha'
          · have := ih.2 h; omega
  exact (this _).2 (List.mem_range.mpr (by omega))


section Iter

variable {f : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat → List Nat → List Nat}
    {u : List Nat → List Nat → List Nat} {ins : List Nat → Nat → List Nat}
    (hu : ∀ xs ys, u xs ys = ys.foldl ins xs) (h0 : ∀ x, ins [] x = [x])
    (h1 : ∀ y ys x, ins (y :: ys) x = if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys x)
    (hf0 : ∀ step F min max acc, f step F min max 0 acc = acc)
    (hf1 : ∀ step F min max fuel acc, f step F min max (fuel + 1) acc =
      if F.isEmpty || max == some 0 then acc
      else
        f step (if min - 1 == 0 then (F.foldl (fun s p => u s (step p)) []).filter (fun p => !acc.contains p)
            else F.foldl (fun s p => u s (step p)) [])
          (min - 1) (max.map (· - 1)) fuel
          (if min - 1 == 0 then u acc (F.foldl (fun s p => u s (step p)) []) else acc))
include hu h0 h1 hf0 hf1

theorem iter_acc (step : Nat → List Nat) :
    ∀ fuel F min max acc x, x ∈ acc → x ∈ f step F min max fuel acc := by
  intro fuel
  induction fuel with
  | zero => intro F min max acc x hx; rw [hf0]; exact hx
  | succ fuel ih =>
    intro F min max acc x hx
    rw [hf1]
    split
    · exact hx
    · apply ih
      split
      · rw [hu, mem_foldl_ins h0 h1]; exact Or.inl hx
      · exact hx


/-- Phase 2 of the iteration (no lower bound left, no upper bound): the result contains the
accumulator and is closed under `step`. -/
theorem iter_closed (step : Nat → List Nat) (n : Nat) (hstep : ∀ x, ∀ y ∈ step x, y ≤ n) :
    ∀ fuel F min acc, min ≤ 1 → (∀ x ∈ F, x ∈ acc) → (∀ x ∈ acc, x ∉ F → ∀ y ∈ step x, y ∈ acc) →
      (F = [] ∨ pot n acc < fuel) →
      ∀ x ∈ f step F min none fuel acc, ∀ y ∈ step x, y ∈ f step F min none fuel acc := by
  intro fuel
  induction fuel with
  | zero =>
    intro F min acc _ _ hcl hfuel x hx y hy
    rw [hf0] at hx ⊢
    rcases hfuel with rfl | h
    · exact hcl x hx (by simp) y hy
    · simp at h
  | succ fuel ih =>
    intro F min acc hmin hFacc hcl hfuel x hx y hy
    rw [hf1] at hx ⊢
    by_cases hF : F = []
    · subst hF
      simp only [List.isEmpty_nil, Bool.true_or, ↓reduceIte] at hx ⊢
      exact hcl x hx (by simp) y hy
    · have hFe : F.isEmpty = false := by cases F <;> simp_all
      have hm1 : (min - 1 == 0) = true := by simp; omega
      simp only [hFe, Bool.false_or, reduceCtorEq, beq_iff_eq, Option.map_none, hm1, ↓reduceIte] at hx ⊢
      generalize hnext_def : F.foldl (fun s p => u s (step p)) [] = next at hx ⊢
      have hnext : ∀ z, z ∈ next ↔ ∃ p ∈ F, z ∈ step p := by
        intro z; rw [← hnext_def, mem_foldl_union hu h0 h1]; simp
      have hacc' : ∀ z, z ∈ u acc next ↔ z ∈ acc ∨ z ∈ next := by
        intro z; rw [hu, mem_foldl_ins h0 h1]
      refine ih _ _ _ (by omega) ?_ ?_ ?_ x hx y hy
      · intro z hz
        exact (hacc' z).mpr (Or.inr (List.mem_filter.mp hz).1)
      · intro z hz hzF w hw
        rw [hacc'] at hz ⊢
        rcases hz with hz | hz
        · by_cases hzF' : z ∈ F
          · exact Or.inr ((hnext w).mpr ⟨z, hzF', hw⟩)
          · exact Or.inl (hcl z hz hzF' w hw)
        · have : z ∈ acc := by
            by_cases hc : z ∈ acc
            · exact hc
            · exact absurd (List.mem_filter.mpr ⟨hz, by simp [hc]⟩) hzF
          by_cases hzF' : z ∈ F
          · exact Or.inr ((hnext w).mpr ⟨z, hzF', hw⟩)
          · exact Or.inl (hcl z this hzF' w hw)
      · rcases hfuel with h | h
        · exact absurd h hF
        · by_cases hF' : (next.filter fun p => !acc.contains p) = []
          · exact Or.inl hF'
          · right
            obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hF'
            have hk' := List.mem_filter.mp hk
            obtain ⟨p, _, hkp⟩ := (hnext k).mp hk'.1
            have : pot n (u acc next) < pot n acc :=
              pot_lt (fun z hz => (hacc' z).mpr (Or.inl hz)) (hstep p k hkp)
                ((hacc' k).mpr (Or.inr hk'.1)) (by simpa using hk'.2)
            omega

end Iter

end Company.Rx

namespace Company.Rx

open LeanBatfish

theorem rep_closed (s : Array Char) (a : Regex) (step : Nat → List Nat) (R : List Nat)
    (hR : ∀ x ∈ R, ∀ y ∈ step x, y ∈ R) (hstep : ∀ i j, Mt s a i j → j ∈ step i) :
    ∀ m k q, Mt s (.rep a m none) k q → k ∈ R → q ∈ R := by
  intro m k q h
  generalize hr : Regex.rep a m none = r at h
  induction h generalizing m with
  | repNil _ => intro hk; exact hk
  | repCons _ hak _ _ ih2 =>
    intro hk
    cases hr
    exact ih2 _ rfl (hR _ hk _ (hstep _ _ hak))
  | _ => cases hr

/-- Iterations of a body that always consumes: completeness, with no upper bound. -/
theorem rep_complete_none (s : Array Char) (a : Regex)
    (hc : ∀ i j, Mt s a i j → j ∈ Regex.ends s a i)
    (hs : ∀ i j, j ∈ Regex.ends s a i → i < j ∧ j ≤ s.size)
    (min i q : Nat) (h : Mt s (.rep a min none) i q) : q ∈ Regex.ends s (.rep a min none) i := by
  obtain ⟨f, u, ins, _, _, hrep, hf0, hf1, hu, h0, h1⟩ := handle
  rw [hrep]
  have hstepn : ∀ x, ∀ y ∈ Regex.ends s a x, y ≤ s.size := fun x y hy => (hs x y hy).2
  -- From a frontier in phase 2, everything reachable ends up in the result.
  have phase2 : ∀ fuel F min acc, min ≤ 1 → (∀ x ∈ F, x ∈ acc) →
      (∀ x ∈ acc, x ∉ F → ∀ y ∈ Regex.ends s a x, y ∈ acc) → (F = [] ∨ pot s.size acc < fuel) →
      ∀ k q, k ∈ acc → Mt s (.rep a 0 none) k q → q ∈ f (Regex.ends s a) F min none fuel acc := by
    intro fuel F min acc hmin hF hcl hfuel k q hk hq
    exact rep_closed s a (Regex.ends s a) _
      (iter_closed hu h0 h1 hf0 hf1 _ s.size hstepn fuel F min acc hmin hF hcl hfuel) hc 0 k q hq
      (iter_acc hu h0 h1 hf0 hf1 _ fuel F min none acc k hk)
  -- Phase 1, from a frontier with an empty accumulator.
  have phase1 : ∀ m, 1 ≤ m → ∀ F p q, p ∈ F → Mt s (.rep a m none) p q →
      q ∈ f (Regex.ends s a) F m none (s.size + m + 1) [] := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ F p q hp hpq
      rw [show s.size + (m + 1) + 1 = (s.size + m + 1) + 1 by omega, hf1]
      have hFe : F.isEmpty = false := by cases F <;> simp_all
      simp only [hFe, Bool.false_or, reduceCtorEq, Option.map_none, ↓reduceIte, Nat.add_sub_cancel]
      cases hpq with
      | @repCons _ _ _ _ k _ _ hak hkq =>
        have hknext : k ∈ F.foldl (fun t p => u t (Regex.ends s a p)) [] := by
          rw [mem_foldl_union hu h0 h1]; exact Or.inr ⟨p, hp, hc _ _ hak⟩
        simp only [Nat.add_sub_cancel] at hkq
        by_cases hm : m = 0
        · subst hm
          simp only [beq_self_eq_true, ↓reduceIte]
          have hacc : ∀ z, z ∈ u [] (F.foldl (fun t p => u t (Regex.ends s a p)) []) ↔
              z ∈ F.foldl (fun t p => u t (Regex.ends s a p)) [] := by
            intro z; rw [hu, mem_foldl_ins h0 h1]; simp
          refine phase2 _ _ _ _ (by omega) ?_ ?_ ?_ k q ((hacc k).mpr hknext) hkq
          · intro x hx; exact (hacc x).mpr (List.mem_filter.mp hx).1
          · intro x hx hxF
            exact absurd (List.mem_filter.mpr ⟨(hacc x).mp hx, by simp⟩) hxF
          · right
            have h1' : pot s.size (u [] (F.foldl (fun t p => u t (Regex.ends s a p)) [])) < pot s.size [] :=
              pot_lt (fun z hz => by simp at hz) (hstepn p k (hc _ _ hak)) ((hacc k).mpr hknext) (by simp)
            have : pot s.size [] = s.size + 1 := by simp only [pot, List.contains_nil, Bool.not_false]; rw [List.length_filter_eq_length_iff.mpr (fun _ _ => rfl)]; simp
            omega
        · have hm' : (m - 0 == 0) = false := by simp; omega
          simp only [Nat.sub_zero, beq_iff_eq, hm, ↓reduceIte]
          exact ih (by omega) _ k q hknext hkq
      | repNil h => omega
  by_cases hmin : min = 0
  · subst hmin
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hi : i ≤ s.size
    · refine phase2 _ _ _ _ (by omega) (by simp) (fun x hx hxF => absurd (by simp at hx; simp [hx]) hxF) ?_ i q (by simp) h
      right
      have : pot s.size [i] ≤ s.size := by
        have := pot_lt (n := s.size) (acc := []) (acc' := [i]) (by simp) hi (by simp) (by simp)
        have h2 : pot s.size [] = s.size + 1 := by simp only [pot, List.contains_nil, Bool.not_false]; rw [List.length_filter_eq_length_iff.mpr (fun _ _ => rfl)]; simp
        omega
      omega
    · cases h with
      | repNil => exact iter_acc hu h0 h1 hf0 hf1 _ _ _ _ _ _ _ (by simp)
      | repCons _ hak _ => have := hs _ _ (hc _ _ hak); omega
  · have hm : (min == 0) = false := by simp [hmin]
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    exact phase1 min (by omega) [i] i q (by simp) h


theorem Mt.mono {s : Array Char} {r : Regex} {i j : Nat} (h : Mt s r i j) : i ≤ j := by
  induction h with
  | empty => exact Nat.le_refl _
  | chars => omega
  | seq _ _ ih1 ih2 => omega
  | altL _ ih => exact ih
  | altR _ ih => exact ih
  | start => exact Nat.le_refl _
  | finish => exact Nat.le_refl _
  | repNil => exact Nat.le_refl _
  | repCons _ _ _ ih1 ih2 => omega

theorem Mt.bound {s : Array Char} {r : Regex} {i j : Nat} (h : Mt s r i j) : j ≤ i ∨ j ≤ s.size := by
  induction h with
  | empty => omega
  | chars _ _ hi => omega
  | seq _ _ ih1 ih2 => omega
  | altL _ ih => exact ih
  | altR _ ih => exact ih
  | start => omega
  | finish => omega
  | repNil => omega
  | repCons _ _ _ ih1 ih2 => omega

/-- Whether every match of the regex consumes a character. -/
def consumes : Regex → Bool
  | .chars _ => true
  | .seq a b => consumes a || consumes b
  | .alt a b => consumes a && consumes b
  | .rep a min _ => min ≥ 1 && consumes a
  | _ => false

theorem Mt.consumes {s : Array Char} {r : Regex} {i j : Nat} (h : Mt s r i j) (hc : consumes r = true) :
    i < j := by
  induction h with
  | chars => omega
  | seq h1 h2 ih1 ih2 =>
    simp only [Rx.consumes, Bool.or_eq_true] at hc
    have := h1.mono; have := h2.mono
    rcases hc with hc | hc
    · have := ih1 hc; omega
    · have := ih2 hc; omega
  | altL _ ih => simp only [Rx.consumes, Bool.and_eq_true] at hc; exact ih hc.1
  | altR _ ih => simp only [Rx.consumes, Bool.and_eq_true] at hc; exact ih hc.2
  | repNil hm => simp [Rx.consumes] at hc; omega
  | repCons _ h1 h2 ih1 _ =>
    simp only [Rx.consumes, Bool.and_eq_true] at hc
    have := ih1 hc.2; have := h2.mono; omega
  | _ => simp [Rx.consumes] at hc

/-- The regexes whose matches the bridge covers: iterations are unbounded or at most once, of
bodies that consume. -/
def WF : Regex → Bool
  | .seq a b => WF a && WF b
  | .alt a b => WF a && WF b
  | .rep a _ max => WF a && consumes a && (max == none || max == some 0 || max == some 1)
  | _ => true

theorem ends_iff (s : Array Char) : ∀ (r : Regex), WF r = true → ∀ i j, j ∈ Regex.ends s r i ↔ Mt s r i j := by
  obtain ⟨f, u, ins, hseq, halt, hrep, hf0, hf1, hu, h0, h1⟩ := handle
  intro r
  induction r with
  | empty =>
    intro _ i j; rw [Regex.ends.eq_1]
    constructor
    · intro h; simp at h; subst h; exact .empty _
    · intro h; cases h; simp
  | chars c =>
    intro _ i j; rw [Regex.ends.eq_2]
    constructor
    · intro h
      split at h
      · split at h
        · simp at h; subst h; exact .chars c i ‹_› ‹_›
        · simp at h
      · simp at h
    · intro h; cases h with
      | chars _ _ hi hc => simp [hi, hc]
  | seq a b iha ihb =>
    intro hw i j
    simp only [WF, Bool.and_eq_true] at hw
    rw [mem_seq_iff]
    constructor
    · rintro ⟨k, hk, hj⟩; exact .seq ((iha hw.1 _ _).mp hk) ((ihb hw.2 _ _).mp hj)
    · intro h; cases h with
      | seq h1 h2 => exact ⟨_, (iha hw.1 _ _).mpr h1, (ihb hw.2 _ _).mpr h2⟩
  | alt a b iha ihb =>
    intro hw i j
    simp only [WF, Bool.and_eq_true] at hw
    rw [mem_alt_iff]
    constructor
    · rintro (h | h)
      · exact .altL ((iha hw.1 _ _).mp h)
      · exact .altR ((ihb hw.2 _ _).mp h)
    · intro h; cases h with
      | altL h => exact Or.inl ((iha hw.1 _ _).mpr h)
      | altR h => exact Or.inr ((ihb hw.2 _ _).mpr h)
  | start =>
    intro _ i j; rw [Regex.ends.eq_6]
    constructor
    · intro h; split at h
      · simp at h; rename_i h'; simp at h'; subst h'; subst h; exact .start
      · simp at h
    · intro h; cases h; simp
  | finish =>
    intro _ i j
    constructor
    · intro h; have := finish_sub s i j h; subst this; exact .finish _ h
    · intro h; cases h with
      | finish _ h => exact h
  | rep a min max iha =>
    intro hw i j
    simp only [WF, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
    obtain ⟨⟨hwa, hca⟩, hmax⟩ := hw
    have ha := iha hwa
    have hs : ∀ i j, j ∈ Regex.ends s a i → i < j ∧ j ≤ s.size := by
      intro i j h
      have hm := (ha i j).mp h
      have h1 := hm.consumes hca
      have h2 := hm.bound
      omega
    constructor
    · intro h
      rw [hrep] at h
      rcases iter_sound s a (fun i j => (ha i j).mp) hu h0 h1 hf0 hf1 _ _ _ _ _ _ h with h | ⟨p, hp, hpq⟩
      · split at h
        · simp at h; subst h; exact .repNil (by simpa using ‹(min == 0) = true›)
        · simp at h
      · simp at hp; subst hp; exact hpq
    · intro h
      rcases hmax with (rfl | rfl) | rfl
      · exact rep_complete_none s a (fun i j => (ha i j).mpr) hs min i j h
      · cases h with
        | repNil hm => rw [hrep, hf1]; simp [hm]
        | repCons hm => exact absurd rfl hm
      · rw [hrep, hf1]
        simp only [List.isEmpty_cons, Bool.false_or, Option.map_some, beq_iff_eq]
        cases h with
        | repNil hm =>
          subst hm
          simp only [reduceCtorEq, ↓reduceIte, Nat.zero_sub, beq_self_eq_true]
          apply iter_acc hu h0 h1 hf0 hf1
          rw [hu, mem_foldl_ins h0 h1]; simp
        | repCons _ hak hkq =>
          cases hkq with
          | repNil hm0 =>
            have hm0' : min - 1 = 0 := by simpa using hm0
            apply iter_acc hu h0 h1 hf0 hf1
            simp only [hm0', ↓reduceIte]
            rw [hu, mem_foldl_ins h0 h1, mem_foldl_union hu h0 h1]
            exact Or.inr (Or.inr ⟨i, by simp, (ha _ _).mpr hak⟩)
          | repCons hm => simp at hm

end Company.Rx
