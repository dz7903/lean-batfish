import LeanBatfish

/-!
# A declarative semantics for `Regex.ends`

`Match s r i j`: the regex `r` matches the characters of `s` from position `i` to `j`.
`ends_iff` proves that `Regex.ends` computes exactly these end positions, for regexes whose
repetitions are unbounded (`a*`, `a+`, `a{n,}`) or optional (`a?`).
-/

namespace FT

open LeanBatfish

/-! ## The private helpers of `Regex.ends` -/

def unionE : Σ' U : List Nat → List Nat → List Nat,
    ∀ s a b i, Regex.ends s (.alt a b) i = U (Regex.ends s a i) (Regex.ends s b i) :=
  ⟨_, fun s a b i => by simp only [Regex.ends]; rfl⟩

def U := unionE.1

theorem ends_alt (s : Array Char) (a b : Regex) (i : Nat) :
    Regex.ends s (.alt a b) i = U (Regex.ends s a i) (Regex.ends s b i) := unionE.2 s a b i

def insE : Σ' I : List Nat → Nat → List Nat, ∀ xs ys, U xs ys = ys.foldl I xs :=
  ⟨_, fun _ _ => rfl⟩

def Ins := insE.1

theorem ins_nil (x : Nat) : Ins [] x = [x] := rfl
theorem ins_cons (y : Nat) (ys : List Nat) (x : Nat) :
    Ins (y :: ys) x = if x < y then x :: y :: ys else if x == y then y :: ys else y :: Ins ys x := rfl
theorem U_def (xs ys : List Nat) : U xs ys = ys.foldl Ins xs := rfl

def iterE : Σ' It : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat → List Nat → List Nat,
    ∀ s a mn mx i, Regex.ends s (.rep a mn mx) i =
      It (Regex.ends s a) [i] mn mx (s.size + mn + 1) (if mn == 0 then [i] else []) :=
  ⟨_, fun s a mn mx i => by simp only [Regex.ends]; rfl⟩

def It := iterE.1

theorem ends_rep (s : Array Char) (a : Regex) (mn : Nat) (mx : Option Nat) (i : Nat) :
    Regex.ends s (.rep a mn mx) i =
      It (Regex.ends s a) [i] mn mx (s.size + mn + 1) (if mn == 0 then [i] else []) :=
  iterE.2 s a mn mx i

theorem it_zero (step : Nat → List Nat) f m mx acc : It step f m mx 0 acc = acc := rfl

theorem it_succ (step : Nat → List Nat) frontier min max n acc : It step frontier min max (n+1) acc =
    if frontier.isEmpty || max == some 0 then acc
    else
      It step (if min - 1 == 0 then (frontier.foldl (fun s p => U s (step p)) []).filter
          (fun p => !acc.contains p) else frontier.foldl (fun s p => U s (step p)) [])
        (min - 1) (max.map (· - 1)) n
        (if min - 1 == 0 then U acc (frontier.foldl (fun s p => U s (step p)) []) else acc) := rfl

theorem ends_seq (s : Array Char) (a b : Regex) (i : Nat) :
    Regex.ends s (.seq a b) i = (Regex.ends s a i).foldl (fun acc j => U acc (Regex.ends s b j)) [] := by
  simp only [Regex.ends]; rfl

theorem ends_empty (s : Array Char) (i : Nat) : Regex.ends s .empty i = [i] := by
  simp only [Regex.ends]

/-! ## Membership in unions -/

theorem mem_ins {xs : List Nat} {x y : Nat} : y ∈ Ins xs x ↔ y ∈ xs ∨ y = x := by
  induction xs with
  | nil => simp [ins_nil]
  | cons z zs ih =>
    rw [ins_cons]
    by_cases h1 : x < z
    · simp only [h1, ite_true, List.mem_cons]; simp only [or_comm, or_left_comm, or_assoc]
    · simp only [h1, ite_false]
      by_cases h2 : x = z
      · subst h2; simp; exact fun h => Or.inl h
      · simp only [beq_iff_eq, h2, ite_false, List.mem_cons, ih]; simp only [or_comm, or_left_comm, or_assoc]

theorem mem_foldl_ins {ys xs : List Nat} {y : Nat} : y ∈ ys.foldl Ins xs ↔ y ∈ xs ∨ y ∈ ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons z zs ih => simp only [List.foldl_cons, ih, mem_ins, List.mem_cons]; simp only [or_comm, or_left_comm, or_assoc]

theorem mem_U {xs ys : List Nat} {y : Nat} : y ∈ U xs ys ↔ y ∈ xs ∨ y ∈ ys := by
  rw [U_def, mem_foldl_ins]

theorem mem_foldl_U {l init : List Nat} {f : Nat → List Nat} {y : Nat} :
    y ∈ l.foldl (fun acc j => U acc (f j)) init ↔ y ∈ init ∨ ∃ j ∈ l, y ∈ f j := by
  induction l generalizing init with
  | nil => simp
  | cons z zs ih =>
    simp only [List.foldl_cons, ih, mem_U, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨j, hj, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨z, Or.inl rfl, h⟩
      · exact Or.inr ⟨j, Or.inr hj, h⟩
    · rintro (h | ⟨j, (rfl | hj), h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨j, hj, h⟩

/-! ## The semantics -/

def RepN (P : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, i, j => j = i
  | n+1, i, j => ∃ k, P i k ∧ RepN P n k j

def Match (s : Array Char) : Regex → Nat → Nat → Prop
  | .empty, i, j => j = i
  | .chars c, i, j => j ∈ Regex.ends s (.chars c) i
  | .seq a b, i, j => ∃ k, Match s a i k ∧ Match s b k j
  | .alt a b, i, j => Match s a i j ∨ Match s b i j
  | .rep a mn mx, i, j => ∃ n, mn ≤ n ∧ (∀ m, mx = some m → n ≤ m) ∧ RepN (Match s a) n i j
  | .start, i, j => j ∈ Regex.ends s .start i
  | .finish, i, j => j ∈ Regex.ends s .finish i

/-- Repetitions are unbounded, or optional. -/
def simpleB : Regex → Bool
  | .seq a b => simpleB a && simpleB b
  | .alt a b => simpleB a && simpleB b
  | .rep a mn mx => simpleB a && (mx.isNone || (mn == 0 && mx == some 1))
  | _ => true

/-! ## Bounds -/

theorem it_bound (step : Nat → List Nat) (Q : Nat → Prop) (hstep : ∀ p, Q p → ∀ q ∈ step p, Q q) :
    ∀ fuel F m mx acc, (∀ x ∈ F, Q x) → (∀ x ∈ acc, Q x) → ∀ y ∈ It step F m mx fuel acc, Q y := by
  intro fuel
  induction fuel with
  | zero => intro F m mx acc _ hA y hy; exact hA y hy
  | succ n ih =>
    intro F m mx acc hF hA y hy
    rw [it_succ] at hy
    have hnext : ∀ x ∈ F.foldl (fun s p => U s (step p)) [], Q x := by
      intro x hx
      rcases mem_foldl_U.mp hx with h | ⟨j, hj, h⟩
      · simp at h
      · exact hstep j (hF j hj) x h
    split at hy
    · exact hA y hy
    · refine ih _ _ _ _ ?_ ?_ y hy
      · intro x hx
        split at hx
        · exact hnext x (List.mem_filter.mp hx).1
        · exact hnext x hx
      · intro x hx
        split at hx
        · rcases mem_U.mp hx with h | h
          · exact hA x h
          · exact hnext x h
        · exact hA x hx

theorem ends_bound (s : Array Char) : ∀ (r : Regex) (i j : Nat), i ≤ s.size →
    j ∈ Regex.ends s r i → i ≤ j ∧ j ≤ s.size := by
  intro r
  induction r with
  | empty => intro i j hi hj; rw [ends_empty] at hj; simp at hj; omega
  | chars c =>
    intro i j hi hj
    simp only [Regex.ends] at hj
    split at hj
    · split at hj
      · simp at hj; omega
      · simp at hj
    · simp at hj
  | seq a b iha ihb =>
    intro i j hi hj
    rw [ends_seq] at hj
    rcases mem_foldl_U.mp hj with h | ⟨k, hk, h⟩
    · simp at h
    · have := iha i k hi hk
      have := ihb k j this.2 h
      omega
  | alt a b iha ihb =>
    intro i j hi hj
    rw [ends_alt] at hj
    rcases mem_U.mp hj with h | h
    · exact iha i j hi h
    · exact ihb i j hi h
  | rep a mn mx iha =>
    intro i j hi hj
    rw [ends_rep] at hj
    refine it_bound (Regex.ends s a) (fun x => i ≤ x ∧ x ≤ s.size) ?_ _ _ _ _ _ ?_ ?_ j hj
    · intro p hp q hq
      have := iha p q hp.2 hq
      omega
    · intro x hx; simp at hx; omega
    · intro x hx
      split at hx
      · simp at hx; omega
      · simp at hx
  | start =>
    intro i j hi hj
    simp only [Regex.ends] at hj
    split at hj <;> simp at hj <;> omega
  | finish =>
    intro i j hi hj
    simp only [Regex.ends] at hj
    split at hj
    · simp at hj; omega
    · split at hj
      · split at hj <;> simp at hj <;> omega
      · split at hj
        · split at hj <;> simp at hj <;> omega
        · simp at hj

/-! ## Iteration -/

section Iter

variable (step : Nat → List Nat) (size : Nat)

def Star (a j : Nat) : Prop := ∃ n, RepN (fun p q => q ∈ step p) n a j

def cnt (A : List Nat) : Nat := (List.range (size + 1)).countP (fun x => !A.contains x)

theorem countP_lt {l : List Nat} {p q : Nat → Bool} (hpq : ∀ x ∈ l, p x = true → q x = true)
    (h : ∃ x ∈ l, q x = true ∧ p x = false) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.countP_cons]
    have hle : ys.countP p ≤ ys.countP q :=
      List.countP_mono_left (fun x hx hp => hpq x (List.mem_cons_of_mem _ hx) hp)
    obtain ⟨x, hx, hqx, hpx⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hqx, hpx]; omega
    · have := ih (fun z hz hp => hpq z (List.mem_cons_of_mem _ hz) hp) ⟨x, hx, hqx, hpx⟩
      have hy := hpq y (List.mem_cons_self)
      split <;> split <;> simp_all <;> omega

theorem star_closed (A : List Nat) (hA : ∀ x ∈ A, ∀ q ∈ step x, q ∈ A) :
    ∀ n a j, a ∈ A → RepN (fun p q => q ∈ step p) n a j → j ∈ A := by
  intro n
  induction n with
  | zero => intro a j ha h; simp [RepN] at h; subst h; exact ha
  | succ n ih =>
    intro a j ha h
    obtain ⟨k, hk, h⟩ := h
    exact ih k j (hA a ha k hk) h

theorem phase2 (G : Nat → Prop) (hstepB : ∀ p ≤ size, ∀ q ∈ step p, q ≤ size)
    (hG : ∀ p, G p → ∀ q ∈ step p, G q) :
    ∀ fuel F A, (∀ x ∈ F, x ∈ A) → (∀ x ∈ A, G x) → (∀ x ∈ A, x ≤ size) →
      (∀ x ∈ A, x ∉ F → ∀ q ∈ step x, q ∈ A) → (∀ j, G j → ∃ a ∈ A, Star step a j) →
      (F ≠ [] → cnt size A < fuel) →
      ∀ j, (j ∈ It step F 0 none fuel A ↔ G j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro F A hFA hAG _ hcl hreach hmeas j
    have hF : F = [] := by
      by_cases h : F = []
      · exact h
      · have := hmeas h; omega
    subst hF
    rw [it_zero]
    refine ⟨hAG j, fun hj => ?_⟩
    obtain ⟨a, ha, n, hn⟩ := hreach j hj
    exact star_closed step A (fun x hx => hcl x hx (by simp)) n a j ha hn
  | succ n ih =>
    intro F A hFA hAG hAB hcl hreach hmeas j
    rw [it_succ]
    by_cases hF : F = []
    · subst hF
      simp only [List.isEmpty_nil, Bool.true_or, if_true]
      refine ⟨hAG j, fun hj => ?_⟩
      obtain ⟨a, ha, m, hm⟩ := hreach j hj
      exact star_closed step A (fun x hx => hcl x hx (by simp)) m a j ha hm
    · have hne : F.isEmpty = false := by cases F <;> simp_all
      simp only [hne, Bool.false_or, reduceCtorEq, beq_iff_eq, Option.map_none]
      simp only [show (none : Option Nat) = some 0 ↔ False by simp, decide_false, if_false,
        Nat.zero_sub, if_true]
      have hmn : ∀ x, x ∈ F.foldl (fun s p => U s (step p)) [] ↔ ∃ f ∈ F, x ∈ step f := by
        intro x; rw [mem_foldl_U]; simp
      generalize F.foldl (fun s p => U s (step p)) [] = next at hmn ⊢
      apply ih
      · intro x hx
        exact mem_U.mpr (Or.inr (List.mem_filter.mp hx).1)
      · intro x hx
        rcases mem_U.mp hx with h | h
        · exact hAG x h
        · obtain ⟨f, hf, hx⟩ := (hmn x).mp h
          exact hG f (hAG f (hFA f hf)) x hx
      · intro x hx
        rcases mem_U.mp hx with h | h
        · exact hAB x h
        · obtain ⟨f, hf, hx⟩ := (hmn x).mp h
          exact hstepB f (hAB f (hFA f hf)) x hx
      · intro x hx hxF q hq
        by_cases hxA : x ∈ A
        · by_cases hxF' : x ∈ F
          · exact mem_U.mpr (Or.inr ((hmn q).mpr ⟨x, hxF', hq⟩))
          · exact mem_U.mpr (Or.inl (hcl x hxA hxF' q hq))
        · exfalso
          rcases mem_U.mp hx with h | h
          · exact hxA h
          · exact hxF (List.mem_filter.mpr ⟨h, by simpa [List.contains_iff_mem] using hxA⟩)
      · intro j hj
        obtain ⟨a, ha, hs⟩ := hreach j hj
        exact ⟨a, mem_U.mpr (Or.inl ha), hs⟩
      · intro hne'
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne'
        have hx' := List.mem_filter.mp hx
        have hxA : x ∉ A := by simpa [List.contains_iff_mem] using hx'.2
        have hxs : x ≤ size := by
          obtain ⟨f, hf, hxf⟩ := (hmn x).mp hx'.1
          exact hstepB f (hAB f (hFA f hf)) x hxf
        have hlt : cnt size (U A next) < cnt size A := by
          unfold cnt
          apply countP_lt
          · intro y _ hy
            simp only [Bool.not_eq_true', List.contains_iff_mem] at hy ⊢
            cases hc : A.contains y
            · rfl
            · simp only [List.contains_iff_mem] at hc
              have : (U A next).contains y = true := by
                simp [List.contains_iff_mem, mem_U, hc]
              simp_all
          · refine ⟨x, List.mem_range.mpr (by omega), ?_, ?_⟩
            · simpa [List.contains_iff_mem] using hxA
            · simp [List.contains_iff_mem, mem_U, hx'.1]
        have := hmeas hF
        omega

theorem repN_snoc {P : Nat → Nat → Prop} : ∀ n i p q, RepN P n i p → P p q → RepN P (n+1) i q := by
  intro n
  induction n with
  | zero => intro i p q h hp; simp [RepN] at h; subst h; exact ⟨q, hp, rfl⟩
  | succ n ih =>
    intro i p q h hp
    obtain ⟨k, hk, h⟩ := h
    exact ⟨k, hk, ih k p q h hp⟩

theorem cnt_lt {A : List Nat} {x : Nat} (hx : x ∈ A) (hxs : x ≤ size) : cnt size A < size + 1 := by
  unfold cnt
  have h := countP_lt (l := List.range (size+1)) (p := fun x => !A.contains x) (q := fun _ => true)
    (fun _ _ _ => rfl) ⟨x, List.mem_range.mpr (by omega), rfl, by simp [List.contains_iff_mem, hx]⟩
  simpa using h

theorem it_unbounded0 (hstepB : ∀ p ≤ size, ∀ q ∈ step p, q ≤ size) (i : Nat) (hi : i ≤ size) :
    ∀ j, j ∈ It step [i] 0 none (size + 1) [i] ↔ ∃ n, RepN (fun p q => q ∈ step p) n i j := by
  apply phase2 step size _ hstepB
  · intro p ⟨n, hn⟩ q hq; exact ⟨n+1, repN_snoc n i p q hn hq⟩
  · intro x hx; exact hx
  · intro x hx; simp at hx; subst hx; exact ⟨0, rfl⟩
  · intro x hx; simp at hx; omega
  · intro x hx hxF; exact absurd hx hxF
  · intro j hj; exact ⟨i, by simp, hj⟩
  · intro _; exact cnt_lt size (x := i) (by simp) hi

theorem it_unbounded_pos (hstepB : ∀ p ≤ size, ∀ q ∈ step p, q ≤ size) :
    ∀ m, 1 ≤ m → ∀ F fuel, (∀ f ∈ F, f ≤ size) → size + m + 1 ≤ fuel →
    ∀ j, j ∈ It step F m none fuel [] ↔ ∃ f ∈ F, ∃ n, m ≤ n ∧ RepN (fun p q => q ∈ step p) n f j := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro F fuel hF hfuel j
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    rw [it_succ]
    by_cases hFe : F = []
    · subst hFe; simp
    · have hne : F.isEmpty = false := by cases F <;> simp_all
      simp only [hne, Bool.false_or, Option.map_none]
      simp only [show ((none : Option Nat) == some 0) = false by rfl, ite_false]
      have hmn : ∀ x, x ∈ F.foldl (fun s p => U s (step p)) [] ↔ ∃ f ∈ F, x ∈ step f := by
        intro x; rw [mem_foldl_U]; simp
      generalize F.foldl (fun s p => U s (step p)) [] = next at hmn ⊢
      have hnB : ∀ x ∈ next, x ≤ size := by
        intro x hx; obtain ⟨f, hf, hx⟩ := (hmn x).mp hx; exact hstepB f (hF f hf) x hx
      cases m with
      | zero =>
        simp only [Nat.add_one_sub_one, BEq.rfl, ite_true]
        have hfil : next.filter (fun p => !([] : List Nat).contains p) = next := by
          simp
        rw [hfil]
        apply phase2 step size _ hstepB
        · intro p ⟨f, hf, n, hn1, hn⟩ q hq; exact ⟨f, hf, n+1, by omega, repN_snoc n f p q hn hq⟩
        · intro x hx; exact mem_U.mpr (Or.inr hx)
        · intro x hx
          rcases mem_U.mp hx with h | h
          · simp at h
          · obtain ⟨f, hf, hx⟩ := (hmn x).mp h; exact ⟨f, hf, 1, by omega, x, hx, rfl⟩
        · intro x hx
          rcases mem_U.mp hx with h | h
          · simp at h
          · exact hnB x h
        · intro x hx hxF
          rcases mem_U.mp hx with h | h
          · simp at h
          · exact absurd h hxF
        · intro j ⟨f, hf, n, hn1, hn⟩
          cases n with
          | zero => omega
          | succ n =>
            obtain ⟨k, hk, hn⟩ := hn
            exact ⟨k, mem_U.mpr (Or.inr ((hmn k).mpr ⟨f, hf, hk⟩)), n, hn⟩
        · intro hne'
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne'
          have := cnt_lt size (A := U [] next) (x := x) (mem_U.mpr (Or.inr hx)) (hnB x hx)
          omega
      | succ m =>
        simp only [show m + 1 + 1 - 1 = m + 1 by omega, show (m + 1 == 0) = false by rfl, ite_false, Bool.false_eq_true]
        rw [ih (by omega) next fuel' hnB (by omega) j]
        constructor
        · rintro ⟨f', hf', n, hn1, hn⟩
          obtain ⟨f, hf, hk⟩ := (hmn f').mp hf'
          exact ⟨f, hf, n+1, by omega, f', hk, hn⟩
        · rintro ⟨f, hf, n, hn1, hn⟩
          cases n with
          | zero => omega
          | succ n =>
            obtain ⟨k, hk, hn⟩ := hn
            exact ⟨k, (hmn k).mpr ⟨f, hf, hk⟩, n, by omega, hn⟩

theorem it_opt (i : Nat) : ∀ j, j ∈ It step [i] 0 (some 1) (size + 1) [i] ↔ j = i ∨ j ∈ step i := by
  intro j
  rw [it_succ]
  simp only [List.isEmpty_cons, Bool.false_or, show (some 1 == some 0) = false by rfl, ite_false,
    Option.map_some, Nat.zero_sub, BEq.rfl, ite_true, List.foldl_cons, List.foldl_nil, Bool.false_eq_true]
  have key : ∀ F acc, j ∈ It step F 0 (some (1 - 1)) size acc ↔ j ∈ acc := by
    intro F acc
    cases size with
    | zero => rw [it_zero]
    | succ n => rw [it_succ]; simp
  rw [key, mem_U, mem_U]
  simp

end Iter

theorem repN_congr (size : Nat) {P Q : Nat → Nat → Prop} (hPQ : ∀ p ≤ size, ∀ q, P p q ↔ Q p q)
    (hPB : ∀ p ≤ size, ∀ q, P p q → q ≤ size) : ∀ n i j, i ≤ size → (RepN P n i j ↔ RepN Q n i j) := by
  intro n
  induction n with
  | zero => intro i j _; exact Iff.rfl
  | succ n ih =>
    intro i j hi
    constructor
    · rintro ⟨k, hk, h⟩
      exact ⟨k, (hPQ i hi k).mp hk, (ih k j (hPB i hi k hk)).mp h⟩
    · rintro ⟨k, hk, h⟩
      have hk' := (hPQ i hi k).mpr hk
      exact ⟨k, hk', (ih k j (hPB i hi k hk')).mpr h⟩

/-- **`Regex.ends` computes the semantics.** -/
theorem ends_iff (s : Array Char) : ∀ (r : Regex), simpleB r = true → ∀ i j, i ≤ s.size →
    (j ∈ Regex.ends s r i ↔ Match s r i j) := by
  intro r
  induction r with
  | empty => intro _ i j _; rw [ends_empty]; simp [Match]
  | chars c => intro _ i j _; rfl
  | start => intro _ i j _; rfl
  | finish => intro _ i j _; rfl
  | seq a b iha ihb =>
    intro hs i j hi
    simp only [simpleB, Bool.and_eq_true] at hs
    rw [ends_seq, mem_foldl_U]
    simp only [List.not_mem_nil, false_or, Match]
    constructor
    · rintro ⟨k, hk, h⟩
      have hkb := (ends_bound s a i k hi hk).2
      exact ⟨k, (iha hs.1 i k hi).mp hk, (ihb hs.2 k j hkb).mp h⟩
    · rintro ⟨k, hk, h⟩
      have hk' := (iha hs.1 i k hi).mpr hk
      have hkb := (ends_bound s a i k hi hk').2
      exact ⟨k, hk', (ihb hs.2 k j hkb).mpr h⟩
  | alt a b iha ihb =>
    intro hs i j hi
    simp only [simpleB, Bool.and_eq_true] at hs
    rw [ends_alt, mem_U, iha hs.1 i j hi, ihb hs.2 i j hi]
    rfl
  | rep a mn mx iha =>
    intro hs i j hi
    simp only [simpleB, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
      beq_iff_eq] at hs
    obtain ⟨ha, hmx⟩ := hs
    have hstepB : ∀ p ≤ s.size, ∀ q ∈ Regex.ends s a p, q ≤ s.size :=
      fun p hp q hq => (ends_bound s a p q hp hq).2
    have hcong := repN_congr s.size (P := fun p q => q ∈ Regex.ends s a p) (Q := Match s a)
      (fun p hp q => iha ha p q hp) (fun p hp q hq => hstepB p hp q hq)
    rw [ends_rep]
    simp only [Match]
    rcases hmx with rfl | ⟨rfl, rfl⟩
    · by_cases hmn : mn = 0
      · subst hmn
        simp only [BEq.rfl, ite_true, Nat.add_zero]
        rw [it_unbounded0 _ _ hstepB i hi]
        constructor
        · rintro ⟨n, hn⟩; exact ⟨n, Nat.zero_le _, by simp, (hcong n i j hi).mp hn⟩
        · rintro ⟨n, _, _, hn⟩; exact ⟨n, (hcong n i j hi).mpr hn⟩
      · simp only [show (mn == 0) = false by simpa using hmn, ite_false, Bool.false_eq_true]
        rw [it_unbounded_pos _ _ hstepB mn (by omega) [i] _ (by simpa using hi) (Nat.le_refl _)]
        constructor
        · rintro ⟨f, hf, n, hn1, hn⟩
          simp at hf; subst hf
          exact ⟨n, hn1, by simp, (hcong n f j hi).mp hn⟩
        · rintro ⟨n, hn1, _, hn⟩; exact ⟨i, by simp, n, hn1, (hcong n i j hi).mpr hn⟩
    · simp only [BEq.rfl, ite_true, Nat.add_zero]
      rw [it_opt _ _ i]
      constructor
      · rintro (rfl | h)
        · exact ⟨0, Nat.le_refl _, by simp, rfl⟩
        · exact ⟨1, by omega, by simp, j, (iha ha i j hi).mp h, rfl⟩
      · rintro ⟨n, _, hn1, hn⟩
        have hn1 := hn1 1 rfl
        cases n with
        | zero => exact Or.inl hn
        | succ n =>
          cases n with
          | zero =>
            obtain ⟨k, hk, hkj⟩ := hn
            simp only [RepN] at hkj; subst hkj
            exact Or.inr ((iha ha i _ hi).mpr hk)
          | succ n => omega

/-- `Matcher.find` by the semantics. -/
theorem find_iff (r : Regex) (hs : simpleB r = true) (str : String) :
    r.find str = true ↔ ∃ i j, i ≤ str.toList.toArray.size ∧ Match str.toList.toArray r i j := by
  unfold Regex.find
  simp only [List.any_eq_true, List.mem_range, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨i, hi, hne⟩
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨i, j, by omega, (ends_iff _ r hs i j (by omega)).mp hj⟩
  · rintro ⟨i, j, hi, hm⟩
    exact ⟨i, by omega, List.ne_nil_of_mem ((ends_iff _ r hs i j hi).mpr hm)⟩

end FT
