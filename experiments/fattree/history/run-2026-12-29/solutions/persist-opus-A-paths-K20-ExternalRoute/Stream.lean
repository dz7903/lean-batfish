import experiments.fattree.runs.trial.Deriv

/-!
# `Regex.find` as a fold over the characters

`find_stream`: for a string of digits and spaces, `Regex.find` is `acceptT`, which reads the
string once, keeping a set of residual regexes (partial derivatives) and whether a match has
been seen.
-/

namespace FT

open LeanBatfish

/-! ## Sets of residuals -/

def req : Regex → Regex → Bool
  | .empty, .empty => true
  | .chars a, .chars b => decide (a = b)
  | .seq a b, .seq c d => req a c && req b d
  | .alt a b, .alt c d => req a c && req b d
  | .rep a m x, .rep b n y => req a b && m == n && x == y
  | .start, .start => true
  | .finish, .finish => true
  | _, _ => false

theorem req_eq : ∀ a b : Regex, req a b = true → a = b := by
  intro a
  induction a with
  | empty => intro b h; cases b <;> simp_all [req]
  | chars c => intro b h; cases b <;> simp_all [req]
  | start => intro b h; cases b <;> simp_all [req]
  | finish => intro b h; cases b <;> simp_all [req]
  | seq a1 a2 ih1 ih2 =>
    intro b h; cases b <;> simp only [req, Bool.and_eq_true, reduceCtorEq] at h
    rw [ih1 _ h.1, ih2 _ h.2]
  | alt a1 a2 ih1 ih2 =>
    intro b h; cases b <;> simp only [req, Bool.and_eq_true, reduceCtorEq] at h
    rw [ih1 _ h.1, ih2 _ h.2]
  | rep a m x ih =>
    intro b h; cases b <;> simp only [req, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
    rw [ih _ h1]

def ckey (c : CharClass) : Nat :=
  c.ranges.foldl (fun h (lo, hi) => (h * 131 + lo.toNat * 7 + hi.toNat) % 1000000007)
    (if c.negated then 3 else 5)

def rkey : Regex → Nat
  | .empty => 1
  | .chars c => (ckey c * 17 + 2) % 1000000007
  | .seq a b => (rkey a * 31 + rkey b * 37 + 3) % 1000000007
  | .alt a b => (rkey a * 41 + rkey b * 43 + 4) % 1000000007
  | .rep a m x => (rkey a * 47 + m * 53 + (x.getD 1000) * 59 + 5) % 1000000007
  | .start => 6
  | .finish => 7

def insR (x : Regex) : List Regex → List Regex
  | [] => [x]
  | y :: ys => if req x y then y :: ys else if rkey x ≤ rkey y then x :: y :: ys else y :: insR x ys

theorem mem_insR {x z : Regex} : ∀ {l : List Regex}, z ∈ insR x l ↔ z = x ∨ z ∈ l := by
  intro l
  induction l with
  | nil => simp [insR]
  | cons y ys ih =>
    simp only [insR]
    split
    · rename_i h
      have := req_eq _ _ h
      subst this
      simp
    · split
      · simp
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

def normL (l : List Regex) : List Regex := l.foldl (fun acc x => insR x acc) []

theorem mem_normL {z : Regex} {l : List Regex} : z ∈ normL l ↔ z ∈ l := by
  unfold normL
  suffices h : ∀ acc, z ∈ l.foldl (fun acc x => insR x acc) acc ↔ z ∈ acc ∨ z ∈ l by
    simpa using h []
  induction l with
  | nil => simp
  | cons y ys ih =>
    intro acc
    simp only [List.foldl_cons, ih, mem_insR, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

/-! ## The fold -/

def stepT (r : Regex) (T : List Regex × Bool) (st : Bool) (c : Char) : List Regex × Bool :=
  (normL (r :: T.1.flatMap (fun ρ => deriv ρ st c)), T.2 || T.1.any (fun ρ => nullable ρ st (some c)))

def runT (r : Regex) : List Char → Bool → List Regex × Bool → List Regex × Bool
  | [], _, T => T
  | c :: cs, st, T => runT r cs false (stepT r T st c)

def finalT (T : List Regex × Bool) (st : Bool) : Bool := T.2 || T.1.any (fun ρ => nullable ρ st none)

def acceptT (r : Regex) (cs : List Char) : Bool := finalT (runT r cs true ([r], false)) cs.isEmpty

theorem runT_snoc (r : Regex) (c : Char) : ∀ (l : List Char) st T,
    runT r (l ++ [c]) st T = stepT r (runT r l st T) (st && l.isEmpty) c := by
  intro l
  induction l with
  | nil => intro st T; simp [runT]
  | cons d l ih => intro st T; simp [runT, ih]

theorem find_stream (r : Regex) (hok : okB r = true) (str : String)
    (hsafe : ∀ c ∈ str.toList, c ∈ alpha) : r.find str = acceptT r str.toList := by
  have hsimp := okB_simple r hok
  generalize hl : str.toList = l at hsafe
  have hs : SafeArr l.toArray := by
    intro k hk; simp only [List.getElem_toArray]; exact hsafe _ (List.getElem_mem _)
  -- the invariant
  have inv : ∀ k, k ≤ l.length →
      (∀ ρ ∈ (runT r (l.take k) true ([r], false)).1, okB ρ = true) ∧
      (∀ j, (∃ i ≤ k, Match l.toArray r i j ∧ k ≤ j) ↔
        ∃ ρ ∈ (runT r (l.take k) true ([r], false)).1, Match l.toArray ρ k j) ∧
      ((runT r (l.take k) true ([r], false)).2 = true ↔
        ∃ j < k, ∃ i ≤ j, Match l.toArray r i j) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, runT, List.mem_singleton, forall_eq, hok, true_and,
        Bool.false_eq_true, false_iff, Nat.not_lt_zero, false_and, exists_false, not_false_eq_true]
      refine ⟨fun j => ?_, trivial⟩
      constructor
      · rintro ⟨i, hi, h, _⟩
        have : i = 0 := by omega
        subst this; exact ⟨r, rfl, h⟩
      · rintro ⟨ρ, rfl, h⟩; exact ⟨0, Nat.le_refl _, h, Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      obtain ⟨hA, hB, hC⟩ := ih (by omega)
      have htake : l.take (k+1) = l.take k ++ [l[k]] := by
        rw [List.take_succ, List.getElem?_eq_getElem (by omega)]; rfl
      have hst : (true && (l.take k).isEmpty) = (k == 0) := by
        cases k with
        | zero => simp
        | succ n => cases l with
          | nil => simp at hk
          | cons _ _ => simp
      rw [htake, runT_snoc, hst]
      generalize runT r (l.take k) true ([r], false) = T at hA hB hC
      have hkk : k < l.toArray.size := by simp; omega
      have hck : l[k] = l.toArray[k] := by simp
      refine ⟨?_, ?_, ?_⟩
      · intro ρ hρ
        simp only [stepT, mem_normL, List.mem_cons, List.mem_flatMap] at hρ
        rcases hρ with rfl | ⟨ρ', hρ', h⟩
        · exact hok
        · exact deriv_ok ρ' _ _ (hA ρ' hρ') ρ h
      · intro j
        simp only [stepT, mem_normL, List.mem_cons, List.mem_flatMap]
        constructor
        · rintro ⟨i, hi, h, hj⟩
          by_cases hik : i = k + 1
          · subst hik; exact ⟨r, Or.inl rfl, h⟩
          · obtain ⟨ρ, hρ, hm⟩ := (hB j).mp ⟨i, by omega, h, by omega⟩
            obtain ⟨ρ', hρ', hm'⟩ := (deriv_iff _ hs ρ (hA ρ hρ) k j hkk).mp ⟨hm, by omega⟩
            exact ⟨ρ', Or.inr ⟨ρ, hρ, by rw [hck]; exact hρ'⟩, hm'⟩
        · rintro ⟨ρ', rfl | ⟨ρ, hρ, hρ'⟩, hm⟩
          · exact ⟨k+1, Nat.le_refl _, hm, (match_bound hsimp (by simp; omega) hm).1⟩
          · rw [hck] at hρ'
            have ⟨h1, h2⟩ := (deriv_iff _ hs ρ (hA ρ hρ) k j hkk).mpr ⟨ρ', hρ', hm⟩
            obtain ⟨i, hi, h, _⟩ := (hB j).mpr ⟨ρ, hρ, h1⟩
            exact ⟨i, by omega, h, by omega⟩
      · simp only [stepT, Bool.or_eq_true, List.any_eq_true, hC]
        have hnull : ∀ ρ ∈ T.1, (nullable ρ (k == 0) (some l[k]) = true ↔ Match l.toArray ρ k k) := by
          intro ρ hρ
          have hk' : l.toArray[k]? = some l[k] := by
            simp [List.getElem?_eq_getElem (by omega : k < l.length)]
          rw [nullable_iff _ hs ρ (okB_simple ρ (hA ρ hρ)) k (by simp; omega), hk']
        constructor
        · rintro (⟨j, hj, h⟩ | ⟨ρ, hρ, hn⟩)
          · exact ⟨j, by omega, h⟩
          · obtain ⟨i, hi, h, _⟩ := (hB k).mpr ⟨ρ, hρ, (hnull ρ hρ).mp hn⟩
            exact ⟨k, by omega, i, hi, h⟩
        · rintro ⟨j, hj, i, hi, h⟩
          by_cases hjk : j = k
          · subst hjk
            obtain ⟨ρ, hρ, hm⟩ := (hB j).mp ⟨i, hi, h, Nat.le_refl _⟩
            exact Or.inr ⟨ρ, hρ, (hnull ρ hρ).mpr hm⟩
          · exact Or.inl ⟨j, by omega, i, hi, h⟩
  obtain ⟨hA, hB, hC⟩ := inv l.length (Nat.le_refl _)
  rw [List.take_length] at hA hB hC
  rw [Bool.eq_iff_iff, ← hl, find_iff r hsimp str, hl, iff_comm]
  unfold acceptT finalT
  generalize runT r l true ([r], false) = T at hA hB hC
  simp only [List.size_toArray]
  have hsz : l.toArray.size = l.length := by simp
  cases hT : (T.2 || T.1.any (fun ρ => nullable ρ l.isEmpty none))
  · simp only [Bool.or_eq_false_iff, List.any_eq_false] at hT
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro i j hi hm
    have hb := match_bound hsimp (by simpa using hi) hm
    simp only [List.size_toArray] at hb
    by_cases hjl : j = l.length
    · rw [hjl] at hm
      obtain ⟨ρ, hρ, hm'⟩ := (hB l.length).mp ⟨i, by omega, hm, Nat.le_refl _⟩
      have := (nullable_iff _ hs ρ (okB_simple ρ (hA ρ hρ)) l.length (by simp)).mp hm'
      have hn := hT.2 ρ hρ
      simp only [List.getElem?_toArray, List.getElem?_eq_none (Nat.le_refl _)] at this
      have he : (l.length == 0) = l.isEmpty := by
        cases l <;> simp
      rw [he] at this
      exact hn this
    · have := hC.mpr ⟨j, by omega, i, hb.1, hm⟩
      rw [hT.1] at this; cases this
  · simp only [Bool.or_eq_true, List.any_eq_true] at hT
    simp only [true_iff]
    rcases hT with h | ⟨ρ, hρ, hn⟩
    · obtain ⟨j, hj, i, hi, hm⟩ := hC.mp h
      exact ⟨i, j, by first | omega | (simp; omega), hm⟩
    · have he : (l.length == 0) = l.isEmpty := by cases l <;> simp
      have := (nullable_iff _ hs ρ (okB_simple ρ (hA ρ hρ)) l.length (by simp)).mpr (by
        simp only [List.getElem?_toArray, List.getElem?_eq_none (Nat.le_refl _), List.size_toArray]
        rw [he]; exact hn)
      obtain ⟨i, hi, hm, _⟩ := (hB l.length).mpr ⟨ρ, hρ, this⟩
      exact ⟨i, l.length, by first | omega | (simp; omega), hm⟩

end FT
