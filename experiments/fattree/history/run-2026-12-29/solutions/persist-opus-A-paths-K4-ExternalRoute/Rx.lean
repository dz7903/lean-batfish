import LeanBatfish

/-!
# Regular expressions: a relational semantics of `Regex.ends`, and an automaton

`Run s i σ`: from position `i` of `s`, the stack of regexes `σ` can be matched in sequence.
`ends_sound`: every end position `ends` computes is justified by a `Run`.
`ends_complete`: conversely, for the regexes built from characters, sequences, alternations,
anchors and repetitions of a character class.
-/

namespace FT

open LeanBatfish

deriving instance DecidableEq for Regex

/-! ## The private helpers of `Regex.ends`, through their defining equations -/

theorem priv_all : ∃ (un : List Nat → List Nat → List Nat) (ins : List Nat → Nat → List Nat)
    (it : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat → List Nat → List Nat),
    (∀ (s : Array Char) a b i, Regex.ends s (.alt a b) i = un (Regex.ends s a i) (Regex.ends s b i)) ∧
    (∀ (s : Array Char) a b i, Regex.ends s (.seq a b) i =
      (Regex.ends s a i).foldl (fun acc j => un acc (Regex.ends s b j)) []) ∧
    (∀ xs ys, un xs ys = ys.foldl ins xs) ∧
    (∀ x, ins [] x = [x]) ∧
    (∀ y ys x, ins (y :: ys) x = if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys x) ∧
    (∀ (s : Array Char) a mn mx i, Regex.ends s (.rep a mn mx) i =
      it (Regex.ends s a) [i] mn mx (s.size + mn + 1) (if mn == 0 then [i] else [])) ∧
    (∀ st fr mn mx acc, it st fr mn mx 0 acc = acc) ∧
    (∀ st fr mn mx fuel acc, it st fr mn mx (fuel+1) acc =
      if fr.isEmpty || mx == some 0 then acc else
      it st (if mn - 1 == 0 then (fr.foldl (fun s p => un s (st p)) []).filter (fun p => !acc.contains p)
              else fr.foldl (fun s p => un s (st p)) [])
        (mn - 1) (mx.map (· - 1)) fuel
        (if mn - 1 == 0 then un acc (fr.foldl (fun s p => un s (st p)) []) else acc)) :=
  ⟨_, _, _, fun s a b i => Regex.ends.eq_4 s i a b, fun s a b i => Regex.ends.eq_3 s i a b,
    fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun s a mn mx i => by simpa using Regex.ends.eq_5 s i a mn mx,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

section Mem
variable {un : List Nat → List Nat → List Nat} {ins : List Nat → Nat → List Nat}

theorem mem_ins (h0 : ∀ x, ins [] x = [x])
    (h1 : ∀ y ys x, ins (y :: ys) x = if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys x) :
    ∀ l y x, x ∈ ins l y ↔ x ∈ l ∨ x = y := by
  intro l
  induction l with
  | nil => intro y x; simp [h0]
  | cons a l ih =>
    intro y x
    rw [h1]
    split
    · simp; grind
    · split
      · rename_i h; have : y = a := by simpa using h
        subst this; simp; grind
      · simp [ih]; grind

theorem mem_un (hU : ∀ xs ys, un xs ys = ys.foldl ins xs) (h0 : ∀ x, ins [] x = [x])
    (h1 : ∀ y ys x, ins (y :: ys) x = if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys x) :
    ∀ xs ys x, x ∈ un xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  intro xs ys
  rw [hU]
  induction ys generalizing xs with
  | nil => simp
  | cons a l ih =>
    intro x
    simp only [List.foldl_cons]
    rw [ih, mem_ins h0 h1]
    simp; grind

theorem mem_foldl_un (hm : ∀ xs ys x, x ∈ un xs ys ↔ x ∈ xs ∨ x ∈ ys) (f : Nat → List Nat) :
    ∀ (l init : List Nat) x, x ∈ l.foldl (fun acc j => un acc (f j)) init ↔ x ∈ init ∨ ∃ j ∈ l, x ∈ f j := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro init x
    simp only [List.foldl_cons]
    rw [ih, hm]
    simp; grind

end Mem

theorem mem_seq {s : Array Char} {a b : Regex} {i j : Nat} :
    j ∈ Regex.ends s (.seq a b) i ↔ ∃ k ∈ Regex.ends s a i, j ∈ Regex.ends s b k := by
  obtain ⟨un, ins, _, _, hSeq, hU, h0, h1, _⟩ := priv_all
  rw [hSeq, mem_foldl_un (mem_un hU h0 h1)]
  simp

theorem mem_alt {s : Array Char} {a b : Regex} {i j : Nat} :
    j ∈ Regex.ends s (.alt a b) i ↔ j ∈ Regex.ends s a i ∨ j ∈ Regex.ends s b i := by
  obtain ⟨un, ins, _, hAlt, _, hU, h0, h1, _⟩ := priv_all
  rw [hAlt, mem_un hU h0 h1]

theorem finish_cases (s : Array Char) (i : Nat) :
    Regex.ends s .finish i = [] ∨ Regex.ends s .finish i = [i] := by
  rw [Regex.ends.eq_7]
  repeat' split
  all_goals simp

/-! ## The relational semantics -/

abbrev Stack := List Regex

inductive Run (s : Array Char) : Nat → Stack → Prop
  | nil (i : Nat) : Run s i []
  | empty {i ρ} : Run s i ρ → Run s i (.empty :: ρ)
  | chars {i ρ c} (h : i < s.size) (hc : c.contains s[i] = true) : Run s (i + 1) ρ →
      Run s i (.chars c :: ρ)
  | seq {i ρ a b} : Run s i (a :: b :: ρ) → Run s i (.seq a b :: ρ)
  | altL {i ρ a b} : Run s i (a :: ρ) → Run s i (.alt a b :: ρ)
  | altR {i ρ a b} : Run s i (b :: ρ) → Run s i (.alt a b :: ρ)
  | repStop {i ρ a mx} : Run s i ρ → Run s i (.rep a 0 mx :: ρ)
  | repMore {i ρ a mn mx} : mx ≠ some 0 → Run s i (a :: .rep a (mn - 1) (mx.map (· - 1)) :: ρ) →
      Run s i (.rep a mn mx :: ρ)
  | start {ρ} : Run s 0 ρ → Run s 0 (.start :: ρ)
  | finish {i ρ} : Regex.ends s .finish i ≠ [] → Run s i ρ → Run s i (.finish :: ρ)

theorem iter_sound {s : Array Char} {a : Regex} {i0 m0 : Nat} {M0 : Option Nat}
    {it : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat → List Nat → List Nat}
    {un : List Nat → List Nat → List Nat}
    (hit1 : ∀ st fr mn mx fuel acc, it st fr mn mx (fuel+1) acc =
      if fr.isEmpty || mx == some 0 then acc else
      it st (if mn - 1 == 0 then (fr.foldl (fun s p => un s (st p)) []).filter (fun p => !acc.contains p)
              else fr.foldl (fun s p => un s (st p)) [])
        (mn - 1) (mx.map (· - 1)) fuel
        (if mn - 1 == 0 then un acc (fr.foldl (fun s p => un s (st p)) []) else acc))
    (hit0 : ∀ st fr mn mx acc, it st fr mn mx 0 acc = acc)
    (hm : ∀ xs ys x, x ∈ un xs ys ↔ x ∈ xs ∨ x ∈ ys)
    (ih : ∀ i j, j ∈ Regex.ends s a i → ∀ ρ, Run s j ρ → Run s i (a :: ρ)) :
    ∀ fuel fr mn mx acc,
      (∀ x ∈ acc, ∀ ρ, Run s x ρ → Run s i0 (.rep a m0 M0 :: ρ)) →
      (∀ f ∈ fr, ∀ ρ, Run s f (.rep a mn mx :: ρ) → Run s i0 (.rep a m0 M0 :: ρ)) →
      ∀ x ∈ it (Regex.ends s a) fr mn mx fuel acc, ∀ ρ, Run s x ρ → Run s i0 (.rep a m0 M0 :: ρ) := by
  intro fuel
  induction fuel with
  | zero => intro fr mn mx acc hacc _ x hx; rw [hit0] at hx; exact hacc x hx
  | succ fuel ihf =>
    intro fr mn mx acc hacc hfr x hx
    rw [hit1] at hx
    split at hx
    · exact hacc x hx
    · rename_i hcond
      have hmx : mx ≠ some 0 := by
        intro h; simp [h] at hcond
      have hnext : ∀ y ∈ fr.foldl (fun t p => un t (Regex.ends s a p)) [], ∀ ρ,
          Run s y (.rep a (mn - 1) (mx.map (· - 1)) :: ρ) → Run s i0 (.rep a m0 M0 :: ρ) := by
        intro y hy ρ hρ
        rw [mem_foldl_un hm] at hy
        simp only [List.not_mem_nil, false_or] at hy
        obtain ⟨f, hf, hyf⟩ := hy
        exact hfr f hf ρ (Run.repMore hmx (ih f y hyf _ hρ))
      refine ihf _ _ _ _ ?_ ?_ x hx
      · intro y hy ρ hρ
        split at hy
        · rename_i h0
          rcases (hm _ _ _).mp hy with hy | hy
          · exact hacc y hy ρ hρ
          · have h0' : mn - 1 = 0 := by simpa using h0
            apply hnext y hy ρ
            rw [h0']
            exact Run.repStop hρ
        · exact hacc y hy ρ hρ
      · intro y hy ρ hρ
        split at hy
        · exact hnext y (List.mem_filter.mp hy).1 ρ hρ
        · exact hnext y hy ρ hρ

/-- **Soundness of `ends`.** -/
theorem ends_sound (s : Array Char) : ∀ (r : Regex) (i j : Nat), j ∈ Regex.ends s r i →
    ∀ ρ, Run s j ρ → Run s i (r :: ρ) := by
  intro r
  induction r with
  | empty => intro i j h ρ hρ; simp [Regex.ends] at h; subst h; exact Run.empty hρ
  | chars c =>
    intro i j h ρ hρ
    rw [Regex.ends.eq_2] at h
    split at h
    · rename_i hi
      split at h
      · rename_i hc; simp at h; subst h; exact Run.chars hi hc hρ
      · simp at h
    · simp at h
  | seq a b iha ihb =>
    intro i j h ρ hρ
    obtain ⟨k, hk, hj⟩ := mem_seq.mp h
    exact Run.seq (iha i k hk _ (ihb k j hj ρ hρ))
  | alt a b iha ihb =>
    intro i j h ρ hρ
    rcases mem_alt.mp h with h | h
    · exact Run.altL (iha i j h ρ hρ)
    · exact Run.altR (ihb i j h ρ hρ)
  | rep a mn mx iha =>
    intro i j h ρ hρ
    obtain ⟨un, ins, it, _, _, hU, h0, h1, hRep, hit0, hit1⟩ := priv_all
    rw [hRep] at h
    refine iter_sound hit1 hit0 (mem_un hU h0 h1) iha _ _ _ _ _ ?_ ?_ j h ρ hρ
    · intro x hx ρ' hρ'
      split at hx
      · rename_i hmn
        have : mn = 0 := by simpa using hmn
        subst this
        simp at hx; subst hx; exact Run.repStop hρ'
      · simp at hx
    · intro f hf ρ' hρ'
      simp at hf; subst hf; exact hρ'
  | start =>
    intro i j h ρ hρ
    rw [Regex.ends.eq_6] at h
    split at h
    · rename_i h0; simp at h h0; subst h; subst h0; exact Run.start hρ
    · simp at h
  | finish =>
    intro i j h ρ hρ
    rcases finish_cases s i with h' | h'
    · rw [h'] at h; simp at h
    · rw [h'] at h; simp at h; subst h; exact Run.finish (by rw [h']; simp) hρ


/-! ## Completeness for simple regexes -/

def CompOK : Regex → Bool
  | .empty | .chars _ | .start | .finish => true
  | .seq a b | .alt a b => CompOK a && CompOK b
  | .rep (.chars _) mn none => mn ≤ 1
  | _ => false

theorem it_mono {un : List Nat → List Nat → List Nat}
    {it : (Nat → List Nat) → List Nat → Nat → Option Nat → Nat → List Nat → List Nat}
    (hm : ∀ xs ys x, x ∈ un xs ys ↔ x ∈ xs ∨ x ∈ ys)
    (hit0 : ∀ st fr mn mx acc, it st fr mn mx 0 acc = acc)
    (hit1 : ∀ st fr mn mx fuel acc, it st fr mn mx (fuel+1) acc =
      if fr.isEmpty || mx == some 0 then acc else
      it st (if mn - 1 == 0 then (fr.foldl (fun s p => un s (st p)) []).filter (fun p => !acc.contains p)
              else fr.foldl (fun s p => un s (st p)) [])
        (mn - 1) (mx.map (· - 1)) fuel
        (if mn - 1 == 0 then un acc (fr.foldl (fun s p => un s (st p)) []) else acc)) (st) :
    ∀ fuel fr mn mx acc x, x ∈ acc → x ∈ it st fr mn mx fuel acc := by
  intro fuel
  induction fuel with
  | zero => intro fr mn mx acc x hx; rw [hit0]; exact hx
  | succ f ih =>
    intro fr mn mx acc x hx
    rw [hit1]
    split
    · exact hx
    · apply ih
      split
      · exact (hm _ _ _).mpr (Or.inl hx)
      · exact hx

theorem rep_chars_run {s : Array Char} {c : CharClass} :
    ∀ d i m ρ, s.size - i ≤ d → Run s i (.rep (.chars c) m none :: ρ) →
      ∃ k, m ≤ k ∧ (∀ q < k, ∃ h : i + q < s.size, c.contains s[i + q] = true) ∧ Run s (i + k) ρ := by
  intro d
  induction d with
  | zero =>
    intro i m ρ hd h
    cases h with
    | repStop h => exact ⟨0, Nat.le_refl _, fun q hq => absurd hq (Nat.not_lt_zero _), h⟩
    | repMore _ h =>
      cases h with
      | chars hi _ _ => omega
  | succ d ih =>
    intro i m ρ hd h
    cases h with
    | repStop h => exact ⟨0, Nat.le_refl _, fun q hq => absurd hq (Nat.not_lt_zero _), h⟩
    | repMore _ h =>
      cases h with
      | chars hi hc h =>
        obtain ⟨k, hk, hv, hr⟩ := ih (i + 1) (m - 1) ρ (by omega) (by simpa using h)
        refine ⟨k + 1, by omega, ?_, by rw [show i + (k + 1) = i + 1 + k by omega]; exact hr⟩
        intro q hq
        cases q with
        | zero => exact ⟨hi, hc⟩
        | succ q =>
          obtain ⟨h1, h2⟩ := hv q (by omega)
          exact ⟨by omega, by simpa [show i + (q + 1) = i + 1 + q by omega] using h2⟩

theorem rep_chars_ends {s : Array Char} {c : CharClass} {i m k : Nat} (hm1 : m ≤ 1) (hmk : m ≤ k)
    (hv : ∀ q < k, ∃ h : i + q < s.size, c.contains s[i + q] = true) :
    i + k ∈ Regex.ends s (.rep (.chars c) m none) i := by
  obtain ⟨un, ins, it, _, _, hU, h0, h1, hRep, hit0, hit1⟩ := priv_all
  have hm := mem_un hU h0 h1
  have hstep : ∀ p, ∀ h : p < s.size, c.contains s[p] = true → Regex.ends s (.chars c) p = [p + 1] := by
    intro p h hc; rw [Regex.ends.eq_2]; simp [h, hc]
  have hun1 : ∀ x, un [] [x] = [x] := by intro x; rw [hU]; simp [h0]
  have C : ∀ fuel q p acc, (∀ x ∈ acc, x ≤ p) → p ∈ acc →
      (∀ t < q, ∃ h : p + t < s.size, c.contains s[p + t] = true) → q ≤ fuel →
      p + q ∈ it (Regex.ends s (.chars c)) [p] 0 none fuel acc := by
    intro fuel
    induction fuel with
    | zero => intro q p acc _ hp _ hq; have : q = 0 := by omega
              subst this; rw [hit0]; simpa using hp
    | succ f ih =>
      intro q p acc hle hp hv hq
      cases q with
      | zero => exact it_mono hm hit0 hit1 _ _ _ _ _ _ _ (by simpa using hp)
      | succ q =>
        obtain ⟨h0', hc0⟩ := hv 0 (by omega)
        rw [hit1]
        simp only [List.isEmpty_cons, Bool.false_or, Option.map_none]
        have hnext : [p].foldl (fun t p' => un t (Regex.ends s (.chars c) p')) [] = [p + 1] := by
          simp only [List.foldl_cons, List.foldl_nil]
          rw [hstep p (by simpa using h0') (by simpa using hc0), hun1]
        simp only [hnext, Nat.zero_sub]
        have hnot : acc.contains (p + 1) = false := by
          cases hh : acc.contains (p + 1)
          · rfl
          · have := hle _ (List.contains_iff_mem.mp hh); omega
        simp only [beq_self_eq_true, ↓reduceIte, reduceCtorEq, List.filter_cons, hnot,
          Bool.not_false, List.filter_nil]
        have := ih q (p + 1) (un acc [p + 1]) ?_ ?_ ?_ (by omega)
        · simpa [show p + 1 + q = p + (q + 1) by omega] using this
        · intro x hx
          rcases (hm _ _ _).mp hx with hx | hx
          · have := hle x hx; omega
          · simp at hx; omega
        · exact (hm _ _ _).mpr (Or.inr (by simp))
        · intro t ht
          obtain ⟨a1, a2⟩ := hv (t + 1) (by omega)
          exact ⟨by omega, by simpa [show p + (t + 1) = p + 1 + t by omega] using a2⟩
  have hkn : k ≤ s.size := by
    cases k with
    | zero => omega
    | succ k => obtain ⟨h, _⟩ := hv k (by omega); omega
  rw [hRep]
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte]
    exact C _ k i [i] (by simp) (by simp) hv (by omega)
  · obtain ⟨hi0, hc0⟩ := hv 0 hmk
    rw [hit1]
    simp only [List.isEmpty_cons, Bool.false_or, Option.map_none, Nat.sub_self, beq_self_eq_true,
      ↓reduceIte, reduceCtorEq]
    have hnext : [i].foldl (fun t p' => un t (Regex.ends s (.chars c) p')) [] = [i + 1] := by
      simp only [List.foldl_cons, List.foldl_nil]
      rw [hstep i (by simpa using hi0) (by simpa using hc0), hun1]
    simp only [hnext, List.filter_cons, List.contains_nil, Bool.not_false, ↓reduceIte, List.filter_nil,
      hun1]
    have := C (s.size + 1) (k - 1) (i + 1) [i + 1] (by simp) (by simp) ?_ (by omega)
    · simpa [show i + 1 + (k - 1) = i + k by omega] using this
    · intro t ht
      obtain ⟨a1, a2⟩ := hv (t + 1) (by omega)
      exact ⟨by omega, by simpa [show i + (t + 1) = i + 1 + t by omega] using a2⟩

/-- **Completeness of `ends`** for simple regexes. -/
theorem ends_complete (s : Array Char) : ∀ (r : Regex), CompOK r = true → ∀ i ρ, Run s i (r :: ρ) →
    ∃ j ∈ Regex.ends s r i, Run s j ρ := by
  intro r
  induction r with
  | empty => intro _ i ρ h; cases h with | empty h => exact ⟨i, by simp [Regex.ends], h⟩
  | chars c =>
    intro _ i ρ h
    cases h with
    | chars hi hc h => exact ⟨i + 1, by rw [Regex.ends.eq_2]; simp [hi, hc], h⟩
  | seq a b iha ihb =>
    intro hc i ρ h
    simp [CompOK] at hc
    cases h with
    | seq h =>
      obtain ⟨k, hk, h⟩ := iha hc.1 i _ h
      obtain ⟨j, hj, h⟩ := ihb hc.2 k _ h
      exact ⟨j, mem_seq.mpr ⟨k, hk, hj⟩, h⟩
  | alt a b iha ihb =>
    intro hc i ρ h
    simp [CompOK] at hc
    cases h with
    | altL h => obtain ⟨j, hj, h⟩ := iha hc.1 i _ h; exact ⟨j, mem_alt.mpr (Or.inl hj), h⟩
    | altR h => obtain ⟨j, hj, h⟩ := ihb hc.2 i _ h; exact ⟨j, mem_alt.mpr (Or.inr hj), h⟩
  | rep a mn mx _ =>
    intro hc i ρ h
    cases a with
    | chars c =>
      cases mx with
      | none =>
        simp [CompOK] at hc
        obtain ⟨k, hk, hv, hr⟩ := rep_chars_run _ i mn ρ (Nat.le_refl _) h
        exact ⟨i + k, rep_chars_ends hc hk hv, hr⟩
      | some _ => simp [CompOK] at hc
    | _ => simp [CompOK] at hc
  | start =>
    intro _ i ρ h
    cases h with
    | start h => exact ⟨0, by rw [Regex.ends.eq_6]; simp, h⟩
  | finish =>
    intro _ i ρ h
    cases h with
    | finish hf h =>
      refine ⟨i, ?_, h⟩
      rcases finish_cases s i with h' | h'
      · exact absurd h' hf
      · rw [h']; simp

/-! ## `find` -/

def Matches (r : Regex) (s : Array Char) : Prop := ∃ p ≤ s.size, Run s p [r]

theorem find_sound {r : Regex} {str : String} (h : r.find str = true) :
    Matches r str.toList.toArray := by
  unfold Regex.find at h
  simp only [List.any_eq_true, List.mem_range] at h
  obtain ⟨i, hi, hne⟩ := h
  cases hj : Regex.ends str.toList.toArray r i with
  | nil => rw [hj] at hne; simp at hne
  | cons j _ =>
    exact ⟨i, by omega, ends_sound _ r i j (by rw [hj]; simp) [] (Run.nil j)⟩

theorem find_complete {r : Regex} {str : String} (hc : CompOK r = true)
    (h : Matches r str.toList.toArray) : r.find str = true := by
  obtain ⟨p, hp, hr⟩ := h
  obtain ⟨j, hj, _⟩ := ends_complete _ r hc p [] hr
  unfold Regex.find
  simp only [List.any_eq_true, List.mem_range]
  refine ⟨p, by omega, ?_⟩
  cases hh : Regex.ends str.toList.toArray r p with
  | nil => rw [hh] at hj; simp at hj
  | cons _ _ => simp


/-! ## The automaton -/

/-- One ε-step of a stack, given whether the position is the start and the end. `none`: the
stack is terminal (empty, or a character class first). -/
def epsSucc (aS aE : Bool) : Stack → Option (List Stack)
  | [] => none
  | .chars _ :: _ => none
  | .empty :: ρ => some [ρ]
  | .seq a b :: ρ => some [a :: b :: ρ]
  | .alt a b :: ρ => some [a :: ρ, b :: ρ]
  | .rep a mn mx :: ρ => some ((if mn = 0 then [ρ] else []) ++
      (if mx = some 0 then [] else [a :: .rep a (mn - 1) (mx.map (· - 1)) :: ρ]))
  | .start :: ρ => some (if aS then [ρ] else [])
  | .finish :: ρ => some (if aE then [ρ] else [])

def close (aS aE : Bool) : Nat → List Stack → List Stack → Option (List Stack)
  | 0, [], acc => some acc
  | 0, _ :: _, _ => none
  | _ + 1, [], acc => some acc
  | f + 1, σ :: todo, acc =>
    match epsSucc aS aE σ with
    | none => close aS aE f todo (σ :: acc)
    | some succ => close aS aE f (succ ++ todo) acc

/-- The flags are right for position `i` of `s`. -/
structure Flags (s : Array Char) (i : Nat) (aS aE : Bool) : Prop where
  start : aS = true ↔ i = 0
  fin : aE = true ↔ Regex.ends s .finish i ≠ []

theorem eps_sound {s : Array Char} {i : Nat} {aS aE : Bool} (hf : Flags s i aS aE) {σ : Stack}
    {L : List Stack} (h : epsSucc aS aE σ = some L) {τ : Stack} (hτ : τ ∈ L) (hr : Run s i τ) :
    Run s i σ := by
  match σ, h with
  | .empty :: ρ, h => simp [epsSucc] at h; subst h; simp at hτ; subst hτ; exact Run.empty hr
  | .seq a b :: ρ, h => simp [epsSucc] at h; subst h; simp at hτ; subst hτ; exact Run.seq hr
  | .alt a b :: ρ, h =>
    simp [epsSucc] at h; subst h; simp at hτ
    rcases hτ with rfl | rfl
    · exact Run.altL hr
    · exact Run.altR hr
  | .rep a mn mx :: ρ, h =>
    simp only [epsSucc, Option.some.injEq] at h; subst h
    simp only [List.mem_append] at hτ
    rcases hτ with hτ | hτ
    · split at hτ
      · rename_i h0; subst h0; simp at hτ; subst hτ; exact Run.repStop hr
      · simp at hτ
    · split at hτ
      · simp at hτ
      · rename_i h0; simp at hτ; subst hτ; exact Run.repMore h0 hr
  | .start :: ρ, h =>
    simp only [epsSucc, Option.some.injEq] at h; subst h
    split at hτ
    · rename_i h0; simp at hτ; subst hτ
      have := hf.start.mp h0; subst this; exact Run.start hr
    · simp at hτ
  | .finish :: ρ, h =>
    simp only [epsSucc, Option.some.injEq] at h; subst h
    split at hτ
    · rename_i h0; simp at hτ; subst hτ; exact Run.finish (hf.fin.mp h0) hr
    · simp at hτ

theorem eps_complete {s : Array Char} {i : Nat} {aS aE : Bool} (hf : Flags s i aS aE) {σ : Stack}
    {L : List Stack} (h : epsSucc aS aE σ = some L) (hr : Run s i σ) : ∃ τ ∈ L, Run s i τ := by
  cases hr with
  | nil => simp [epsSucc] at h
  | chars => simp [epsSucc] at h
  | empty hr => simp [epsSucc] at h; subst h; exact ⟨_, by simp, hr⟩
  | seq hr => simp [epsSucc] at h; subst h; exact ⟨_, by simp, hr⟩
  | altL hr => simp [epsSucc] at h; subst h; exact ⟨_, by simp, hr⟩
  | altR hr => simp [epsSucc] at h; subst h; exact ⟨_, by simp, hr⟩
  | repStop hr => simp [epsSucc] at h; subst h; exact ⟨_, by simp, hr⟩
  | repMore h0 hr => simp [epsSucc] at h; subst h; exact ⟨_, by simp [h0], hr⟩
  | start hr =>
    simp only [epsSucc, Option.some.injEq] at h; subst h
    exact ⟨_, by simp [hf.start.mpr rfl], hr⟩
  | finish h0 hr =>
    simp only [epsSucc, Option.some.injEq] at h; subst h
    exact ⟨_, by simp [hf.fin.mpr h0], hr⟩

theorem close_acc {aS aE : Bool} : ∀ f todo acc T, close aS aE f todo acc = some T → ∀ τ ∈ acc, τ ∈ T := by
  intro f
  induction f with
  | zero => intro todo acc T h τ hτ; cases todo <;> simp [close] at h; subst h; exact hτ
  | succ f ih =>
    intro todo acc T h τ hτ
    cases todo with
    | nil => simp [close] at h; subst h; exact hτ
    | cons σ todo =>
      simp only [close] at h
      split at h
      · exact ih _ _ _ h τ (by simp [hτ])
      · exact ih _ _ _ h τ hτ

theorem close_sound {s : Array Char} {i : Nat} {aS aE : Bool} (hf : Flags s i aS aE) :
    ∀ f todo acc T, close aS aE f todo acc = some T → ∀ τ ∈ T, τ ∈ acc ∨
      (epsSucc aS aE τ = none ∧ ∃ σ ∈ todo, Run s i τ → Run s i σ) := by
  intro f
  induction f with
  | zero => intro todo acc T h τ hτ; cases todo <;> simp [close] at h; subst h; exact Or.inl hτ
  | succ f ih =>
    intro todo acc T h τ hτ
    cases todo with
    | nil => simp [close] at h; subst h; exact Or.inl hτ
    | cons σ todo =>
      simp only [close] at h
      split at h
      · rename_i hn
        rcases ih _ _ _ h τ hτ with h1 | ⟨h2, σ', hσ', h3⟩
        · simp at h1
          rcases h1 with rfl | h1
          · exact Or.inr ⟨hn, τ, by simp, id⟩
          · exact Or.inl h1
        · exact Or.inr ⟨h2, σ', by simp [hσ'], h3⟩
      · rename_i L hL
        rcases ih _ _ _ h τ hτ with h1 | ⟨h2, σ', hσ', h3⟩
        · exact Or.inl h1
        · simp only [List.mem_append] at hσ'
          rcases hσ' with hσ' | hσ'
          · exact Or.inr ⟨h2, σ, by simp, fun hr => eps_sound hf hL hσ' (h3 hr)⟩
          · exact Or.inr ⟨h2, σ', by simp [hσ'], h3⟩

theorem close_complete {s : Array Char} {i : Nat} {aS aE : Bool} (hf : Flags s i aS aE) :
    ∀ f todo acc T, close aS aE f todo acc = some T → ∀ σ ∈ todo, Run s i σ →
      ∃ τ ∈ T, epsSucc aS aE τ = none ∧ Run s i τ := by
  intro f
  induction f with
  | zero => intro todo acc T h σ hσ; cases todo <;> simp [close] at h; simp at hσ
  | succ f ih =>
    intro todo acc T h σ hσ hr
    cases todo with
    | nil => simp at hσ
    | cons σ0 todo =>
      simp only [close] at h
      simp only [List.mem_cons] at hσ
      split at h
      · rename_i hn
        rcases hσ with rfl | hσ
        · exact ⟨σ, close_acc _ _ _ _ h σ (by simp), hn, hr⟩
        · exact ih _ _ _ h σ hσ hr
      · rename_i L hL
        rcases hσ with rfl | hσ
        · obtain ⟨τ, hτ, hr'⟩ := eps_complete hf hL hr
          exact ih _ _ _ h τ (by simp [hτ]) hr'
        · exact ih _ _ _ h σ (by simp [hσ]) hr


/-! ## Tracks: one regex in `find` mode -/

def key (σ : Stack) : String := reprStr σ

def insK (σ : Stack) : List Stack → List Stack
  | [] => [σ]
  | τ :: l => if σ = τ then τ :: l else if key σ < key τ then σ :: τ :: l else τ :: insK σ l

theorem mem_insK (σ : Stack) : ∀ l x, x ∈ insK σ l ↔ x ∈ l ∨ x = σ := by
  intro l
  induction l with
  | nil => simp [insK]
  | cons τ l ih =>
    intro x
    simp only [insK]
    split
    · rename_i h; subst h; simp; grind
    · split
      · simp; grind
      · simp [ih]; grind

def canon (l : List Stack) : List Stack := l.foldl (fun acc σ => insK σ acc) []

theorem mem_canon_aux : ∀ (l acc : List Stack) x, x ∈ l.foldl (fun acc σ => insK σ acc) acc ↔ x ∈ acc ∨ x ∈ l := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih => intro acc x; simp only [List.foldl_cons]; rw [ih, mem_insK]; simp; grind

theorem mem_canon {l : List Stack} {x : Stack} : x ∈ canon l ↔ x ∈ l := by
  simp [canon, mem_canon_aux]

structure TS where
  stacks : List Stack
  matched : Bool
  deriving DecidableEq

def advance (ch : Char) (T : List Stack) : List Stack :=
  T.filterMap fun τ => match τ with
    | .chars c :: ρ => if c.contains ch then some ρ else none
    | _ => none

def FUEL : Nat := 4000

def trackStep (r : Regex) (aS : Bool) (ch : Char) (st : TS) : Option TS :=
  (close aS false FUEL ([r] :: st.stacks) []).map fun T =>
    ⟨canon (advance ch T), st.matched || T.contains []⟩

def trackFinal (r : Regex) (aS : Bool) (st : TS) : Option Bool :=
  (close aS true FUEL ([r] :: st.stacks) []).map fun T => st.matched || T.contains []

def TInv (s : Array Char) (r : Regex) (i : Nat) (st : TS) : Prop :=
  (∀ σ ∈ st.stacks, Run s i σ → Matches r s) ∧ (st.matched = true → Matches r s) ∧
  (∀ p < i, Run s p [r] → st.matched = true ∨ ∃ σ ∈ st.stacks, Run s i σ)

theorem tinv_init (s : Array Char) (r : Regex) : TInv s r 0 ⟨[], false⟩ := by
  refine ⟨by simp, by simp, fun p hp => absurd hp (Nat.not_lt_zero _)⟩

theorem trackStep_inv {s : Array Char} {r : Regex} {i : Nat} {st st' : TS} (hi : i < s.size)
    (hfin : Regex.ends s .finish i = []) (hinv : TInv s r i st)
    (h : trackStep r (i == 0) s[i] st = some st') : TInv s r (i + 1) st' := by
  have hf : Flags s i (i == 0) false := ⟨by simp, by simp [hfin]⟩
  unfold trackStep at h
  cases hc : close (i == 0) false FUEL ([r] :: st.stacks) [] with
  | none => rw [hc] at h; simp at h
  | some T =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hs, hm, hcpl⟩ := hinv
    have hsnd := close_sound hf _ _ _ _ hc
    have hcmp := close_complete hf _ _ _ _ hc
    -- every stack of T leads back to a match
    have hT : ∀ τ ∈ T, Run s i τ → Matches r s := by
      intro τ hτ hr
      rcases hsnd τ hτ with h1 | ⟨_, σ, hσ, h3⟩
      · simp at h1
      · simp only [List.mem_cons] at hσ
        rcases hσ with rfl | hσ
        · exact ⟨i, by omega, h3 hr⟩
        · exact hs σ hσ (h3 hr)
    refine ⟨?_, ?_, ?_⟩
    · intro σ hσ hr
      rw [mem_canon] at hσ
      simp only [advance, List.mem_filterMap] at hσ
      obtain ⟨τ, hτ, hτσ⟩ := hσ
      match τ, hτσ with
      | .chars c :: ρ, hτσ =>
        simp only at hτσ
        split at hτσ
        · rename_i hcc; simp at hτσ; subst hτσ
          exact hT _ hτ (Run.chars hi hcc hr)
        · simp at hτσ
    · intro hmt
      simp only [Bool.or_eq_true] at hmt
      rcases hmt with hmt | hmt
      · exact hm hmt
      · exact hT [] (List.contains_iff_mem.mp hmt) (Run.nil i)
    · intro p hp hr
      have key : ∃ σ ∈ [r] :: st.stacks, Run s i σ ∨ st.matched = true := by
        rcases Nat.lt_or_ge p i with hp' | hp'
        · rcases hcpl p hp' hr with h1 | ⟨σ, hσ, h2⟩
          · exact ⟨[r], by simp, Or.inr h1⟩
          · exact ⟨σ, by simp [hσ], Or.inl h2⟩
        · have : p = i := by omega
          subst this; exact ⟨[r], by simp, Or.inl hr⟩
      obtain ⟨σ, hσ, h1 | h1⟩ := key
      · obtain ⟨τ, hτ, hn, hrτ⟩ := hcmp σ hσ h1
        cases hrτ with
        | nil => left; simp; exact Or.inr hτ
        | chars hi' hcc hr' =>
          right
          refine ⟨_, ?_, hr'⟩
          rw [mem_canon]
          simp only [advance, List.mem_filterMap]
          exact ⟨_, hτ, by simp [hcc]⟩
        | _ => simp [epsSucc] at hn
      · left; simp [h1]

theorem trackFinal_inv {s : Array Char} {r : Regex} {st : TS} {b : Bool}
    (hinv : TInv s r s.size st) (h : trackFinal r (s.size == 0) st = some b) :
    (b = true ↔ Matches r s) := by
  have hfin : Regex.ends s .finish s.size ≠ [] := by rw [Regex.ends.eq_7]; simp
  have hf : Flags s s.size (s.size == 0) true := ⟨by simp, by simp [hfin]⟩
  unfold trackFinal at h
  cases hc : close (s.size == 0) true FUEL ([r] :: st.stacks) [] with
  | none => rw [hc] at h; simp at h
  | some T =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨hs, hm, hcpl⟩ := hinv
    constructor
    · intro hmt
      simp only [Bool.or_eq_true] at hmt
      rcases hmt with hmt | hmt
      · exact hm hmt
      · rcases close_sound hf _ _ _ _ hc [] (List.contains_iff_mem.mp hmt) with h1 | ⟨_, σ, hσ, h3⟩
        · simp at h1
        · simp only [List.mem_cons] at hσ
          rcases hσ with rfl | hσ
          · exact ⟨s.size, by omega, h3 (Run.nil _)⟩
          · exact hs σ hσ (h3 (Run.nil _))
    · intro ⟨p, hp, hr⟩
      have key : ∃ σ ∈ [r] :: st.stacks, Run s s.size σ ∨ st.matched = true := by
        rcases Nat.lt_or_ge p s.size with hp' | hp'
        · rcases hcpl p hp' hr with h1 | ⟨σ, hσ, h2⟩
          · exact ⟨[r], by simp, Or.inr h1⟩
          · exact ⟨σ, by simp [hσ], Or.inl h2⟩
        · have : p = s.size := by omega
          subst this; exact ⟨[r], by simp, Or.inl hr⟩
      obtain ⟨σ, hσ, h1 | h1⟩ := key
      · obtain ⟨τ, hτ, hn, hrτ⟩ := close_complete hf _ _ _ _ hc σ hσ h1
        generalize hsz : s.size = n at hrτ
        cases hrτ with
        | nil => simp; exact Or.inr hτ
        | chars hi' _ _ => omega
        | _ => simp [epsSucc] at hn
      · simp [h1]


/-! ## The product with a language of strings -/

def alpha : List Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', ' ']

theorem priv_fin : ∃ lt : Char → Bool,
    (∀ (s : Array Char) (x : Nat), Regex.ends s Regex.finish x =
      if (x == s.size) = true then [x]
      else
        if h : x + 1 = s.size then
          if (lt s[x] && !(s[x] == '\n' && decide (x > 0) && s[x - 1]! == '\x0d')) = true then [x]
          else []
        else if h : x + 2 = s.size then if (s[x] == '\x0d' && s[x + 1] == '\n') = true then [x] else [] else []) ∧
    (∀ c ∈ alpha, lt c = false) :=
  ⟨_, fun s x => Regex.ends.eq_7 s x, by decide⟩

theorem fin_lt {s : Array Char} {i : Nat} (hi : i < s.size) (hs : ∀ (k : Nat) (h : k < s.size), s[k] ∈ alpha) :
    Regex.ends s .finish i = [] := by
  obtain ⟨lt, hf, hlt⟩ := priv_fin
  rw [hf]
  have h1 : (i == s.size) = false := by simp; omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h
    have := hlt _ (hs i hi)
    simp [this]
  · split
    · rename_i h
      have hc := hs i hi
      have : (s[i] == '\x0d') = false := by
        simp [alpha] at hc
        rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      simp [this]
    · rfl

structure DFA where
  start : Nat
  next : Nat → Char → Option Nat
  acc : Nat → Bool

def DFA.run (A : DFA) : Nat → List Char → Option Nat
  | q, [] => some q
  | q, c :: cs => (A.next q c).bind fun q' => A.run q' cs

def DFA.Accepts (A : DFA) (w : List Char) : Prop := ∃ q, A.run A.start w = some q ∧ A.acc q = true

theorem DFA.run_append (A : DFA) : ∀ (x : List Char) q y, A.run q (x ++ y) = (A.run q x).bind (A.run · y) := by
  intro x
  induction x with
  | nil => intro q y; simp [DFA.run]
  | cons c x ih =>
    intro q y
    simp only [List.cons_append, DFA.run]
    cases A.next q c <;> simp [ih]

def omap {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: l => (f a).bind fun b => (omap f l).map (b :: ·)

inductive AllRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : AllRel R [] []
  | cons {a b l l'} : R a b → AllRel R l l' → AllRel R (a :: l) (b :: l')

theorem omap_rel {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, omap f l = some l' →
    AllRel (fun a b => f a = some b) l l' := by
  intro l
  induction l with
  | nil => intro l' h; simp [omap] at h; subst h; exact AllRel.nil
  | cons a l ih =>
    intro l' h
    simp only [omap] at h
    cases hf : f a with
    | none => rw [hf] at h; simp at h
    | some b =>
      rw [hf] at h
      cases ho : omap f l with
      | none => rw [ho] at h; simp at h
      | some l'' => rw [ho] at h; simp at h; subst h; exact AllRel.cons hf (ih ho)

def stepTracks (aS : Bool) (ch : Char) (l : List (Regex × TS)) : Option (List (Regex × TS)) :=
  omap (fun x => (trackStep x.1 aS ch x.2).map (x.1, ·)) l

def finalTracks (aS : Bool) (l : List (Regex × TS)) : Option (List Bool) :=
  omap (fun x => trackFinal x.1 aS x.2) l

def AllT (s : Array Char) (i : Nat) (l : List (Regex × TS)) : Prop := ∀ x ∈ l, TInv s x.1 i x.2

theorem stepTracks_inv {s : Array Char} {i : Nat} (hi : i < s.size) (hfin : Regex.ends s .finish i = []) :
    ∀ {l l' : List (Regex × TS)}, stepTracks (i == 0) s[i] l = some l' → AllT s i l →
      AllT s (i + 1) l' ∧ l'.map Prod.fst = l.map Prod.fst := by
  intro l l' h hl
  have hr := omap_rel h
  clear h
  induction hr with
  | nil => exact ⟨by simp [AllT], rfl⟩
  | @cons a b l1 l2 hab _ ih =>
    cases ht : trackStep a.1 (i == 0) s[i] a.2 with
    | none => rw [ht] at hab; simp at hab
    | some st' =>
      rw [ht] at hab; simp at hab; subst hab
      obtain ⟨h1, h2⟩ := ih (fun x hx => hl x (by simp [hx]))
      refine ⟨?_, by simp [h2]⟩
      intro x hx
      simp at hx
      rcases hx with rfl | hx
      · exact trackStep_inv hi hfin (hl a (by simp)) ht
      · exact h1 x hx

theorem finalTracks_inv {s : Array Char} :
    ∀ {l : List (Regex × TS)} {bs : List Bool}, finalTracks (s.size == 0) l = some bs → AllT s s.size l →
      AllRel (fun r b => (b = true ↔ Matches r s)) (l.map Prod.fst) bs := by
  intro l bs h hl
  have hr := omap_rel h
  clear h
  induction hr with
  | nil => exact AllRel.nil
  | @cons a b l1 l2 hab _ ih =>
    exact AllRel.cons (trackFinal_inv (hl a (by simp)) hab) (ih (fun x hx => hl x (by simp [hx])))

structure PS where
  stage : Bool
  q : Nat
  atS : Bool
  atW : Bool
  full : List (Regex × TS)
  wt : List (Regex × TS)
  deriving DecidableEq

def PS.succ (A1 A2 : DFA) (ps : PS) (ch : Char) : Option (Option PS) :=
  if ps.stage then
    match A2.next ps.q ch with
    | none => some none
    | some q' =>
      match stepTracks ps.atS ch ps.full, stepTracks ps.atW ch ps.wt with
      | some f, some w => some (some ⟨true, q', false, false, f, w⟩)
      | _, _ => none
  else
    match A1.next ps.q ch with
    | none => some none
    | some q' =>
      match stepTracks ps.atS ch ps.full with
      | some f => some (some ⟨false, q', false, true, f, ps.wt⟩)
      | none => none

def PS.switch (A1 A2 : DFA) (ps : PS) : Option PS :=
  if !ps.stage && A1.acc ps.q then some { ps with stage := true, q := A2.start } else none

def PS.final (A2 : DFA) (φ : List Bool → List Bool → Bool) (ps : PS) : Bool :=
  if ps.stage && A2.acc ps.q then
    match finalTracks ps.atS ps.full, finalTracks ps.atW ps.wt with
    | some f, some w => φ f w
    | _, _ => false
  else true

def PS.ok (A1 A2 : DFA) (φ : List Bool → List Bool → Bool) (V : List PS) (ps : PS) : Bool :=
  ps.final A2 φ &&
  (match ps.switch A1 A2 with | none => true | some ps' => V.contains ps') &&
  alpha.all (fun ch => match ps.succ A1 A2 ch with
    | none => false | some none => true | some (some ps') => V.contains ps')

def addNew (seen : List PS) (new : List PS) : List PS :=
  new.foldl (fun acc p => if acc.contains p then acc else acc ++ [p]) seen

def explore (A1 A2 : DFA) : Nat → List PS → List PS → List PS
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | f + 1, ps :: todo, seen =>
    let nexts := (match ps.switch A1 A2 with | some p => [p] | none => []) ++
      alpha.filterMap (fun ch => match ps.succ A1 A2 ch with | some (some p) => some p | _ => none)
    let fresh := (addNew [] nexts).filter (fun p => !seen.contains p)
    explore A1 A2 f (todo ++ fresh) (seen ++ fresh)

def initPS (A1 : DFA) (RF RW : List Regex) : PS :=
  ⟨false, A1.start, true, true, RF.map (·, ⟨[], false⟩), RW.map (·, ⟨[], false⟩)⟩

def checkV (A1 A2 : DFA) (RF RW : List Regex) (φ : List Bool → List Bool → Bool) (V : List PS) : Bool :=
  V.contains (initPS A1 RF RW) && V.all (PS.ok A1 A2 φ V)

def check (A1 A2 : DFA) (RF RW : List Regex) (φ : List Bool → List Bool → Bool) (fuel : Nat := 100000) : Bool :=
  checkV A1 A2 RF RW φ (explore A1 A2 fuel [initPS A1 RF RW] [initPS A1 RF RW])


theorem run_prefix {A : DFA} {u : List Char} {q : Nat} (h : A.run A.start u = some q) (k : Nat) :
    ∃ q', A.run A.start (u.take k) = some q' := by
  have := A.run_append (u.take k) A.start (u.drop k)
  rw [List.take_append_drop, h] at this
  cases hh : A.run A.start (u.take k) with
  | none => rw [hh] at this; simp at this
  | some q' => exact ⟨q', rfl⟩

theorem run_take_succ {A : DFA} {u : List Char} {k : Nat} (hk : k < u.length) :
    A.run A.start (u.take (k + 1)) = (A.run A.start (u.take k)).bind (A.next · u[k]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, DFA.run_append]
  cases A.run A.start (u.take k) <;> simp [DFA.run]


theorem ok_succ {A1 A2 : DFA} {φ : List Bool → List Bool → Bool} {V : List PS} {ps : PS}
    (hok : ps.ok A1 A2 φ V = true) {c : Char} (hc : c ∈ alpha) :
    ps.succ A1 A2 c = some none ∨ ∃ ps', ps.succ A1 A2 c = some (some ps') ∧ ps' ∈ V := by
  simp only [PS.ok, Bool.and_eq_true, List.all_eq_true] at hok
  have := hok.2 c hc
  split at this
  · simp at this
  · left; assumption
  · right; exact ⟨_, ‹_›, List.contains_iff_mem.mp this⟩

theorem checkV_sound {A1 A2 : DFA} {RF RW : List Regex} {φ : List Bool → List Bool → Bool} {V : List PS}
    (h : checkV A1 A2 RF RW φ V = true) (u w : List Char) (hu : A1.Accepts u) (hw : A2.Accepts w)
    (halpha : ∀ c ∈ u ++ w, c ∈ alpha) :
    ∃ fs ws, AllRel (fun r b => (b = true ↔ Matches r (u ++ w).toArray)) RF fs ∧
      AllRel (fun r b => (b = true ↔ Matches r w.toArray)) RW ws ∧ φ fs ws = true := by
  simp only [checkV, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hinit, hall⟩ := h
  have hinit := List.contains_iff_mem.mp hinit
  let S := (u ++ w).toArray
  have hS : ∀ (k : Nat) (hk : k < S.size), S[k] ∈ alpha := by
    intro k hk; exact halpha _ (by simp [S])
  have hW : ∀ (k : Nat) (hk : k < w.toArray.size), w.toArray[k] ∈ alpha := by
    intro k hk; exact halpha _ (by simp)
  obtain ⟨qu, hqu, haccu⟩ := hu
  obtain ⟨qw, hqw, haccw⟩ := hw
  -- phase 1
  have P1 : ∀ k ≤ u.length, ∃ ps ∈ V, ps.stage = false ∧ A1.run A1.start (u.take k) = some ps.q ∧
      ps.atS = (k == 0) ∧ ps.atW = true ∧ AllT S k ps.full ∧ ps.full.map Prod.fst = RF ∧
      ps.wt = RW.map (·, ⟨[], false⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨_, hinit, rfl, by simp [DFA.run, initPS], rfl, rfl, ?_, by simp [initPS, Function.comp_def], rfl⟩
      intro x hx; simp [initPS] at hx; obtain ⟨r, _, rfl⟩ := hx; exact tinv_init _ _
    | succ k ih =>
      intro hk
      obtain ⟨ps, hps, hst, hq, hatS, hatW, hfull, hfst, hwt⟩ := ih (by omega)
      have hkS : k < S.size := by simp [S]; omega
      have hc : S[k] = u[k] := by simp [S, List.getElem_append_left (show k < u.length by omega)]
      obtain ⟨q', hq'⟩ := run_prefix hqu (k + 1)
      rw [run_take_succ (by omega), hq] at hq'
      simp only [Option.bind_some] at hq'
      have hmem : u[k] ∈ alpha := hc ▸ hS k hkS
      rcases ok_succ (hall ps hps) hmem with h1 | ⟨ps', h1, hps'⟩
      · exfalso
        simp only [PS.succ, hst, Bool.false_eq_true, ↓reduceIte, hq'] at h1
        revert h1; split <;> simp
      · simp only [PS.succ, hst, Bool.false_eq_true, ↓reduceIte, hq'] at h1
        revert h1; split
        · rename_i f hf
          intro h1; simp only [Option.some.injEq] at h1; subst h1
          have hfin := fin_lt hkS hS
          rw [hatS, ← hc] at hf
          obtain ⟨h2, h3⟩ := stepTracks_inv hkS hfin hf hfull
          refine ⟨_, hps', rfl, ?_, by simp, rfl, h2, by rw [h3, hfst], hwt⟩
          rw [run_take_succ (by omega), hq]; simp [hq']
        · simp
  obtain ⟨ps, hps, hst, hq, hatS, hatW, hfull, hfst, hwt⟩ := P1 u.length (Nat.le_refl _)
  rw [List.take_length, hqu] at hq
  simp only [Option.some.injEq] at hq
  have hsw : ps.switch A1 A2 = some { ps with stage := true, q := A2.start } := by
    simp [PS.switch, hst, ← hq, haccu]
  have hps2 : { ps with stage := true, q := A2.start } ∈ V := by
    have := hall ps hps
    simp only [PS.ok, hsw, Bool.and_eq_true] at this
    exact List.contains_iff_mem.mp this.1.2
  -- phase 2
  have P2 : ∀ j ≤ w.length, ∃ ps ∈ V, ps.stage = true ∧ A2.run A2.start (w.take j) = some ps.q ∧
      ps.atS = (u.length + j == 0) ∧ ps.atW = (j == 0) ∧ AllT S (u.length + j) ps.full ∧
      ps.full.map Prod.fst = RF ∧ AllT w.toArray j ps.wt ∧ ps.wt.map Prod.fst = RW := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨_, hps2, rfl, by simp [DFA.run], by simp [hatS], by simp [hatW], by simpa using hfull,
        hfst, ?_, by simp [hwt, Function.comp_def]⟩
      intro x hx; simp [hwt] at hx; obtain ⟨r, _, rfl⟩ := hx; exact tinv_init _ _
    | succ j ih =>
      intro hj
      obtain ⟨ps, hps, hst, hq, hatS, hatW, hfull, hfst, hwt, hwfst⟩ := ih (by omega)
      have hkS : u.length + j < S.size := by simp [S]; omega
      have hjW : j < w.toArray.size := by simp; omega
      have hc : S[u.length + j] = w[j] := by
        simp [S, List.getElem_append_right (show u.length ≤ u.length + j by omega)]
      have hcW : w.toArray[j] = w[j] := by simp
      obtain ⟨q', hq'⟩ := run_prefix hqw (j + 1)
      rw [run_take_succ (by omega), hq] at hq'
      simp only [Option.bind_some] at hq'
      have hmem : w[j] ∈ alpha := hcW ▸ hW j hjW
      rcases ok_succ (hall ps hps) hmem with h1 | ⟨ps', h1, hps'⟩
      · exfalso
        simp only [PS.succ, hst, ↓reduceIte, hq'] at h1
        revert h1; split <;> simp
      · simp only [PS.succ, hst, ↓reduceIte, hq'] at h1
        revert h1; split
        · rename_i f wt' hf hwt'
          intro h1; simp only [Option.some.injEq] at h1; subst h1
          rw [hatS, ← hc] at hf
          rw [hatW, ← hcW] at hwt'
          obtain ⟨h2, h3⟩ := stepTracks_inv hkS (fin_lt hkS hS) hf hfull
          obtain ⟨h4, h5⟩ := stepTracks_inv hjW (fin_lt hjW hW) hwt' hwt
          refine ⟨_, hps', rfl, ?_, by simp, by simp, by simpa [Nat.add_assoc] using h2,
            by rw [h3, hfst], h4, by rw [h5, hwfst]⟩
          rw [run_take_succ (by omega), hq]; simp [hq']
        · simp
  obtain ⟨ps, hps, hst, hq, hatS, hatW, hfull, hfst, hwt, hwfst⟩ := P2 w.length (Nat.le_refl _)
  rw [List.take_length, hqw] at hq
  simp only [Option.some.injEq] at hq
  have hfin := (hall ps hps)
  simp only [PS.ok, PS.final, hst, ← hq, haccw, Bool.and_self, ↓reduceIte, Bool.and_eq_true] at hfin
  have hfin := hfin.1.1
  split at hfin
  · rename_i f ws hf hws
    have hSz : S.size = u.length + w.length := by simp [S]
    rw [hatS, show (u.length + w.length == 0) = (S.size == 0) by rw [hSz]] at hf
    rw [hatW, show (w.length == 0) = (w.toArray.size == 0) by simp] at hws
    refine ⟨f, ws, ?_, ?_, hfin⟩
    · have := finalTracks_inv hf (by rw [hSz]; exact hfull)
      rwa [hfst] at this
    · have := finalTracks_inv hws (by simpa using hwt)
      rwa [hwfst] at this
  · simp at hfin

theorem check_sound {A1 A2 : DFA} {RF RW : List Regex} {φ : List Bool → List Bool → Bool} {fuel : Nat}
    (h : check A1 A2 RF RW φ fuel = true) (u w : List Char) (hu : A1.Accepts u) (hw : A2.Accepts w)
    (halpha : ∀ c ∈ u ++ w, c ∈ alpha) :
    ∃ fs ws, AllRel (fun r b => (b = true ↔ Matches r (u ++ w).toArray)) RF fs ∧
      AllRel (fun r b => (b = true ↔ Matches r w.toArray)) RW ws ∧ φ fs ws = true :=
  checkV_sound h u w hu hw halpha

end FT
