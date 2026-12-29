import experiments.fattree.runs.trial.RegexCheck
import LeanBatfish.Net.AsPath

/-!
# The automaton reads the renderings of the network's AS paths

For `pre` network ASes (`4200000000 ≤ a < 4300000000`) and `asns` positive numbers below
`4200000000`, the rendering of `pre ++ [64500] ++ asns` is accepted by `dstep`; the simulations of
`pinit zs ws` follow it from its start, and from the start of `64500` (`run_path`).
-/

namespace Company.Trial.Rx

open LeanBatfish

/-! ## Decimal digits -/

theorem toDigits_split : ∀ k n, 10 ^ k ≤ n →
    ∃ l, Nat.toDigits 10 n = Nat.toDigits 10 (n / 10 ^ k) ++ l ∧ l.length = k := by
  intro k
  induction k with
  | zero => intro n _; exact ⟨[], by simp, rfl⟩
  | succ k ih =>
    intro n hn
    have h10 : 10 ≤ n := by
      have : 10 ^ 1 ≤ 10 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp at this; omega
    have hk : 10 ^ k ≤ n / 10 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [Nat.pow_succ] at hn; exact hn
    obtain ⟨l, hl, hlen⟩ := ih (n / 10) hk
    refine ⟨l ++ [Nat.digitChar (n % 10)], ?_, by simp [hlen]⟩
    rw [Nat.toDigits_eq_if (by omega), if_neg (by omega), hl, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    simp [Nat.mul_comm]

theorem isDigitC_of_mem {n : Nat} {c : Char} (h : c ∈ Nat.toDigits 10 n) : isDigitC c = true := by
  have := Nat.isDigit_of_mem_toDigits (by omega) (by omega) h
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  simp only [isDigitC, Bool.and_eq_true, decide_eq_true_eq]
  exact this

theorem toDigits_head : ∀ n, 1 ≤ n → ∃ c rest, Nat.toDigits 10 n = c :: rest ∧ c ≠ '0' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · rename_i h
      refine ⟨_, [], rfl, ?_⟩
      have : n ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := by simp; omega
      simp at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨c, rest, h1, h2⟩ := ih (n / 10) (by omega) (by omega)
      exact ⟨c, rest ++ [Nat.digitChar (n % 10)], by rw [h1]; simp, h2⟩

theorem toDigits_pre {n : Nat} (h1 : 4200000000 ≤ n) (h2 : n < 4300000000) :
    ∃ l, Nat.toDigits 10 n = '4' :: '2' :: l := by
  obtain ⟨l, hl, _⟩ := toDigits_split 8 n (by omega)
  have : n / 10 ^ 8 = 42 := by omega
  rw [this] at hl
  exact ⟨l, by rw [hl]; rfl⟩

theorem toDigits_not42 {n : Nat} (h : n < 4200000000) (l : List Char) (hl : l.length = 8) :
    Nat.toDigits 10 n ≠ '4' :: '2' :: l := by
  intro he
  have hlen : (Nat.toDigits 10 n).length = 10 := by rw [he]; simp [hl]
  have h9 : 10 ^ 9 ≤ n := by
    have := (Nat.length_toDigits_le_iff (b := 10) (n := n) (k := 9) (by omega) (by omega))
    rcases Nat.lt_or_ge n (10 ^ 9) with h' | h'
    · have := this.mpr h'; omega
    · exact h'
  obtain ⟨l', hl', hlen'⟩ := toDigits_split 8 n (by omega)
  have hm1 : 10 ≤ n / 10 ^ 8 := by omega
  have hm2 : n / 10 ^ 8 < 42 := by omega
  have hA : Nat.toDigits 10 (n / 10 ^ 8) = ['4', '2'] := by
    rw [hl'] at he
    have hl2 : (Nat.toDigits 10 (n / 10 ^ 8)).length = 2 := by
      have := congrArg List.length he; simp [hl, hlen'] at this; omega
    match hd : Nat.toDigits 10 (n / 10 ^ 8), hl2 with
    | [a, b], _ => rw [hd] at he; simp at he; rw [he.1, he.2.1]
  have key : ∀ m, m < 42 → 10 ≤ m → Nat.toDigits 10 m ≠ ['4', '2'] := by decide
  exact key _ hm2 hm1 hA

/-! ## The automaton on tokens -/

theorem run_digits9 : ∀ l : List Char, (∀ c ∈ l, isDigitC c = true) → l.foldl dstep 9 = 9 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro h; simp only [List.foldl_cons]
    have : dstep 9 c = 9 := by simp [dstep, h c List.mem_cons_self]
    rw [this]; exact ih fun c' hc => h c' (List.mem_cons_of_mem _ hc)

theorem run_digits2 : ∀ l : List Char, (∀ c ∈ l, isDigitC c = true) → l.foldl dstep 2 = 2 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro h; simp only [List.foldl_cons]
    have : dstep 2 c = 2 := by simp [dstep, h c List.mem_cons_self]
    rw [this]; exact ih fun c' hc => h c' (List.mem_cons_of_mem _ hc)

/-- From `11 + k` (after `42` and `k` digits), `l` more digits. -/
theorem run_digits42 : ∀ (l : List Char) (k : Nat), k ≤ 8 → (∀ c ∈ l, isDigitC c = true) →
    l.foldl dstep (11 + k) = (if k + l.length ≤ 8 then 11 + k + l.length else 9) := by
  intro l
  induction l with
  | nil => intro k hk _; simp; omega
  | cons c l ih =>
    intro k hk h
    simp only [List.foldl_cons, List.length_cons]
    have hc := h c List.mem_cons_self
    have hl := fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    by_cases hk8 : k = 8
    · subst hk8
      have : dstep (11 + 8) c = 9 := by simp [dstep, hc]
      rw [this, run_digits9 l hl]; simp; omega
    · have : dstep (11 + k) c = 11 + (k + 1) := by
        have : k ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by simp; omega
        simp at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dstep, hc]
      rw [this, ih (k + 1) (by omega) hl]
      split <;> split <;> omega

/-- The states at the end of an AS after `64500`. -/
def tokAcc (d : Nat) : Bool := d == 9 || d == 10 || (11 ≤ d && d ≤ 18)

theorem dacc_of_tokAcc {d : Nat} (h : tokAcc d = true) : dacc d = true := by
  simp only [tokAcc, dacc, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

theorem space_of_tokAcc {d : Nat} (h : tokAcc d = true) : dstep d ' ' = 8 := by
  simp only [tokAcc, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  have : d ∈ [9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by simp; omega
  simp at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem run_asn {n : Nat} (h1 : 0 < n) (h2 : n < 4200000000) :
    tokAcc ((Nat.toDigits 10 n).foldl dstep 8) = true := by
  obtain ⟨c, rest, hd, hc⟩ := toDigits_head n h1
  have hdig : ∀ x ∈ c :: rest, isDigitC x = true := fun x hx => isDigitC_of_mem (hd ▸ hx)
  have hcd := hdig c List.mem_cons_self
  have hrd := fun x hx => hdig x (List.mem_cons_of_mem _ hx)
  rw [hd]
  simp only [List.foldl_cons]
  by_cases h4 : c = '4'
  · subst h4
    have : dstep 8 '4' = 10 := rfl
    rw [this]
    cases rest with
    | nil => rfl
    | cons d r =>
      simp only [List.foldl_cons]
      have hdd := hrd d List.mem_cons_self
      have hrr := fun x hx => hrd x (List.mem_cons_of_mem _ hx)
      by_cases h2' : d = '2'
      · subst h2'
        have : dstep 10 '2' = 11 + 0 := rfl
        rw [this, run_digits42 r 0 (by omega) hrr]
        have hne : r.length ≠ 8 := by
          intro hl; exact toDigits_not42 h2 r hl hd
        split
        · simp [tokAcc]; omega
        · rfl
      · have : dstep 10 d = 9 := by simp [dstep, h2', hdd]
        rw [this, run_digits9 r hrr]; rfl
  · have : dstep 8 c = 9 := by simp [dstep, h4, hcd, hc]
    rw [this, run_digits9 rest hrd]; rfl

theorem run_pre {n : Nat} (h1 : 4200000000 ≤ n) (h2 : n < 4300000000) {d : Nat} (hd : isP0 d = true) :
    (Nat.toDigits 10 n ++ [' ']).foldl dstep d = 20 := by
  obtain ⟨l, hl⟩ := toDigits_pre h1 h2
  have hdig : ∀ x ∈ l, isDigitC x = true := fun x hx => isDigitC_of_mem (hl ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  rw [hl]
  simp only [List.cons_append, List.foldl_cons, List.foldl_append]
  have : dstep d '4' = 1 := by simp only [isP0, Bool.or_eq_true, beq_iff_eq] at hd; rcases hd with rfl | rfl <;> rfl
  rw [this]
  have : dstep 1 '2' = 2 := rfl
  rw [this, run_digits2 l hdig]
  rfl

/-! ## Renderings -/

/-- The characters of the rendering of a path of single ASes. -/
def tokChars : List Nat → List Char
  | [] => []
  | [a] => Nat.toDigits 10 a
  | a :: b :: l => Nat.toDigits 10 a ++ ' ' :: tokChars (b :: l)

theorem toList_toString (a : Nat) : (toString a).toList = Nat.toDigits 10 a := by
  show (Nat.repr a).toList = _
  exact Nat.toList_repr

theorem render_toList : ∀ xs : List Nat,
    (AsPath.render ((xs.map AsSet.single).toArray)).toList = tokChars xs := by
  have hs : ∀ a : Nat, toString (AsSet.single a) = toString a := by
    intro a; show AsSet.toString _ = _; simp [AsSet.toString, AsSet.single, String.intercalate_singleton]
  intro xs
  unfold AsPath.render
  simp only [List.toList_toArray, List.map_map, Function.comp_def, hs]
  induction xs with
  | nil => simp [tokChars]
  | cons a l ih =>
    cases l with
    | nil => simp [tokChars, String.intercalate_singleton, toList_toString]
    | cons b l =>
      simp only [List.map_cons] at ih ⊢
      rw [String.intercalate_cons_cons]
      simp only [String.toList_append, ih, toList_toString, tokChars]
      simp

theorem tokChars_append (pre : List Nat) (b : Nat) (l : List Nat) :
    tokChars (pre ++ b :: l) = pre.flatMap (fun a => Nat.toDigits 10 a ++ [' ']) ++ tokChars (b :: l) := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    cases pre with
    | nil => simp [tokChars]
    | cons a' pre' => simp only [List.cons_append, tokChars] at ih ⊢; rw [ih]; simp

theorem mem_alphabet {c : Char} (h : isDigitC c = true ∨ c = ' ') : c ∈ alphabet := by
  rcases h with h | rfl
  · simp only [isDigitC, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : 48 ≤ c.toNat := h.1
    have h2 : c.toNat ≤ 57 := h.2
    rw [← Char.ofNat_toNat c]
    generalize c.toNat = n at h1 h2
    have : n ∈ [48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by simp; omega
    simp at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp [alphabet]

/-! ## The runs on a rendering -/

def pnRun : Nat → List Char → Bool
  | _, [] => false
  | d, c :: cs => (d == 2 && c == ' ') || pnRun (dstep d c) cs

theorem run_snd (cs : List Char) : ∀ st : PSt, (cs.foldl pstep st).2.1 = (st.2.1 || pnRun st.1 cs) := by
  induction cs with
  | nil => intro st; simp [pnRun]
  | cons c cs ih => intro st; simp only [List.foldl_cons, ih, pnRun, pstep, Bool.or_assoc]

theorem pnRun_w : ∀ (cs : List Char) (d : Nat), 3 ≤ d ∧ d ≠ 20 → pnRun d cs = false := by
  intro cs
  induction cs with
  | nil => intro d _; rfl
  | cons c cs ih =>
    intro d hd
    simp only [pnRun, Bool.or_eq_false_iff]
    exact ⟨by simp; omega, ih _ (dstep_w d c hd)⟩

theorem pnRun_digits2 : ∀ l : List Char, (∀ c ∈ l, isDigitC c = true) → pnRun 2 (l ++ [' ']) = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro h
    have hc := h c List.mem_cons_self
    simp only [List.cons_append, pnRun]
    have h1 : dstep 2 c = 2 := by simp [dstep, hc]
    have h2 : (c == ' ') = false := by
      cases hcs : c == ' '
      · rfl
      · simp at hcs; subst hcs; simp [isDigitC] at hc
    rw [h1, h2, ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]; simp

theorem run_ws_w (cs : List Char) : ∀ st : PSt, 3 ≤ st.1 ∧ st.1 ≠ 20 →
    (cs.foldl pstep st).2.2.2 = st.2.2.2.map (fun p => (p.1, cs.foldl (simStep p.1) p.2)) := by
  induction cs with
  | nil => intro st _; simp
  | cons c cs ih =>
    intro st hst
    simp only [List.foldl_cons]
    rw [ih _ (dstep_w st.1 c hst)]
    have : isP0 st.1 = false := by simp [isP0]; omega
    simp [pstep, this, List.map_map, Function.comp_def]

/-- The first part: network ASes, each followed by a space. -/
theorem run_prefix (pre : List Nat) (hpre : ∀ a ∈ pre, 4200000000 ≤ a ∧ a < 4300000000) :
    ∀ st : PSt, isP0 st.1 = true →
      let st' := (pre.flatMap (fun a => Nat.toDigits 10 a ++ [' '])).foldl pstep st
      isP0 st'.1 = true ∧ st'.2.1 = (st.2.1 || !pre.isEmpty) ∧
        st'.2.2.1 = st.2.2.1.map (fun p => (p.1, (pre.flatMap (fun a => Nat.toDigits 10 a ++ [' '])).foldl (simStep p.1) p.2)) := by
  intro st hst
  refine ⟨?_, ?_, run_zs _ st⟩
  · rw [run_fst]
    induction pre generalizing st with
    | nil => exact hst
    | cons a pre ih =>
      simp only [List.flatMap_cons, List.foldl_append]
      have h1 := run_pre (hpre a List.mem_cons_self).1 (hpre a List.mem_cons_self).2 hst
      rw [List.foldl_append] at h1
      rw [h1]
      exact ih (fun b hb => hpre b (List.mem_cons_of_mem _ hb)) ((20, st.2) : PSt) rfl
  · rw [run_snd]
    cases pre with
    | nil => simp [pnRun]
    | cons a pre =>
      simp only [List.isEmpty_cons, Bool.not_false, Bool.or_true, Bool.or_eq_true]
      right
      obtain ⟨l, hl⟩ := toDigits_pre (hpre a List.mem_cons_self).1 (hpre a List.mem_cons_self).2
      have hdig : ∀ x ∈ l, isDigitC x = true :=
        fun x hx => isDigitC_of_mem (hl ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      simp only [List.flatMap_cons, hl]
      have key : ∀ d rest, isP0 d = true → pnRun d (('4' :: '2' :: l ++ [' ']) ++ rest) = true := by
        intro d rest hd
        have hd4 : dstep d '4' = 1 := by
          simp only [isP0, Bool.or_eq_true, beq_iff_eq] at hd; rcases hd with rfl | rfl <;> rfl
        have h2 : pnRun 2 (l ++ [' '] ++ rest) = true := by
          clear hl
          induction l with
          | nil => simp [pnRun]
          | cons c l ih =>
            have hc := hdig c List.mem_cons_self
            simp only [List.cons_append, pnRun]
            have h1 : dstep 2 c = 2 := by simp [dstep, hc]
            rw [h1, ih (fun x hx => hdig x (List.mem_cons_of_mem _ hx))]; simp
        have h12 : dstep 1 '2' = 2 := rfl
        simp only [List.cons_append, pnRun, hd4, h12]
        simp only [List.append_assoc, List.singleton_append] at h2
        simp [h2]
      have := key st.1 ((pre.flatMap fun a => Nat.toDigits 10 a ++ [' '])) hst
      simpa [List.append_assoc] using this

/-- After `64500`, the automaton reads ASes and accepts. -/
theorem run_asns : ∀ (asns : List Nat), (∀ a ∈ asns, 0 < a ∧ a < 4200000000) →
    ∀ d, (d = 7 ∨ tokAcc d = true) →
      dacc ((asns.flatMap fun a => ' ' :: Nat.toDigits 10 a).foldl dstep d) = true := by
  intro asns
  induction asns with
  | nil =>
    intro _ d hd
    simp only [List.flatMap_nil, List.foldl_nil]
    rcases hd with rfl | hd
    · rfl
    · exact dacc_of_tokAcc hd
  | cons a asns ih =>
    intro h d hd
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
    have hs : dstep d ' ' = 8 := by
      rcases hd with rfl | hd
      · rfl
      · exact space_of_tokAcc hd
    rw [hs]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _
      (Or.inr (run_asn (h a List.mem_cons_self).1 (h a List.mem_cons_self).2))

theorem tokChars_cons : ∀ (l : List Nat) (b : Nat),
    tokChars (b :: l) = Nat.toDigits 10 b ++ l.flatMap (fun a => ' ' :: Nat.toDigits 10 a)
  | [], b => by simp [tokChars]
  | a :: l, b => by simp only [tokChars]; rw [tokChars_cons l a]; simp

theorem tokChars_W (asns : List Nat) :
    tokChars (64500 :: asns) = ['6', '4', '5', '0', '0'] ++ asns.flatMap (fun a => ' ' :: Nat.toDigits 10 a) := by
  rw [tokChars_cons]; rfl

theorem tokChars_ok : ∀ (xs : List Nat) (c : Char), c ∈ tokChars xs → isDigitC c = true ∨ c = ' '
  | [], c, h => by simp [tokChars] at h
  | [a], c, h => Or.inl (isDigitC_of_mem h)
  | a :: b :: l, c, h => by
    simp only [tokChars, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact Or.inl (isDigitC_of_mem h)
    · exact Or.inr h
    · exact tokChars_ok (b :: l) c h

theorem ws_fst (cs : List Char) : ∀ st : PSt, (cs.foldl pstep st).2.2.2.map Prod.fst = st.2.2.2.map Prod.fst := by
  induction cs with
  | nil => intro st; rfl
  | cons c cs ih => intro st; simp only [List.foldl_cons]; rw [ih]; simp [pstep, List.map_map, Function.comp_def]

theorem run_path (zs ws : List Regex) (pre asns : List Nat)
    (hpre : ∀ a ∈ pre, 4200000000 ≤ a ∧ a < 4300000000) (hasns : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) :
    let cs := tokChars (pre ++ 64500 :: asns)
    let st := cs.foldl pstep (pinit zs ws)
    (∀ c ∈ cs, c ∈ alphabet) ∧ dacc st.1 = true ∧ st.2.1 = !pre.isEmpty ∧
    st.2.2.1.map (fun p => simFinal p.1 p.2) = zs.map (fun r => simFinal r (cs.foldl (simStep r) simInit)) ∧
    st.2.2.2.map (fun p => simFinal p.1 p.2) =
      ws.map (fun r => simFinal r ((tokChars (64500 :: asns)).foldl (simStep r) simInit)) := by
  intro cs st
  have hcs : cs = pre.flatMap (fun a => Nat.toDigits 10 a ++ [' ']) ++
      ('6' :: (['4', '5', '0', '0'] ++ asns.flatMap (fun a => ' ' :: Nat.toDigits 10 a))) := by
    simp only [cs, tokChars_append, tokChars_W]; rfl
  obtain ⟨hp0, hpn, hzs⟩ := run_prefix pre hpre (pinit zs ws) rfl
  generalize hst1 : (pre.flatMap (fun a => Nat.toDigits 10 a ++ [' '])).foldl pstep (pinit zs ws) = st1 at hp0 hpn hzs
  have hd1 : dstep st1.1 '6' = 3 := by
    simp only [isP0, Bool.or_eq_true, beq_iff_eq] at hp0; rcases hp0 with h | h <;> rw [h] <;> rfl
  have hst : st = (['4', '5', '0', '0'] ++ asns.flatMap (fun a => ' ' :: Nat.toDigits 10 a)).foldl pstep
      (pstep st1 '6') := by
    simp only [st, hcs, List.foldl_append, hst1, List.foldl_cons]
  have hw3 : 3 ≤ (pstep st1 '6').1 ∧ (pstep st1 '6').1 ≠ 20 := by simp [pstep, hd1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    exact mem_alphabet (tokChars_ok _ c hc)
  · rw [hst, run_fst]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, pstep, hd1]
    exact run_asns asns hasns _ (Or.inl rfl)
  · rw [hst, run_snd, pnRun_w _ _ hw3]
    have h2 : (st1.1 == 2) = false := by simp only [isP0, Bool.or_eq_true, beq_iff_eq] at hp0; rcases hp0 with h | h <;> simp [h]
    simp [pstep, hpn, pinit, h2]
  · simp only [st, run_zs, pinit, List.map_map, Function.comp_def]
  · rw [hst, run_ws_w _ _ hw3]
    have hf : st1.2.2.2.map Prod.fst = ws := by rw [← hst1, ws_fst]; simp [pinit, Function.comp_def]
    simp only [pstep, hp0, ite_true, List.map_map, Function.comp_def, tokChars_W]
    rw [← hf, List.map_map]
    rfl

end Company.Trial.Rx
