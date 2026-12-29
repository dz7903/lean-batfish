import experiments.fattree.runs.trial.Langs

/-!
# Rendered AS paths are in the languages

The rendering of `fab ++ 64500 :: asns` is `f ++ w`, with `f` accepted by `dFU` (fabric ASes,
checked one by one) and `w` by `dW` (`render_split`, `dW_accepts`).
-/

namespace FT

open LeanBatfish

def dFU : DFA where
  step := (dF 2).step
  acc q := q == 0 || q == 11 || q == 22

theorem runS_append {σ : Type} (step : σ → Char → Option σ) :
    ∀ (l1 l2 : List Char) x, runS step x (l1 ++ l2) = (runS step x l1).bind (fun y => runS step y l2) := by
  intro l1
  induction l1 with
  | nil => intro l2 x; simp [runS]
  | cons c cs ih =>
    intro l2 x
    simp only [List.cons_append, runS]
    split
    · cases step x c with
      | none => simp
      | some y => simp [ih]
    · simp

def goE : Σ' G : String → String → List String → String,
    ∀ s a l, String.intercalate s (a :: l) = G a s l := ⟨_, fun _ _ _ => rfl⟩

def G := goE.1

theorem G_nil (acc s : String) : G acc s [] = acc := rfl
theorem G_cons (acc s a : String) (as : List String) : G acc s (a :: as) = G (acc ++ s ++ a) s as := rfl

theorem go_toList (s : String) : ∀ (l : List String) (acc : String),
    (G acc s l).toList = acc.toList ++ l.flatMap (fun a => s.toList ++ a.toList) := by
  intro l
  induction l with
  | nil => intro acc; simp [G_nil]
  | cons a as ih => intro acc; simp [G_cons, ih]

theorem intercalate_cons_toList (a : String) (l : List String) :
    (String.intercalate " " (a :: l)).toList = a.toList ++ l.flatMap (fun b => ' ' :: b.toList) := by
  rw [goE.2]; exact (go_toList " " l a).trans (by simp)

theorem asSet_single_toString (a : Nat) : toString (AsSet.single a) = toString a := by
  show AsSet.toString (AsSet.single a) = toString a
  simp only [AsSet.toString, AsSet.single, List.size_toArray, List.length_cons, List.length_nil]
  show String.intercalate "," [toString a] = toString a
  rw [goE.2]
  rfl

def fabChars (fab : List Nat) : List Char := fab.flatMap (fun a => (toString a).toList ++ [' '])

def wanChars (asns : List Nat) : List Char :=
  (toString 64500).toList ++ asns.flatMap (fun a => ' ' :: (toString a).toList)

theorem render_split (fab asns : List Nat) :
    (AsPath.render ((fab ++ 64500 :: asns).map AsSet.single).toArray).toList =
      fabChars fab ++ wanChars asns := by
  unfold AsPath.render
  simp only [List.toList_toArray, List.map_map]
  have hf : (toString ∘ AsSet.single) = (fun a : Nat => toString a) := by
    funext a; simp [asSet_single_toString]
  rw [hf]
  induction fab with
  | nil =>
    simp only [List.nil_append, List.map_cons, intercalate_cons_toList, fabChars, wanChars,
      List.flatMap_nil, List.nil_append, List.flatMap_map]
  | cons a fab ih =>
    simp only [List.cons_append, List.map_cons, intercalate_cons_toList] at ih ⊢
    simp only [fabChars, List.flatMap_cons, List.append_assoc] at ih ⊢
    congr 1
    cases fab with
    | nil => simp [wanChars, List.flatMap_map]
    | cons b fab' =>
      simp only [List.cons_append, List.map_cons, List.flatMap_cons] at ih ⊢
      rw [intercalate_cons_toList] at ih
      rw [ih]
      simp

/-! ## Digits -/

theorem dig_alpha (c : Char) (h : c.isDigit = true) : c ∈ alpha := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc : c = Char.ofNat c.toNat := (Char.ofNat_toNat c).symm
  have h1 : 48 ≤ c.toNat := h.1
  have h2 : c.toNat ≤ 57 := h.2
  have : c.toNat = 48 ∨ c.toNat = 49 ∨ c.toNat = 50 ∨ c.toNat = 51 ∨ c.toNat = 52 ∨ c.toNat = 53 ∨
    c.toNat = 54 ∨ c.toNat = 55 ∨ c.toNat = 56 ∨ c.toNat = 57 := by omega
  rcases this with h|h|h|h|h|h|h|h|h|h <;> rw [hc, h] <;> decide

theorem ofDigitChars_lt : ∀ (l : List Char), (∀ c ∈ l, c.isDigit = true) → ∀ init,
    Nat.ofDigitChars 10 l init < (init + 1) * 10 ^ l.length := by
  intro l
  induction l with
  | nil => intro _ init; simp
  | cons c l ih =>
    intro hd init
    rw [Nat.ofDigitChars_cons]
    have hc := hd c (List.mem_cons_self)
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
    have h1 : c.toNat - '0'.toNat ≤ 9 := by
      have : c.toNat ≤ 57 := hc.2
      simp; omega
    have := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (10 * init + (c.toNat - '0'.toNat))
    simp only [List.length_cons, Nat.pow_succ]
    calc _ < _ := this
      _ ≤ (10 * init + 10) * 10 ^ l.length := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [Nat.mul_comm (init + 1), Nat.mul_assoc, Nat.mul_comm]; congr 1
theorem digit_ne_space {c : Char} (h : c.isDigit = true) : (c == ' ') = false := by
  cases hc : c == ' '
  · rfl
  · simp at hc; subst hc; simp [Char.isDigit] at h

theorem step_O (q : Nat) (c : Char) (h1 : 11 ≤ q) (h2 : q ≤ 21) (hc : c.isDigit = true) :
    dW.step q c = some (if q ≤ 20 then q + 1 else 21) := by
  have hs := digit_ne_space hc
  simp only [dW, hs, isDig, hc, Bool.not_true]
  have : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 4 ∧ q ≠ 6 ∧ q ≠ 7 := by omega
  simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2]
  by_cases h : q ≤ 20
  · simp [h]; omega
  · have : q = 21 := by omega
    subst this; simp

theorem step_P (q : Nat) (c : Char) (h1 : 32 ≤ q) (h2 : q ≤ 40) (hc : c.isDigit = true) :
    dW.step q c = some (if q ≤ 39 then q + 1 else 21) := by
  have hs := digit_ne_space hc
  simp only [dW, hs, isDig, hc, Bool.not_true]
  have : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 4 ∧ q ≠ 6 ∧ q ≠ 7 ∧ q ≠ 21 := by omega
  simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.1,
    this.2.2.2.2.2.2.2]
  by_cases h : q ≤ 39
  · simp [h]; omega
  · have : q = 40 := by omega
    subst this; simp

theorem run_O : ∀ (ds : List Char), (∀ c ∈ ds, c.isDigit = true) → ∀ q, 11 ≤ q → q ≤ 21 →
    ∃ q', runS dW.step q ds = some q' ∧ 11 ≤ q' ∧ q' ≤ 21 := by
  intro ds
  induction ds with
  | nil => intro _ q h1 h2; exact ⟨q, rfl, h1, h2⟩
  | cons c cs ih =>
    intro hd q h1 h2
    have hc := hd c List.mem_cons_self
    simp only [runS, dig_alpha c hc, ite_true, step_O q c h1 h2 hc, Option.bind_some]
    exact ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) _ (by split <;> omega) (by split <;> omega)

theorem run_P : ∀ (ds : List Char), (∀ c ∈ ds, c.isDigit = true) → ∀ q, 32 ≤ q → q ≤ 40 →
    ∃ q', runS dW.step q ds = some q' ∧ (q + ds.length ≤ 40 → q' = q + ds.length) ∧
      (40 < q + ds.length → 11 ≤ q' ∧ q' ≤ 21) := by
  intro ds
  induction ds with
  | nil => intro _ q _ _; exact ⟨q, rfl, by simp, by simp; omega⟩
  | cons c cs ih =>
    intro hd q h1 h2
    have hc := hd c List.mem_cons_self
    have hcs : ∀ x ∈ cs, x.isDigit = true := fun x hx => hd x (List.mem_cons_of_mem _ hx)
    simp only [runS, dig_alpha c hc, ite_true, step_P q c h1 h2 hc, Option.bind_some, List.length_cons]
    by_cases hq : q ≤ 39
    · simp only [hq, ite_true]
      obtain ⟨q', hr, ha, hb⟩ := ih hcs (q + 1) (by omega) (by omega)
      exact ⟨q', hr, fun h => by rw [ha (by omega)]; omega, fun h => hb (by omega)⟩
    · simp only [hq, ite_false]
      obtain ⟨q', hr, h1', h2'⟩ := run_O cs hcs 21 (by omega) (by omega)
      exact ⟨q', hr, fun h => by omega, fun _ => ⟨h1', h2'⟩⟩

theorem step_6 (c : Char) (hc : c.isDigit = true) (h0 : c ≠ '0') :
    dW.step 6 c = some (if c = '4' then 7 else 11) := by
  have hs := digit_ne_space hc
  simp only [dW, hs, isDig, hc, Bool.not_true]
  simp [h0]; split <;> rfl

theorem step_7 (c : Char) (hc : c.isDigit = true) :
    dW.step 7 c = some (if c = '2' then 32 else 12) := by
  have hs := digit_ne_space hc
  simp only [dW, hs, isDig, hc, Bool.not_true]
  simp; split <;> rfl

theorem digits_head (a : Nat) (h0 : 0 < a) : ∀ rest, Nat.toDigits 10 a = '0' :: rest → False := by
  intro rest h
  have hv := Nat.ofDigitChars_ten_toDigits (n := a)
  rw [h, Nat.ofDigitChars_cons] at hv
  have hd : ∀ c ∈ rest, c.isDigit = true := fun c hc =>
    Nat.isDigit_of_mem_toDigits (b := 10) (n := a) (by decide) (by decide) (by rw [h]; exact List.mem_cons_of_mem _ hc)
  have hb := ofDigitChars_lt rest hd (10 * 0 + ('0'.toNat - '0'.toNat))
  simp only [Nat.mul_zero, Nat.sub_self, Nat.add_zero, Nat.zero_add, Nat.one_mul] at hb hv
  rw [hv] at hb
  have hl := (Nat.length_toDigits_le_iff (b := 10) (n := a) (k := rest.length + 1) (by decide) (by omega)).mpr
  cases rest with
  | nil => simp at hb; omega
  | cons x xs =>
    have := (Nat.length_toDigits_le_iff (b := 10) (n := a) (k := (x :: xs).length) (by decide)
      (by simp)).mpr hb
    rw [h] at this; simp at this; omega

theorem digits_42 (a : Nat) (h1 : a < 4200000000) : ∀ rest, Nat.toDigits 10 a = '4' :: '2' :: rest →
    rest.length = 8 → False := by
  intro rest h hl
  have hv := Nat.ofDigitChars_ten_toDigits (n := a)
  rw [h, Nat.ofDigitChars_cons, Nat.ofDigitChars_cons, Nat.ofDigitChars_eq_ofDigitChars_zero, hl] at hv
  simp at hv
  omega

theorem tok_accept (a : Nat) (h0 : 0 < a) (h1 : a < 4200000000) :
    ∃ q, runS dW.step 6 (toString a).toList = some q ∧ wAcc q = true := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  have hd : ∀ c ∈ Nat.toDigits 10 a, c.isDigit = true := fun c hc =>
    Nat.isDigit_of_mem_toDigits (b := 10) (n := a) (by decide) (by decide) hc
  generalize hds : Nat.toDigits 10 a = ds at hd
  cases ds with
  | nil => exact absurd hds Nat.toDigits_ne_nil
  | cons c0 rest =>
    have hc0 := hd c0 List.mem_cons_self
    have hne : c0 ≠ '0' := by
      intro he; subst he; exact digits_head a h0 rest hds
    have hrest : ∀ c ∈ rest, c.isDigit = true := fun c hc => hd c (List.mem_cons_of_mem _ hc)
    simp only [runS, dig_alpha c0 hc0, ite_true, step_6 c0 hc0 hne, Option.bind_some]
    by_cases h4 : c0 = '4'
    · simp only [h4, ite_true]
      cases rest with
      | nil => exact ⟨7, rfl, rfl⟩
      | cons c1 rest' =>
        have hc1 := hrest c1 List.mem_cons_self
        have hrest' : ∀ c ∈ rest', c.isDigit = true := fun c hc => hrest c (List.mem_cons_of_mem _ hc)
        simp only [runS, dig_alpha c1 hc1, ite_true, step_7 c1 hc1, Option.bind_some]
        by_cases h2 : c1 = '2'
        · simp only [h2, ite_true]
          obtain ⟨q', hr, ha, hb⟩ := run_P rest' hrest' 32 (by omega) (by omega)
          refine ⟨q', hr, ?_⟩
          by_cases hle : 32 + rest'.length ≤ 40
          · have := ha hle
            have h8 : rest'.length ≠ 8 := by
              intro h8; subst h4 h2; exact digits_42 a h1 rest' hds h8
            subst this
            simp [wAcc]; omega
          · have := hb (by omega)
            simp [wAcc]; omega
        · simp only [h2, ite_false]
          obtain ⟨q', hr, h1', h2'⟩ := run_O rest' hrest' 12 (by omega) (by omega)
          exact ⟨q', hr, by simp [wAcc]; omega⟩
    · simp only [h4, ite_false]
      obtain ⟨q', hr, h1', h2'⟩ := run_O rest hrest 11 (by omega) (by omega)
      exact ⟨q', hr, by simp [wAcc]; omega⟩

theorem step_sp (q : Nat) (h : wAcc q = true) : dW.step q ' ' = some 6 := by
  simp only [wAcc, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  have : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 4 := by omega
  simp [dW, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, wAcc]
  omega

theorem wan_tail : ∀ (asns : List Nat), (∀ a ∈ asns, 0 < a ∧ a < 4200000000) → ∀ q, wAcc q = true →
    ∃ q', runS dW.step q (asns.flatMap (fun a => ' ' :: (toString a).toList)) = some q' ∧ wAcc q' = true := by
  intro asns
  induction asns with
  | nil => intro _ q hq; exact ⟨q, rfl, hq⟩
  | cons a as ih =>
    intro h q hq
    obtain ⟨q1, h1, h2⟩ := tok_accept a (h a List.mem_cons_self).1 (h a List.mem_cons_self).2
    simp only [List.flatMap_cons, List.cons_append, runS, show ' ' ∈ alpha by decide, ite_true,
      step_sp q hq, Option.bind_some]
    rw [runS_append, h1, Option.bind_some]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) q1 h2

theorem wan_accept (asns : List Nat) (h : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) :
    Accepts dW 0 (wanChars asns) := by
  unfold wanChars
  have h5 : runS dW.step 0 (toString 64500).toList = some 5 := by decide
  obtain ⟨q, hq, ha⟩ := wan_tail asns h 5 rfl
  exact ⟨q, by rw [runS_append, h5, Option.bind_some]; exact hq, ha⟩

def fabTok (a : Nat) : Bool :=
  runS (dF 2).step 0 ((toString a).toList ++ [' ']) == some 11 &&
  runS (dF 2).step 11 ((toString a).toList ++ [' ']) == some 22

theorem fab_accept (fab : List Nat) (hlen : fab.length ≤ 2) (htok : ∀ a ∈ fab, fabTok a = true) :
    Accepts dFU 0 (fabChars fab) := by
  match fab, hlen with
  | [], _ => exact ⟨0, rfl, rfl⟩
  | [a], _ =>
    have := htok a (by simp)
    simp only [fabTok, Bool.and_eq_true, beq_iff_eq] at this
    refine ⟨11, ?_, rfl⟩
    simp only [fabChars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact this.1
  | [a, b], _ =>
    have ha := htok a (by simp)
    have hb := htok b (by simp)
    simp only [fabTok, Bool.and_eq_true, beq_iff_eq] at ha hb
    refine ⟨22, ?_, rfl⟩
    simp only [fabChars, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [runS_append]
    show (runS dFU.step 0 ((toString a).toList ++ [' '])).bind _ = _
    rw [show dFU.step = (dF 2).step from rfl, ha.1, Option.bind_some, hb.2]

/-- **Regex facts on rendered paths**, from a passed exploration. -/
theorem paths_explore (RS RW : List Regex) (P : List Bool → List Bool → Bool)
    (dA : DFA) (qA : Nat) (hc : exploreCheck dA qA dW 0 RS RW P = true) (fab asns : List Nat)
    (hf : Accepts dA qA (fabChars fab)) (hasns : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) :
    P (RS.map (fun r => r.find (AsPath.render ((fab ++ 64500 :: asns).map AsSet.single).toArray)))
      (RW.map (fun r => r.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray))) = true := by
  have hw := wan_accept asns hasns
  have hok : RS.all okB = true ∧ RW.all okB = true := by
    unfold exploreCheck at hc
    simp only [Bool.and_eq_true] at hc
    exact hc.1.1.1.1.1
  simp only [List.all_eq_true] at hok
  have hs := explore_sound dA qA dW 0 RS RW P 20000 hc _ _ hf hw
  have hfa : ∀ c ∈ fabChars fab, c ∈ alpha := by
    obtain ⟨q, hq, _⟩ := hf; exact runS_alpha _ _ _ _ hq
  have hwa : ∀ c ∈ wanChars asns, c ∈ alpha := by
    obtain ⟨q, hq, _⟩ := hw; exact runS_alpha _ _ _ _ hq
  have e1 := render_split fab asns
  have e2 := render_split [] asns
  simp only [List.nil_append, fabChars, List.flatMap_nil] at e2
  have hm1 : RS.map (fun r => r.find (AsPath.render ((fab ++ 64500 :: asns).map AsSet.single).toArray)) =
      RS.map (fun r => acceptT r (fabChars fab ++ wanChars asns)) := by
    apply List.map_congr_left
    intro r hr
    rw [find_stream r (hok.1 r hr) _ (by
      rw [e1]; intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact hfa c h
      · exact hwa c h), e1]
  have hm2 : RW.map (fun r => r.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray)) =
      RW.map (fun r => acceptT r (wanChars asns)) := by
    apply List.map_congr_left
    intro r hr
    rw [find_stream r (hok.2 r hr) _ (by rw [e2]; exact hwa), e2]
  rw [hm1, hm2]; exact hs

end FT
