import experiments.fattree.runs.trial.Dfa

/-!
# Running the automata of several regexes over rendered AS paths

A *tuple* holds the state of the automaton (`Dfa.lean`) of each regex of a list. `advT` reads a
string. `explore` computes the configurations reachable over the renderings of AS paths
`N ++ 64500 :: asns`, where the ASes of `N` come from a finite list and those of `asns` are any
positive numbers whose rendering is not `42` followed by eight digits.
-/

namespace Company.Rx

open LeanBatfish

abbrev T := List Q

/-- Once a match is found, the rest of the state does not matter. -/
def nrm (q : Q) : Q := if q.1 then (true, []) else q

def stepT (rs : List Regex) (st : Bool) (q : T) (c : Char) : T :=
  List.zipWith (fun r qi => nrm (stepQ r st qi c)) rs q

/-- Read characters; `st` says whether nothing was read before. -/
def advT (rs : List Regex) : Bool → T → List Char → T
  | _, q, [] => q
  | st, q, c :: cs => advT rs false (stepT rs st q c) cs

def finalT (rs : List Regex) (st : Bool) (q : T) : List Bool :=
  List.zipWith (fun r qi => finalQ r st qi) rs q

def initT (rs : List Regex) : T := rs.map fun _ => (false, [])

/-- The tracker of the digits of a token: how many (up to 11), and whether they begin with `42`. -/
structure Tk where
  len : Nat
  p42 : Nat  -- 0: nothing yet, 1: first digit 4, 2: begins with 42, 3: other
  deriving DecidableEq, Repr

def Tk.step (k : Tk) (c : Char) : Tk :=
  { len := min (k.len + 1) 11
    p42 := if k.len == 0 then (if c == '4' then 1 else 3)
      else if k.len == 1 then (if k.p42 == 1 && c == '2' then 2 else 3)
      else k.p42 }

def Tk.bad (k : Tk) : Bool := k.len == 10 && k.p42 == 2

def digits : List Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']
def digits1 : List Char := ['1', '2', '3', '4', '5', '6', '7', '8', '9']

/-- One closure round: add the successors of every element. -/
def closeStep {α : Type} [DecidableEq α] (succ : α → List α) (l : List α) : List α :=
  l.foldl (fun acc x => (succ x).foldl (fun acc y => if acc.contains y then acc else acc ++ [y]) acc) l

def closureW {α : Type} [DecidableEq α] (succ : α → List α) : Nat → List α → List α → List α
  | 0, done, _ => done
  | _ + 1, done, [] => done
  | n + 1, done, x :: todo =>
    let ys := (succ x).foldl (fun acc y => if done.contains y || acc.contains y then acc else acc ++ [y]) []
    closureW succ n (done ++ ys) (todo ++ ys)

@[irreducible] def closure {α : Type} [DecidableEq α] (succ : α → List α) (fuel : Nat) (init : List α) : List α :=
  closureW succ fuel init init

def Closed {α : Type} [DecidableEq α] (succ : α → List α) (l : List α) : Bool :=
  l.all fun x => (succ x).all fun y => l.contains y

theorem closed_mem {α : Type} [DecidableEq α] {succ : α → List α} {l : List α}
    (h : Closed succ l = true) {x y : α} (hx : x ∈ l) (hy : y ∈ succ x) : y ∈ l := by
  simp only [Closed, List.all_eq_true, List.contains_iff_mem] at h
  exact h x hx y hy

/-! ## Reading strings -/

theorem advT_append (rs : List Regex) : ∀ (xs ys : List Char) st q,
    advT rs st q (xs ++ ys) = advT rs (st && xs.isEmpty) (advT rs st q xs) ys := by
  intro xs
  induction xs with
  | nil => intro ys st q; simp [advT]
  | cons c xs ih => intro ys st q; simp only [List.cons_append, advT, ih]; simp

theorem zipWith_zipWith_same {α β γ δ : Type} (f : α → γ → δ) (g : α → β → γ) :
    ∀ (rs : List α) (q : List β), List.zipWith f rs (List.zipWith g rs q) =
      List.zipWith (fun r qi => f r (g r qi)) rs q := by
  intro rs
  induction rs with
  | nil => intro q; simp
  | cons r rs ih => intro q; cases q <;> simp [ih]

theorem runQ_found (r : Regex) : ∀ (cs : List Char) st (q : Q), q.1 = true → runQ r st q cs = true := by
  intro cs
  induction cs with
  | nil => intro st q h; simp [runQ, finalQ, h]
  | cons c cs ih => intro st q h; simp only [runQ]; exact ih _ _ (by simp [stepQ, h])

theorem runQ_nrm (r : Regex) (cs : List Char) (st : Bool) (q : Q) : runQ r st (nrm q) cs = runQ r st q cs := by
  unfold nrm
  split
  · rename_i h; rw [runQ_found r cs st _ rfl, runQ_found r cs st q h]
  · rfl

theorem finalT_advT (rs : List Regex) : ∀ (cs : List Char) st (q : T),
    finalT rs (st && cs.isEmpty) (advT rs st q cs) = List.zipWith (fun r qi => runQ r st qi cs) rs q := by
  intro cs
  induction cs with
  | nil => intro st q; simp [advT, finalT, runQ]
  | cons c cs ih =>
    intro st q
    simp only [advT, runQ, List.isEmpty_cons, Bool.and_false]
    have := ih false (stepT rs st q c)
    simp only [Bool.false_and] at this
    rw [this, stepT, zipWith_zipWith_same]
    simp only [runQ_nrm]

/-! ## Digits -/

theorem toDigits_cases (n : Nat) (hn : 0 < n) :
    (n < 10 ∧ (toString n).toList = [n.digitChar]) ∨
    (10 ≤ n ∧ (toString n).toList = (toString (n / 10)).toList ++ [(n % 10).digitChar]) := by
  have h := Nat.toDigits_eq_if (b := 10) (n := n) (by omega)
  have e : ∀ m : Nat, (toString m).toList = Nat.toDigits 10 m := fun m => by
    rw [Nat.toString_eq_ofList_toDigits]; simp
  rw [e, e]
  split at h
  · exact Or.inl ⟨by omega, h⟩
  · exact Or.inr ⟨by omega, h⟩

theorem digitChar_mem (k : Nat) (hk : k < 10) : k.digitChar ∈ digits := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega)
    with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem digitChar_mem1 (k : Nat) (hk : k < 10) (hk0 : 0 < k) : k.digitChar ∈ digits1 := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by omega)
    with h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem toString_ok (n : Nat) : ∀ c ∈ (toString n).toList, c ∈ digits := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    by_cases hn : n = 0
    · subst hn; simp at hc; subst hc; decide
    · rcases toDigits_cases n (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at hc; simp at hc; subst hc; exact digitChar_mem n h1
      · rw [h2] at hc
        rcases List.mem_append.mp hc with hc | hc
        · exact ih (n / 10) (by omega) c hc
        · simp at hc; subst hc; exact digitChar_mem _ (by omega)

theorem toString_ne_nil (n : Nat) : (toString n).toList ≠ [] := by
  have : (toString n).toList = Nat.toDigits 10 n := by rw [Nat.toString_eq_ofList_toDigits]; simp
  rw [this]; exact Nat.toDigits_ne_nil

def tkRun (cs : List Char) : Tk := cs.foldl Tk.step { len := 0, p42 := 0 }

/-- The digits of a number, read as a decimal: at most the number. -/
def decVal (cs : List Char) : Nat := cs.foldl (fun v c => 10 * v + (c.toNat - '0'.toNat)) 0

theorem decVal_toString (n : Nat) : decVal (toString n).toList = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn; decide
    · rcases toDigits_cases n (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2]
        rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 by omega)
          with h | h | h | h | h | h | h | h | h <;> subst h <;> decide
      · rw [h2, decVal, List.foldl_append, ← decVal, ih (n / 10) (by omega)]
        simp only [List.foldl_cons, List.foldl_nil]
        have hd : ((n % 10).digitChar.toNat - '0'.toNat) = n % 10 := by
          have : n % 10 < 10 := Nat.mod_lt _ (by omega)
          rcases (show n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨
            n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 by omega)
            with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
        rw [hd]; omega

theorem decVal_append (xs ys : List Char) :
    decVal (xs ++ ys) = ys.foldl (fun v c => 10 * v + (c.toNat - '0'.toNat)) (decVal xs) := by
  simp [decVal, List.foldl_append]

theorem foldl_dec_ge (ys : List Char) (v : Nat) :
    ys.foldl (fun v c => 10 * v + (c.toNat - '0'.toNat)) v ≥ v * 10 ^ ys.length := by
  induction ys generalizing v with
  | nil => simp
  | cons c ys ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (10 * v + (c.toNat - '0'.toNat))
    have h2 : (10 * v + (c.toNat - '0'.toNat)) * 10 ^ ys.length ≥ v * 10 ^ (ys.length + 1) := by
      rw [Nat.pow_succ]
      have : (10 * v + (c.toNat - '0'.toNat)) ≥ 10 * v := by omega
      calc (10 * v + (c.toNat - '0'.toNat)) * 10 ^ ys.length ≥ (10 * v) * 10 ^ ys.length :=
            Nat.mul_le_mul_right _ this
        _ = v * (10 ^ ys.length * 10) := by rw [Nat.mul_comm 10 v, Nat.mul_assoc, Nat.mul_comm 10]
    omega

theorem tkRun_bad (cs : List Char) (h : (tkRun cs).bad = true) : decVal cs ≥ 4200000000 := by
  -- The tracker is bad only for ten characters beginning with `4`, `2`.
  match cs, h with
  | c1 :: c2 :: rest, h =>
    have hlen : ∀ (l : List Char) (k : Tk), k.len ≤ 11 → (l.foldl Tk.step k).len = min (k.len + l.length) 11 := by
      intro l
      induction l with
      | nil => intro k hk; simp; omega
      | cons c l ih =>
        intro k hk
        simp only [List.foldl_cons, List.length_cons]
        rw [ih _ (by simp only [Tk.step]; omega)]
        simp only [Tk.step]; omega
    have hp : ∀ (l : List Char) (k : Tk), 2 ≤ k.len → (l.foldl Tk.step k).p42 = k.p42 := by
      intro l
      induction l with
      | nil => intro k _; rfl
      | cons c l ih =>
        intro k hk
        simp only [List.foldl_cons]
        rw [ih _ (by simp only [Tk.step]; omega)]
        simp only [Tk.step]
        have h1 : (k.len == 0) = false := by simp; omega
        have h2 : (k.len == 1) = false := by simp; omega
        simp [h1, h2]
    simp only [tkRun, List.foldl_cons, Tk.bad, Bool.and_eq_true, beq_iff_eq] at h
    rw [hlen _ _ (by simp [Tk.step])] at h
    rw [hp _ _ (by simp [Tk.step])] at h
    obtain ⟨hl, hq⟩ := h
    simp only [Tk.step] at hl hq
    have hrest : rest.length = 8 := by simp at hl; omega
    have hc1 : c1 = '4' := by
      by_cases e : c1 = '4'
      · exact e
      · simp [e] at hq
    have hc2 : c2 = '2' := by
      by_cases e : c2 = '2'
      · exact e
      · subst hc1; simp [e] at hq
    subst hc1; subst hc2
    show decVal (['4', '2'] ++ rest) ≥ 4200000000
    rw [decVal_append]
    have := foldl_dec_ge rest (decVal ['4', '2'])
    rw [hrest] at this
    have h42 : decVal ['4', '2'] = 42 := by decide
    rw [h42] at this ⊢
    omega

/-! ## Rendered AS paths -/

def pathChars (P : List Nat) : List Char := (AsPath.render ((P.map AsSet.single).toArray)).toList

theorem toString_single (a : Nat) : (toString (AsSet.single a)).toList = (toString a).toList := by
  show (AsSet.toString (AsSet.single a)).toList = _
  simp [AsSet.toString, AsSet.single]

theorem pathChars_one (a : Nat) : pathChars [a] = (toString a).toList := by
  simp [pathChars, AsPath.render, toString_single]

theorem pathChars_cons2 (a b : Nat) (P : List Nat) :
    pathChars (a :: b :: P) = (toString a).toList ++ ' ' :: pathChars (b :: P) := by
  simp [pathChars, AsPath.render, toString_single]

def stringN (N : List Nat) : List Char := N.flatMap fun a => (toString a).toList ++ [' ']

def stringW (asns : List Nat) : List Char := asns.flatMap fun b => ' ' :: (toString b).toList

theorem pathChars_W (a : Nat) (asns : List Nat) : pathChars (a :: asns) = (toString a).toList ++ stringW asns := by
  induction asns generalizing a with
  | nil => simp [pathChars_one, stringW]
  | cons b asns ih => rw [pathChars_cons2, ih]; simp [stringW]

theorem pathChars_NW (N : List Nat) (a : Nat) (asns : List Nat) :
    pathChars (N ++ a :: asns) = stringN N ++ pathChars (a :: asns) := by
  induction N with
  | nil => simp [stringN]
  | cons x N ih =>
    cases N with
    | nil => simp only [List.nil_append, List.cons_append]; rw [pathChars_cons2]; simp [stringN]
    | cons y N =>
      simp only [List.cons_append] at ih ⊢
      rw [pathChars_cons2, ih]; simp [stringN]

theorem pathChars_ok (P : List Nat) : ∀ c ∈ pathChars P, okChar c = true := by
  have hd : ∀ c ∈ digits, okChar c = true := by decide
  match P with
  | [] => simp [pathChars, AsPath.render]
  | a :: asns =>
    rw [pathChars_W]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hd c (toString_ok a c hc)
    · simp only [stringW, List.mem_flatMap, List.mem_cons] at hc
      obtain ⟨b, _, rfl | hc⟩ := hc
      · decide
      · exact hd c (toString_ok b c hc)

/-! ## The exploration -/

section
variable (rs rsW : List Regex) (nets : List Nat)

def succN (x : T × Bool) : List (T × Bool) :=
  nets.map fun a => (advT rs x.2 x.1 ((toString a).toList ++ [' ']), false)

def SN : List (T × Bool) := closure (succN rs nets) 1000000 [(initT rs, true)]

def tokSucc (x : T × T × Tk) : List (T × T × Tk) :=
  (if x.2.2.len == 0 then digits1 else digits).map fun c =>
    (stepT rs false x.1 c, stepT rsW false x.2.1 c, x.2.2.step c)

def tokStart (q w : T) : T × T × Tk := (advT rs false q [' '], advT rsW false w [' '], { len := 0, p42 := 0 })

def tokCl (q w : T) : List (T × T × Tk) := closure (tokSucc rs rsW) 1000000 [tokStart rs rsW q w]

def tokOut (l : List (T × T × Tk)) : List (T × T) :=
  (l.filter fun x => x.2.2.len ≥ 1 && !x.2.2.bad).map fun x => (x.1, x.2.1)

def W0of (sn : List (T × Bool)) : List (T × T) :=
  sn.map fun x => (advT rs x.2 x.1 "64500".toList, advT rsW true (initT rsW) "64500".toList)

def WS (sn : List (T × Bool)) : List (T × T) :=
  closure (fun x => tokOut (tokCl rs rsW x.1 x.2)) 1000000 (W0of rs rsW sn)

def check (P : List Bool → List Bool → Bool) : Bool :=
  let sn := SN rs nets
  let ws := WS rs rsW sn
  sn.contains (initT rs, true) && Closed (succN rs nets) sn &&
  (W0of rs rsW sn).all (ws.contains ·) &&
  ws.all fun x =>
    let tc := tokCl rs rsW x.1 x.2
    tc.contains (tokStart rs rsW x.1 x.2) && Closed (tokSucc rs rsW) tc &&
    (tokOut tc).all (ws.contains ·) && P (finalT rs false x.1) (finalT rsW false x.2)

theorem tok_mem (tc : List (T × T × Tk)) (q w : T) (hst : tokStart rs rsW q w ∈ tc)
    (hcl : Closed (tokSucc rs rsW) tc = true) (b : Nat) (hb : 0 < b) :
    ((tokStart rs rsW q w).1 |> fun q0 => advT rs false q0 (toString b).toList,
      advT rsW false (tokStart rs rsW q w).2.1 (toString b).toList,
      tkRun (toString b).toList) ∈ tc := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    rcases toDigits_cases b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      refine closed_mem hcl hst ?_
      simp only [tokSucc, tokStart, tkRun, advT, List.foldl_cons, List.foldl_nil]
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_map]
      exact ⟨_, digitChar_mem1 b h1 hb, rfl⟩
    · rw [h2]
      have ih' := ih (b / 10) (by omega) (by omega)
      refine closed_mem hcl ih' ?_
      have hlen : (tkRun (toString (b / 10)).toList).len ≠ 0 := by
        have hne := toString_ne_nil (b / 10)
        generalize (toString (b / 10)).toList = l at hne ⊢
        obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
        have : ∀ (l : List Char) (k : Tk), k.len ≠ 0 → (l.foldl Tk.step k).len ≠ 0 := by
          intro l; induction l with
          | nil => intro k hk; exact hk
          | cons d l ih2 => intro k _; exact ih2 _ (by simp [Tk.step])
        exact this l _ (by simp [Tk.step])
      simp only [tokSucc, beq_iff_eq, hlen, ↓reduceIte, List.mem_map]
      refine ⟨(b % 10).digitChar, digitChar_mem (b % 10) (Nat.mod_lt _ (by omega)), ?_⟩
      simp only [advT_append, Bool.false_and, advT, tkRun, List.foldl_append, List.foldl_cons,
        List.foldl_nil]

theorem check_sound (P : List Bool → List Bool → Bool) (h : check rs rsW nets P = true)
    (N : List Nat) (hN : ∀ a ∈ N, a ∈ nets) (asns : List Nat) (hasns : ∀ b ∈ asns, 0 < b ∧ b < 4200000000) :
    P (finalT rs false (advT rs true (initT rs) (pathChars (N ++ 64500 :: asns))))
      (finalT rsW false (advT rsW true (initT rsW) (pathChars (64500 :: asns)))) = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hinit, hsn⟩, hw0⟩, hws⟩ := h
  -- After the network ASes.
  have hN' : ∀ x ∈ SN rs nets, ∀ N : List Nat, (∀ a ∈ N, a ∈ nets) →
      (advT rs x.2 x.1 (stringN N), x.2 && N.isEmpty) ∈ SN rs nets := by
    intro x hx N hN
    induction N generalizing x with
    | nil => simpa [stringN, advT] using hx
    | cons a N ih =>
      have hstep : (advT rs x.2 x.1 ((toString a).toList ++ [' ']), false) ∈ SN rs nets :=
        closed_mem hsn hx (List.mem_map.mpr ⟨a, hN a (List.mem_cons_self ..), rfl⟩)
      have := ih _ hstep (fun b hb => hN b (List.mem_cons_of_mem _ hb))
      have e : stringN (a :: N) = ((toString a).toList ++ [' ']) ++ stringN N := by
        simp only [stringN, List.flatMap_cons]
      have e2 : ((toString a).toList ++ [' ']).isEmpty = false := by simp
      rw [e, advT_append, e2]
      simp only [Bool.and_false, Bool.false_and, List.isEmpty_cons] at this ⊢
      exact this
  have hsnN := hN' _ hinit N hN
  -- The first AS of the WAN part.
  have hw : ∀ x ∈ WS rs rsW (SN rs nets), ∀ asns : List Nat, (∀ b ∈ asns, 0 < b ∧ b < 4200000000) →
      (advT rs false x.1 (stringW asns), advT rsW false x.2 (stringW asns)) ∈ WS rs rsW (SN rs nets) := by
    intro x hx asns hasns
    induction asns generalizing x with
    | nil => simpa [stringW, advT] using hx
    | cons b asns ih =>
      obtain ⟨⟨⟨hst, hcl⟩, hout⟩, _⟩ := hws x hx
      have hb := hasns b (List.mem_cons_self ..)
      have hmem := tok_mem rs rsW _ x.1 x.2 hst hcl b hb.1
      have hnext : (advT rs false x.1 (' ' :: (toString b).toList),
          advT rsW false x.2 (' ' :: (toString b).toList)) ∈ WS rs rsW (SN rs nets) := by
        apply hout
        simp only [tokOut, List.mem_map, List.mem_filter]
        refine ⟨_, ⟨hmem, ?_⟩, ?_⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
          constructor
          · have hne := toString_ne_nil b
            generalize (toString b).toList = l at hne ⊢
            obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
            have : ∀ (l : List Char) (k : Tk), k.len ≥ 1 → (l.foldl Tk.step k).len ≥ 1 := by
              intro l; induction l with
              | nil => intro k hk; exact hk
              | cons d l ih2 => intro k _; exact ih2 _ (by simp [Tk.step]; omega)
            exact this l _ (by simp [Tk.step])
          · cases hbad : (tkRun (toString b).toList).bad
            · rfl
            · have := tkRun_bad _ hbad
              rw [decVal_toString] at this
              omega
        · simp [tokStart, advT]
      have := ih _ hnext (fun c hc => hasns c (List.mem_cons_of_mem _ hc))
      simp only [stringW, List.flatMap_cons] at this ⊢
      rw [advT_append, advT_append]
      simpa [advT] using this
  have h0 : (advT rs (N.isEmpty) (advT rs true (initT rs) (stringN N)) "64500".toList,
      advT rsW true (initT rsW) "64500".toList) ∈ WS rs rsW (SN rs nets) := by
    apply hw0
    have hsnN' : (advT rs true (initT rs) (stringN N), N.isEmpty) ∈ SN rs nets := by simpa using hsnN
    exact List.mem_map.mpr ⟨(advT rs true (initT rs) (stringN N), N.isEmpty), hsnN', rfl⟩
  have hfin := hw _ h0 asns hasns
  have := (hws _ hfin).2
  rw [pathChars_NW, pathChars_W, advT_append, advT_append, advT_append]
  have e1 : (toString (64500 : Nat)).toList = "64500".toList := by native_decide
  rw [e1]
  have e2 : (true && (stringN N).isEmpty) = N.isEmpty := by
    cases N with
    | nil => rfl
    | cons a N => simp [stringN, toString_ne_nil]
  simp only [e2] at this ⊢
  simpa using this

end

end Company.Rx
