import experiments.fattree.runs.trial.Matcher

/-!
# Comparing two regexes on all rendered AS paths, by computation

The rendered AS paths `N ++ 64500 :: asns`, with `N` ASes of the network (ten digits beginning with
`42`) and `asns` positive, form a regular language (`dstep`). `check R1 R2 V` checks that `V` is a
set of states of the product of that automaton with the matchers of `R1` (on the whole path) and of
`R2` (from `64500` on) that contains the start, is closed, and agrees at the ends:
`find_eq_of_check` then gives `R1.find (render (N ++ 64500 :: asns)) = R2.find (render (64500 :: asns))`.
-/

namespace Company.Regions.K4.Trial

open LeanBatfish

def isDig (c : Char) : Bool := c.isDigit

/-- The automaton of rendered paths. 0: start; 1: after a network AS and its space; 2..11: in a
network AS (`q - 1` digits read); 12..16: in `64500`; 17: after a space of the tail; 18: in a
token of the tail. -/
def dstep (q : Nat) (c : Char) : Option Nat :=
  if q ≤ 1 then (if c = '4' then some 2 else if c = '6' then some 12 else none)
  else if q = 2 then (if c = '2' then some 3 else none)
  else if q ≤ 10 then (if isDig c then some (q + 1) else none)
  else if q = 11 then (if c = ' ' then some 1 else none)
  else if q = 12 then (if c = '4' then some 13 else none)
  else if q = 13 then (if c = '5' then some 14 else none)
  else if q = 14 then (if c = '0' then some 15 else none)
  else if q = 15 then (if c = '0' then some 16 else none)
  else if q = 16 then (if c = ' ' then some 17 else none)
  else if q = 17 then (if c = '4' then some 19 else if isDig c && c != '0' then some 18 else none)
  else if q = 18 then (if isDig c then some 18 else if c = ' ' then some 17 else none)
  else if q = 19 then (if c = '2' then some 20 else if isDig c then some 18 else if c = ' ' then some 17 else none)
  else if q ≤ 27 then (if isDig c then some (q + 1) else if c = ' ' then some 17 else none)
  else if q = 28 then (if isDig c then some 18 else none)
  else none

abbrev JS := Nat × MS × Option MS

def m0 : MS := ⟨false, []⟩

def jstep (R1 R2 : Regex) (st : JS) (c : Char) : Option JS :=
  match dstep st.1 c with
  | none => none
  | some q' => some (q', mstep R1 st.2.1 c (st.1 == 0),
      if q' == 12 then some (mstep R2 m0 c true) else st.2.2.map (fun m => mstep R2 m c false))

def jinit : JS := (0, m0, none)

def accepting (q : Nat) : Bool := q == 16 || q == 18 || q == 19 || (20 ≤ q && q ≤ 27)

/-- The checked conditions on `V`. -/
def check (imp : Bool) (R1 R2 : Regex) (V : List JS) : Bool :=
  Simple R1 && Simple R2 && V.contains jinit &&
  V.all (fun st => pathChars.all fun c => match jstep R1 R2 st c with
    | none => true
    | some st' => V.contains st') &&
  V.all (fun st => !accepting st.1 || match st.2.2 with
    | some m2 => if imp then !mfinal R1 st.2.1 false || mfinal R2 m2 false
        else mfinal R1 st.2.1 false == mfinal R2 m2 false
    | none => false)

/-- Breadth-first search for `V` (not trusted). -/
def explore (R1 R2 : Regex) : Nat → List JS → List JS → List JS
  | 0, _, seen => seen
  | fuel + 1, todo, seen =>
    let next := todo.flatMap fun st => pathChars.filterMap fun c => jstep R1 R2 st c
    let new := next.foldl (fun acc st => if acc.contains st || seen.contains st then acc else acc ++ [st]) []
    if new.isEmpty then seen else explore R1 R2 fuel new (seen ++ new)

def checkRegexes (imp : Bool) (R1 R2 : Regex) : Bool := check imp R1 R2 (explore R1 R2 200 [jinit] [jinit])

/-! ## Soundness of the check -/

def jrun (R1 R2 : Regex) : JS → List Char → Option JS
  | st, [] => some st
  | st, c :: w => match jstep R1 R2 st c with
    | none => none
    | some st' => jrun R1 R2 st' w

theorem jrun_append (R1 R2 : Regex) : ∀ (u v : List Char) (st : JS),
    jrun R1 R2 st (u ++ v) = (jrun R1 R2 st u).bind (fun st' => jrun R1 R2 st' v)
  | [], v, st => rfl
  | c :: u, v, st => by
    simp only [List.cons_append, jrun]
    split
    · rfl
    · exact jrun_append R1 R2 u v _

theorem mrun_append (R : Regex) : ∀ (u v : List Char) (m : MS) (f : Bool), u ≠ [] →
    mrun R m (u ++ v) f = mrun R (mrun R m u f) v false
  | [], _, _, _, h => absurd rfl h
  | [c], v, m, f, _ => rfl
  | c :: d :: u, v, m, f, _ => by
    simp only [List.cons_append, mrun]
    exact mrun_append R (d :: u) v _ false (by simp)

theorem mrun_snoc (R : Regex) (c : Char) : ∀ (u : List Char) (m : MS) (f : Bool),
    mrun R m (u ++ [c]) f = mstep R (mrun R m u f) c (if u = [] then f else false)
  | [], m, f => rfl
  | d :: u, m, f => by
    simp only [List.cons_append, mrun, reduceCtorEq, ↓reduceIte]
    rw [mrun_snoc R c u]
    cases u <;> simp

theorem check_closed {imp : Bool} {R1 R2 : Regex} {V : List JS} (hV : check imp R1 R2 V = true) :
    ∀ (w : List Char) (st st' : JS), st ∈ V → (∀ c ∈ w, c ∈ pathChars) → jrun R1 R2 st w = some st' →
      st' ∈ V
  | [], st, st', hst, _, h => by simp only [jrun, Option.some.injEq] at h; subst h; exact hst
  | c :: w, st, st', hst, hw, h => by
    simp only [jrun] at h
    split at h
    · cases h
    · rename_i st1 h1
      have hV' := hV
      simp only [check, Bool.and_eq_true, List.all_eq_true] at hV'
      have := hV'.1.2 st hst c (hw c (List.mem_cons_self ..))
      rw [h1] at this
      exact check_closed hV w st1 st' (List.contains_iff_mem.mp this) (fun d hd => hw d (List.mem_cons_of_mem _ hd)) h

theorem isDig_mem {c : Char} (h : isDig c = true) : c ∈ pathChars := by
  simp [isDig, Char.isDigit, UInt32.le_iff_toNat_le] at h
  have : c.toNat = c.val.toNat := rfl
  have h1 : 48 ≤ c.toNat := by omega
  have h2 : c.toNat ≤ 57 := by omega
  have : c = Char.ofNat c.toNat := (Char.ofNat_toNat c).symm
  have hc : c.toNat = 48 ∨ c.toNat = 49 ∨ c.toNat = 50 ∨ c.toNat = 51 ∨ c.toNat = 52 ∨ c.toNat = 53 ∨
      c.toNat = 54 ∨ c.toNat = 55 ∨ c.toNat = 56 ∨ c.toNat = 57 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h <;> rw [this, h] <;> decide

/-- Digits of a network AS, in state `q`. -/
theorem jrun_netDigits (R1 R2 : Regex) : ∀ (ds : List Char) (q : Nat) (m1 : MS), 3 ≤ q → q + ds.length ≤ 11 →
    (∀ d ∈ ds, isDig d = true) → jrun R1 R2 (q, m1, none) ds = some (q + ds.length, mrun R1 m1 ds false, none)
  | [], q, m1, _, _, _ => by simp [jrun, mrun]
  | d :: ds, q, m1, h3, hl, hd => by
    simp only [List.length_cons] at hl
    have hq0 : (q == 0) = false := by simp; omega
    have : jstep R1 R2 (q, m1, none) d = some (q + 1, mstep R1 m1 d false, none) := by
      have hd' := hd d (List.mem_cons_self ..)
      simp only [jstep, dstep]
      have e1 : ¬ q ≤ 1 := by omega
      have e2 : ¬ q = 2 := by omega
      have e3 : q ≤ 10 := by omega
      simp only [e1, e2, e3, hd', ↓reduceIte, hq0]
      have : (q + 1 == 12) = false := by simp; omega
      simp [this]
    simp only [jrun, this, mrun]
    rw [jrun_netDigits R1 R2 ds (q + 1) _ (by omega) (by omega) (fun d' h => hd d' (List.mem_cons_of_mem _ h))]
    simp only [List.length_cons, Option.some.injEq, Prod.mk.injEq, and_true, true_and]
    omega

/-- A network AS, written `42` and eight digits, as an AS of the path. -/
def NetTok (a : Nat) : Prop := ∃ ds : List Char, (toString a).toList = '4' :: '2' :: ds ∧ ds.length = 8 ∧ ∀ d ∈ ds, isDig d = true

def nchars (N : List Nat) : List Char := N.flatMap fun a => (toString a).toList ++ [' ']

theorem jrun_net (R1 R2 : Regex) : ∀ (N : List Nat) (q : Nat) (m1 : MS), q ≤ 1 → (∀ a ∈ N, NetTok a) →
    ∃ q', q' ≤ 1 ∧ (q' = 0 → q = 0 ∧ N = []) ∧
      jrun R1 R2 (q, m1, none) (nchars N) = some (q', mrun R1 m1 (nchars N) (q == 0), none)
  | [], q, m1, hq, _ => ⟨q, hq, fun h => ⟨h, rfl⟩, by simp [nchars, jrun, mrun]⟩
  | a :: N, q, m1, hq, hN => by
    obtain ⟨ds, hds, hl, hd⟩ := hN a (List.mem_cons_self ..)
    have hrun : jrun R1 R2 (q, m1, none) ((toString a).toList ++ [' ']) =
        some (1, mrun R1 m1 ((toString a).toList ++ [' ']) (q == 0), none) := by
      rw [hds]
      simp only [List.cons_append, jrun]
      have h4 : jstep R1 R2 (q, m1, none) '4' = some (2, mstep R1 m1 '4' (q == 0), none) := by
        simp [jstep, dstep, hq]
      rw [h4]
      simp only []
      have h2 : jstep R1 R2 (2, mstep R1 m1 '4' (q == 0), none) '2' =
          some (3, mstep R1 (mstep R1 m1 '4' (q == 0)) '2' false, none) := by
        simp [jstep, dstep]
      rw [h2]
      simp only []
      rw [jrun_append, jrun_netDigits R1 R2 ds 3 _ (Nat.le_refl _) (by omega) hd]
      simp only [Option.bind_some, hl]
      have hsp : jrun R1 R2 (11, mrun R1 (mstep R1 (mstep R1 m1 '4' (q == 0)) '2' false) ds false, none) [' '] =
          some (1, mstep R1 (mrun R1 (mstep R1 (mstep R1 m1 '4' (q == 0)) '2' false) ds false) ' ' false, none) := by
        simp [jrun, jstep, dstep]
      rw [show 3 + 8 = 11 from rfl, hsp]
      simp only [mrun, Option.some.injEq, Prod.mk.injEq, and_true, true_and, mrun_snoc]
      cases ds with
      | nil => simp at hl
      | cons _ _ => simp
    have hnc : nchars (a :: N) = ((toString a).toList ++ [' ']) ++ nchars N := by simp [nchars]
    rw [hnc, jrun_append, hrun]
    simp only [Option.bind_some]
    obtain ⟨q', hq', h0, hr'⟩ := jrun_net R1 R2 N 1 _ (Nat.le_refl _) (fun b hb => hN b (List.mem_cons_of_mem _ hb))
    refine ⟨q', hq', fun h => absurd (h0 h).1 (by decide), ?_⟩
    rw [hr', mrun_append R1 ((toString a).toList ++ [' ']) (nchars N) _ _ (by simp),
      mrun_append R1 (toString a).toList [' '] _ _ (by simp [hds])]
    rfl

theorem digits_head : ∀ n, 0 < n → ∃ d ds, Nat.toDigits 10 n = d :: ds ∧ d ≠ '0' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i h
      refine ⟨_, [], rfl, ?_⟩
      have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
      rcases this with h | h | h | h | h | h | h | h | h <;> subst h <;> decide
    · rename_i h
      obtain ⟨d, ds, h1, h2⟩ := ih (n / 10) (by omega) (by omega)
      exact ⟨d, ds ++ _, by rw [h1]; rfl, h2⟩

theorem toString_chars (n : Nat) (hn : 0 < n) :
    ∃ d ds, (toString n).toList = d :: ds ∧ isDig d = true ∧ d ≠ '0' ∧ ∀ x ∈ ds, isDig x = true := by
  have e : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr
  obtain ⟨d, ds, h1, h2⟩ := digits_head n hn
  refine ⟨d, ds, by rw [e, h1], ?_, h2, fun x hx => ?_⟩
  · exact Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (by rw [h1]; exact List.mem_cons_self ..)
  · exact Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (by rw [h1]; exact List.mem_cons_of_mem _ hx)

theorem jrun_64500 (R1 R2 : Regex) (q : Nat) (m1 : MS) (hq : q ≤ 1) :
    jrun R1 R2 (q, m1, none) ['6', '4', '5', '0', '0'] =
      some (16, mrun R1 m1 ['6', '4', '5', '0', '0'] (q == 0), some (mrun R2 m0 ['6', '4', '5', '0', '0'] true)) := by
  simp [jrun, jstep, dstep, hq, mrun]

/-- Digits of a token of the tail, in state 18. -/
theorem jrun_tailDigits (R1 R2 : Regex) : ∀ (ds : List Char) (m1 m2 : MS), (∀ d ∈ ds, isDig d = true) →
    jrun R1 R2 (18, m1, some m2) ds = some (18, mrun R1 m1 ds false, some (mrun R2 m2 ds false))
  | [], m1, m2, _ => by simp [jrun, mrun]
  | d :: ds, m1, m2, hd => by
    have hd' := hd d (List.mem_cons_self ..)
    have : jstep R1 R2 (18, m1, some m2) d = some (18, mstep R1 m1 d false, some (mstep R2 m2 d false)) := by
      simp [jstep, dstep, hd']
    simp only [jrun, this, mrun]
    exact jrun_tailDigits R1 R2 ds _ _ (fun x hx => hd x (List.mem_cons_of_mem _ hx))

def tchars (asns : List Nat) : List Char := asns.flatMap fun a => ' ' :: (toString a).toList

theorem foldl_ge : ∀ (ds : List Char) (init : Nat),
    init * 10 ^ ds.length ≤ ds.foldl (fun sofar c => 10 * sofar + (c.toNat - '0'.toNat)) init
  | [], init => by simp
  | d :: ds, init => by
    simp only [List.foldl_cons, List.length_cons]
    have := foldl_ge ds (10 * init + (d.toNat - '0'.toNat))
    have h2 : init * 10 ^ (ds.length + 1) ≤ (10 * init + (d.toNat - '0'.toNat)) * 10 ^ ds.length := by
      rw [Nat.pow_succ]
      have : init * (10 ^ ds.length * 10) = (10 * init) * 10 ^ ds.length := by
        rw [Nat.mul_comm (10 ^ ds.length) 10, ← Nat.mul_assoc, Nat.mul_comm init 10]
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    omega

theorem not42 (a : Nat) (ha : a < 4200000000) (ds : List Char) (hds : (toString a).toList = '4' :: '2' :: ds)
    (hl : ds.length = 8) : False := by
  have e : (toString a).toList = Nat.toDigits 10 a := Nat.toList_repr
  have h := Nat.ofDigitChars_toDigits (n := a) (b := 10) (by decide) (by decide)
  rw [← e, hds, Nat.ofDigitChars_eq_foldl] at h
  simp only [List.foldl_cons] at h
  have := foldl_ge ds (10 * (10 * 0 + ('4'.toNat - '0'.toNat)) + ('2'.toNat - '0'.toNat))
  rw [hl] at this
  have h42 : (10 * (10 * 0 + ('4'.toNat - '0'.toNat)) + ('2'.toNat - '0'.toNat)) = 42 := by decide
  rw [h42] at this h
  omega

theorem jrun_42 (R1 R2 : Regex) : ∀ (ds : List Char) (q : Nat) (m1 m2 : MS), 20 ≤ q → q + ds.length ≤ 28 →
    (∀ d ∈ ds, isDig d = true) →
    jrun R1 R2 (q, m1, some m2) ds = some (q + ds.length, mrun R1 m1 ds false, some (mrun R2 m2 ds false))
  | [], q, m1, m2, _, _, _ => by simp [jrun, mrun]
  | d :: ds, q, m1, m2, h1, hl, hd => by
    simp only [List.length_cons] at hl
    have hd' := hd d (List.mem_cons_self ..)
    have : jstep R1 R2 (q, m1, some m2) d = some (q + 1, mstep R1 m1 d false, some (mstep R2 m2 d false)) := by
      simp only [jstep, dstep]
      have e1 : ¬ q ≤ 1 := by omega
      have e2 : ¬ q = 2 := by omega
      have e3 : ¬ q ≤ 10 := by omega
      have e4 : ¬ q = 11 := by omega
      have e5 : ¬ q = 12 := by omega
      have e6 : ¬ q = 13 := by omega
      have e7 : ¬ q = 14 := by omega
      have e8 : ¬ q = 15 := by omega
      have e9 : ¬ q = 16 := by omega
      have e10 : ¬ q = 17 := by omega
      have e11 : ¬ q = 18 := by omega
      have e12 : ¬ q = 19 := by omega
      have e13 : q ≤ 27 := by omega
      have hq0 : (q == 0) = false := by simp; omega
      have hq12 : (q + 1 == 12) = false := by simp; omega
      simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, hd', hq0, hq12]
    simp only [jrun, this, mrun]
    rw [jrun_42 R1 R2 ds (q + 1) _ _ (by omega) (by omega) (fun x hx => hd x (List.mem_cons_of_mem _ hx))]
    simp only [List.length_cons, Option.some.injEq, Prod.mk.injEq, and_true]
    omega

theorem jstep_digit18 (R1 R2 : Regex) (q : Nat) (m1 m2 : MS) (d : Char) (hd : isDig d = true)
    (hq : q = 17 ∧ d ≠ '4' ∧ d ≠ '0' ∨ q = 19 ∧ d ≠ '2' ∨ q = 28) :
    jstep R1 R2 (q, m1, some m2) d = some (18, mstep R1 m1 d false, some (mstep R2 m2 d false)) := by
  rcases hq with ⟨rfl, h4, h0⟩ | ⟨rfl, h2⟩ | rfl
  · have : (d != '0') = true := by simpa using h0
    simp [jstep, dstep, h4, hd, this]
  · simp [jstep, dstep, h2, hd]
  · simp [jstep, dstep, hd]

theorem jrun_token (R1 R2 : Regex) (a : Nat) (ha : 0 < a ∧ a < 4200000000) (m1 m2 : MS) :
    ∃ q', accepting q' = true ∧ jrun R1 R2 (17, m1, some m2) (toString a).toList =
      some (q', mrun R1 m1 (toString a).toList false, some (mrun R2 m2 (toString a).toList false)) := by
  obtain ⟨d, ds, hds, hd1, hd0, hds'⟩ := toString_chars a ha.1
  rw [hds]
  by_cases h4 : d = '4'
  · subst h4
    have h19 : jstep R1 R2 (17, m1, some m2) '4' = some (19, mstep R1 m1 '4' false, some (mstep R2 m2 '4' false)) := by
      simp [jstep, dstep]
    cases ds with
    | nil => exact ⟨19, rfl, by simp [jrun, h19, mrun]⟩
    | cons c ds' =>
      have hc := hds' c (List.mem_cons_self ..)
      have hds'' : ∀ x ∈ ds', isDig x = true := fun x hx => hds' x (List.mem_cons_of_mem _ hx)
      by_cases h2 : c = '2'
      · subst h2
        have h20 : jstep R1 R2 (19, mstep R1 m1 '4' false, some (mstep R2 m2 '4' false)) '2' =
            some (20, mstep R1 (mstep R1 m1 '4' false) '2' false, some (mstep R2 (mstep R2 m2 '4' false) '2' false)) := by
          simp [jstep, dstep]
        rcases Nat.lt_or_ge ds'.length 8 with hl | hl
        · refine ⟨20 + ds'.length, by simp [accepting]; omega, ?_⟩
          simp only [jrun, h19, h20]
          rw [jrun_42 R1 R2 ds' 20 _ _ (Nat.le_refl _) (by omega) hds'']
          rfl
        · rcases Nat.lt_or_eq_of_le hl with hl | hl
          · obtain ⟨first, rest, rfl, hf⟩ : ∃ first rest, ds' = first ++ rest ∧ first.length = 8 :=
              ⟨ds'.take 8, ds'.drop 8, by simp, by simp; omega⟩
            cases rest with
            | nil => simp at hl; omega
            | cons x rest =>
              have hx := hds'' x (by simp)
              have hfirst : ∀ y ∈ first, isDig y = true := fun y hy => hds'' y (by simp [hy])
              have hrest : ∀ y ∈ rest, isDig y = true := fun y hy => hds'' y (by simp [hy])
              refine ⟨18, rfl, ?_⟩
              simp only [jrun, h19, h20]
              rw [jrun_append, jrun_42 R1 R2 first 20 _ _ (Nat.le_refl _) (by omega) hfirst]
              simp only [Option.bind_some, hf]
              rw [show 20 + 8 = 28 from rfl]
              simp only [jrun, jstep_digit18 R1 R2 28 _ _ x hx (Or.inr (Or.inr rfl))]
              rw [jrun_tailDigits R1 R2 rest _ _ hrest]
              simp only [mrun, Option.some.injEq, Prod.mk.injEq, true_and]
              rw [mrun_append R1 first (x :: rest) _ _ (by intro h; simp [h] at hf),
                mrun_append R2 first (x :: rest) _ _ (by intro h; simp [h] at hf)]
              simp [mrun]
          · exact absurd (not42 a ha.2 ds' hds hl.symm) id
      · have h18 : jstep R1 R2 (19, mstep R1 m1 '4' false, some (mstep R2 m2 '4' false)) c =
            some (18, mstep R1 (mstep R1 m1 '4' false) c false, some (mstep R2 (mstep R2 m2 '4' false) c false)) :=
          jstep_digit18 R1 R2 19 _ _ c hc (Or.inr (Or.inl ⟨rfl, h2⟩))
        refine ⟨18, rfl, ?_⟩
        simp only [jrun, h19, h18]
        rw [jrun_tailDigits R1 R2 ds' _ _ hds'']
        rfl
  · have h18 := jstep_digit18 R1 R2 17 m1 m2 d hd1 (Or.inl ⟨rfl, h4, hd0⟩)
    refine ⟨18, rfl, ?_⟩
    simp only [jrun, h18]
    rw [jrun_tailDigits R1 R2 ds _ _ hds']
    rfl

theorem jstep_space (R1 R2 : Regex) (q : Nat) (m1 m2 : MS) (hq : accepting q = true) :
    jstep R1 R2 (q, m1, some m2) ' ' = some (17, mstep R1 m1 ' ' false, some (mstep R2 m2 ' ' false)) := by
  have hsp : isDig ' ' = false := by decide
  simp only [accepting, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hq
  have hq0 : (q == 0) = false := by simp; omega
  rcases hq with ((rfl | rfl) | rfl) | ⟨h1, h2⟩
  · simp [jstep, dstep, hsp]
  · simp [jstep, dstep, hsp]
  · simp [jstep, dstep, hsp]
  · have e1 : ¬ q ≤ 1 := by omega
    have e2 : ¬ q = 2 := by omega
    have e3 : ¬ q ≤ 10 := by omega
    have e4 : ¬ q = 11 := by omega
    have e5 : ¬ q = 12 := by omega
    have e6 : ¬ q = 13 := by omega
    have e7 : ¬ q = 14 := by omega
    have e8 : ¬ q = 15 := by omega
    have e9 : ¬ q = 16 := by omega
    have e10 : ¬ q = 17 := by omega
    have e11 : ¬ q = 18 := by omega
    have e12 : ¬ q = 19 := by omega
    simp [jstep, dstep, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, h2, hsp, hq0]

theorem jrun_tail (R1 R2 : Regex) : ∀ (asns : List Nat) (q : Nat) (m1 m2 : MS), accepting q = true →
    (∀ a ∈ asns, 0 < a ∧ a < 4200000000) → ∃ q', accepting q' = true ∧
      jrun R1 R2 (q, m1, some m2) (tchars asns) = some (q', mrun R1 m1 (tchars asns) false,
        some (mrun R2 m2 (tchars asns) false))
  | [], q, m1, m2, hq, _ => ⟨q, hq, by simp [tchars, jrun, mrun]⟩
  | a :: asns, q, m1, m2, hq, ha => by
    obtain ⟨q1, hq1, htok⟩ := jrun_token R1 R2 a (ha a (List.mem_cons_self ..)) (mstep R1 m1 ' ' false)
      (mstep R2 m2 ' ' false)
    have hrun : jrun R1 R2 (q, m1, some m2) (' ' :: (toString a).toList) =
        some (q1, mrun R1 m1 (' ' :: (toString a).toList) false,
          some (mrun R2 m2 (' ' :: (toString a).toList) false)) := by
      simp only [jrun, jstep_space R1 R2 q m1 m2 hq]
      rw [htok]; rfl
    have hnc : tchars (a :: asns) = (' ' :: (toString a).toList) ++ tchars asns := by simp [tchars]
    rw [hnc, jrun_append, hrun]
    simp only [Option.bind_some]
    obtain ⟨q', hq'', hr'⟩ := jrun_tail R1 R2 asns q1 _ _ hq1 (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    refine ⟨q', hq'', ?_⟩
    rw [hr', mrun_append R1 _ _ _ _ (by simp), mrun_append R2 _ _ _ _ (by simp)]

theorem go_toList : ∀ (l : List String) (acc : String),
    ((core_private% "String.intercalate.go") acc " " l).toList = acc.toList ++ l.flatMap (fun a => ' ' :: a.toList)
  | [], acc => by simp_core_private "String.intercalate.go"; simp
  | a :: l, acc => by
    simp_core_private "String.intercalate.go"
    rw [go_toList l]
    simp [String.toList_append]

theorem render_chars (N asns : List Nat) :
    (AsPath.render ((N ++ 64500 :: asns).map AsSet.single).toArray).toList =
      nchars N ++ ['6', '4', '5', '0', '0'] ++ tchars asns := by
  have hs : ∀ a : Nat, toString (AsSet.single a) = toString a := by
    intro a; simp [toString, AsSet.toString, AsSet.single, String.intercalate]; simp_core_private "String.intercalate.go"
  simp only [AsPath.render, List.toList_toArray, List.map_map]
  have : (toString ∘ AsSet.single : Nat → String) = (toString : Nat → String) := funext hs
  rw [this]
  have hstr : ∀ a : Nat, (toString a).toList = Nat.toDigits 10 a := fun a => Nat.toList_repr
  have h645 : Nat.toDigits 10 64500 = ['6', '4', '5', '0', '0'] := by decide
  have shift : ∀ (M : List Nat) (Z : List Char),
      (M.map toString).flatMap (fun a => ' ' :: a.toList) ++ ' ' :: Z = ' ' :: (nchars M ++ Z) := by
    intro M Z
    induction M with
    | nil => simp [nchars]
    | cons b M ih => simp [nchars] at ih ⊢; rw [ih]
  cases N with
  | nil =>
    simp only [List.nil_append, List.map_cons, String.intercalate, go_toList, nchars, tchars]
    simp [hstr, h645, List.flatMap_map]
  | cons a N =>
    simp only [List.cons_append, List.map_cons, String.intercalate, go_toList, List.map_append,
      List.flatMap_append, List.flatMap_cons]
    rw [shift N]
    simp [nchars, tchars, hstr, h645, List.flatMap_map]

theorem chars_mem (N asns : List Nat) (hN : ∀ a ∈ N, NetTok a) (ha : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) :
    ∀ c ∈ nchars N ++ ['6', '4', '5', '0', '0'] ++ tchars asns, c ∈ pathChars := by
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · simp only [nchars, List.mem_flatMap, List.mem_append, List.mem_singleton] at hc
    obtain ⟨a, haN, hc | rfl⟩ := hc
    · obtain ⟨ds, hds, _, hd⟩ := hN a haN
      rw [hds] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · decide
      rcases List.mem_cons.mp hc with rfl | hc
      · decide
      exact isDig_mem (hd c hc)
    · decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [tchars, List.mem_flatMap, List.mem_cons] at hc
    obtain ⟨a, haa, rfl | hc⟩ := hc
    · decide
    · obtain ⟨d, ds, hds, hd1, _, hds'⟩ := toString_chars a (ha a haa).1
      rw [hds] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact isDig_mem hd1
      · exact isDig_mem (hds' c hc)

/-- **Soundness of the check.** -/
theorem find_rel_of_check {imp : Bool} {R1 R2 : Regex} {V : List JS} (hV : check imp R1 R2 V = true)
    (N asns : List Nat) (hN : ∀ a ∈ N, NetTok a) (ha : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) :
    if imp then (!R1.find (AsPath.render ((N ++ 64500 :: asns).map AsSet.single).toArray) ||
      R2.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray)) = true else
    R1.find (AsPath.render ((N ++ 64500 :: asns).map AsSet.single).toArray) =
      R2.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray) := by
  have hV' := hV
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hV'
  have hs1 := hV'.1.1.1.1
  have hs2 := hV'.1.1.1.2
  have hinit := hV'.1.1.2
  have hacc := hV'.2
  have eS := render_chars N asns
  have eX := render_chars [] asns
  simp only [List.nil_append] at eX
  have hX : nchars [] = [] := rfl
  rw [hX, List.nil_append] at eX
  have hcS := chars_mem N asns hN ha
  have hcX : ∀ c ∈ ['6', '4', '5', '0', '0'] ++ tchars asns, c ∈ pathChars := by
    have := chars_mem [] asns (by simp) ha; simpa [hX] using this
  rw [find_eq_mrun hs1 _ (by rw [eS]; exact hcS), find_eq_mrun hs2 _ (by rw [eX]; exact hcX), eS, eX]
  -- the run of the product
  obtain ⟨qf, hqf, m1f, m2f, hrun, h1, h2⟩ : ∃ qf, accepting qf = true ∧ ∃ m1f m2f,
      jrun R1 R2 jinit (nchars N ++ ['6', '4', '5', '0', '0'] ++ tchars asns) = some (qf, m1f, some m2f) ∧
      m1f = mrun R1 m0 (nchars N ++ ['6', '4', '5', '0', '0'] ++ tchars asns) true ∧
      m2f = mrun R2 m0 (['6', '4', '5', '0', '0'] ++ tchars asns) true := by
    have h64 := jrun_64500 R1 R2
    cases N with
    | nil =>
      simp only [hX, List.nil_append, jinit]
      rw [jrun_append, h64 0 m0 (by decide)]
      simp only [Option.bind_some, BEq.rfl]
      obtain ⟨qf, hqf, hr⟩ := jrun_tail R1 R2 asns 16 _ _ rfl ha
      refine ⟨qf, hqf, _, _, hr, ?_, ?_⟩
      · rw [mrun_append R1 _ _ _ _ (by simp)]
      · rw [mrun_append R2 _ _ _ _ (by simp)]
    | cons a N =>
      obtain ⟨q', hq', h0, hr'⟩ := jrun_net R1 R2 (a :: N) 0 m0 (by decide) hN
      have hq1 : q' = 1 := by
        rcases Nat.lt_or_ge q' 1 with h | h
        · have := (h0 (by omega)).2; cases this
        · omega
      subst hq1
      simp only [jinit]
      rw [jrun_append, jrun_append, hr']
      simp only [Option.bind_some]
      rw [h64 1 _ (Nat.le_refl _)]
      simp only [Option.bind_some]
      obtain ⟨qf, hqf, hr⟩ := jrun_tail R1 R2 asns 16 _ _ rfl ha
      refine ⟨qf, hqf, _, _, hr, ?_, ?_⟩
      · have hne : nchars (a :: N) ≠ [] := by simp [nchars]
        rw [mrun_append R1 (nchars (a :: N) ++ _) _ _ _ (by simp), mrun_append R1 (nchars (a :: N)) _ _ _ hne]
        rfl
      · rw [mrun_append R2 _ _ _ _ (by simp)]
  have hmem := check_closed hV _ jinit _ (List.contains_iff_mem.mp hinit) hcS hrun
  have := hacc _ hmem
  simp only [hqf, Bool.not_true, Bool.false_or] at this
  simp only [m0] at h1 h2
  rw [← h1, ← h2]
  have l1 : ((nchars N ++ ['6', '4', '5', '0', '0'] ++ tchars asns).length == 0) = false := by simp
  have l2 : ((['6', '4', '5', '0', '0'] ++ tchars asns).length == 0) = false := by simp
  rw [l1, l2]
  cases imp
  · simpa using this
  · simpa using this

end Company.Regions.K4.Trial
