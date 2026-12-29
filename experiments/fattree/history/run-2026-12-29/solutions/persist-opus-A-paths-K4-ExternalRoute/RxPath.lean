import experiments.fattree.runs.trial.Rx
import experiments.fattree.spec.Spec

/-!
# Regexes on the AS paths of the fat tree

AS paths of routes for the announced prefix are `F ++ W`: fabric ASes, then the WAN's path `W`,
which starts with 64500, has no fabric AS and is of one class only. Their renderings are in
the languages of two automata (`AF`, `AW`), so the checker of `Rx` decides regexes on them.
-/

namespace FT

open LeanBatfish

/-! ## Decimal digits -/

def dval (ds : List Char) : Nat := ds.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

theorem dval_append_one (ds : List Char) (c : Char) : dval (ds ++ [c]) = dval ds * 10 + (c.toNat - 48) := by
  simp [dval, List.foldl_append]

theorem foldl_ge : ∀ (ds : List Char) (a : Nat), a * 10 ^ ds.length ≤ ds.foldl (fun acc c => acc * 10 + (c.toNat - 48)) a := by
  intro ds
  induction ds with
  | nil => intro a; simp
  | cons c ds ih =>
    intro a
    simp only [List.foldl_cons, List.length_cons]
    refine Nat.le_trans ?_ (ih _)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem digitChar_facts : ∀ k < 10, (Nat.digitChar k).isDigit = true ∧ (Nat.digitChar k).toNat - 48 = k ∧
    (Nat.digitChar k = '0' ↔ k = 0) := by decide

theorem toDigitsCore_spec : ∀ fuel n (ds : List Char), n < fuel → ∃ pre, Nat.toDigitsCore 10 fuel n ds = pre ++ ds ∧
    pre ≠ [] ∧ (∀ c ∈ pre, c.isDigit = true) ∧ (0 < n → pre.head? ≠ some '0') ∧ dval pre = n := by
  intro fuel
  induction fuel with
  | zero => intro n ds h; omega
  | succ fuel ih =>
    intro n ds hn
    have hd := digitChar_facts (n % 10) (Nat.mod_lt _ (by decide))
    have e : Nat.toDigitsCore 10 (fuel+1) n ds = (if n / 10 = 0 then Nat.digitChar (n % 10) :: ds
        else Nat.toDigitsCore 10 fuel (n / 10) (Nat.digitChar (n % 10) :: ds)) := by simp [Nat.toDigitsCore]
    rw [e]
    split
    · rename_i h0
      refine ⟨[Nat.digitChar (n % 10)], rfl, by simp, by simp [hd.1], ?_, ?_⟩
      · intro hpos; simp only [List.head?_cons, ne_eq, Option.some.injEq]
        rw [hd.2.2]; omega
      · simp only [dval, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]; rw [hd.2.1]; omega
    · rename_i h0
      obtain ⟨pre, hpre, hne, hdig, hhead, hval⟩ := ih (n / 10) (Nat.digitChar (n % 10) :: ds) (by omega)
      refine ⟨pre ++ [Nat.digitChar (n % 10)], by rw [hpre]; simp, by simp, ?_, ?_, ?_⟩
      · intro c hc; simp at hc; rcases hc with hc | hc
        · exact hdig c hc
        · rw [hc]; exact hd.1
      · intro _
        have := hhead (by omega)
        cases pre with
        | nil => exact absurd rfl hne
        | cons a l => simpa using this
      · rw [dval_append_one, hval, hd.2.1]; omega

theorem toDigits_spec (n : Nat) : (∀ c ∈ Nat.toDigits 10 n, c.isDigit = true) ∧ Nat.toDigits 10 n ≠ [] ∧
    (0 < n → (Nat.toDigits 10 n).head? ≠ some '0') ∧ dval (Nat.toDigits 10 n) = n := by
  obtain ⟨pre, hpre, hne, hdig, hhead, hval⟩ := toDigitsCore_spec (n + 1) n [] (by omega)
  unfold Nat.toDigits
  rw [hpre, List.append_nil]
  exact ⟨hdig, hne, hhead, hval⟩

theorem toDigits_not42 {n : Nat} (hn : n < 4200000000) (r : List Char) (hr : r.length = 8) :
    Nat.toDigits 10 n ≠ '4' :: '2' :: r := by
  intro h
  have := (toDigits_spec n).2.2.2
  rw [h] at this
  have hge := foldl_ge r 42
  simp only [dval, List.foldl_cons, List.foldl_nil] at this
  rw [hr] at hge
  have : (Char.toNat '4' - 48) = 4 := rfl
  have : (Char.toNat '2' - 48) = 2 := rfl
  simp_all
  omega


theorem digit_range {c : Char} (h : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : '0'.val ≤ c.val := h1
  rw [UInt32.le_iff_toNat_le] at h1' h2
  exact ⟨h1', h2⟩

theorem digit_alpha {c : Char} (h : c.isDigit = true) : c ∈ alpha := by
  have h1 := digit_range h
  have key : ∀ n < 58, 48 ≤ n → Char.ofNat n ∈ alpha := by decide
  have := key c.toNat (by omega) h1.1
  rwa [Char.ofNat_toNat] at this

/-! ## The automata -/

/-- Fabric ASes followed by a space each: `(42dddddddd )*`. -/
def AF : DFA where
  start := 0
  acc q := q == 0
  next q c :=
    if q == 0 then (if c == '4' then some 1 else none)
    else if q == 1 then (if c == '2' then some 2 else none)
    else if 2 ≤ q && q < 10 then (if c.isDigit then some (q + 1) else none)
    else if q == 10 then (if c == ' ' then some 0 else none) else none

/-- The empty string. -/
def AE : DFA where
  start := 0
  acc q := q == 0
  next _ _ := none

/-- `64500` then ` token`s, where a token has no leading zero and is not `42dddddddd`. -/
def AW : DFA where
  start := 0
  acc q := q == 5 || q == 7 || (8 ≤ q && q ≤ 15) || q == 20
  next q c :=
    if q == 0 then (if c == '6' then some 1 else none)
    else if q == 1 then (if c == '4' then some 2 else none)
    else if q == 2 then (if c == '5' then some 3 else none)
    else if q == 3 then (if c == '0' then some 4 else none)
    else if q == 4 then (if c == '0' then some 5 else none)
    else if q == 5 then (if c == ' ' then some 6 else none)
    else if q == 6 then (if c == '4' then some 7 else if c.isDigit && c != '0' then some 20 else none)
    else if q == 7 then (if c == '2' then some 8 else if c.isDigit then some 20 else if c == ' ' then some 6 else none)
    else if 8 ≤ q && q < 16 then (if c.isDigit then some (q + 1) else if c == ' ' then some 6 else none)
    else if q == 16 then (if c.isDigit then some 20 else none)
    else if q == 20 then (if c.isDigit then some 20 else if c == ' ' then some 6 else none)
    else none

abbrev TokEnd (q : Nat) : Prop := (AW.acc q && AW.next q ' ' == some 6) = true

theorem next20 {c : Char} (h : c.isDigit = true) : AW.next 20 c = some 20 := by simp [AW, h]
theorem next16 {c : Char} (h : c.isDigit = true) : AW.next 16 c = some 20 := by simp [AW, h]
theorem next8k {c : Char} (h : c.isDigit = true) {k : Nat} (hk : k < 8) : AW.next (8 + k) c = some (8 + k + 1) := by
  simp only [AW, h]
  have h0 : (8 + k == 0) = false := by simp
  have h1 : (8 + k == 1) = false := by simp; omega
  have h2 : (8 + k == 2) = false := by simp; omega
  have h3 : (8 + k == 3) = false := by simp; omega
  have h4 : (8 + k == 4) = false := by simp; omega
  have h5 : (8 + k == 5) = false := by simp; omega
  have h6 : (8 + k == 6) = false := by simp; omega
  have h7 : (8 + k == 7) = false := by simp; omega
  have h8 : (8 ≤ 8 + k && 8 + k < 16) = true := by simp; omega
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  intro hh; exact absurd hh (by omega)
theorem next7 {c : Char} (h : c.isDigit = true) (h2 : c ≠ '2') : AW.next 7 c = some 20 := by simp [AW, h, h2]
theorem next6 {c : Char} (h : c.isDigit = true) (h4 : c ≠ '4') (h0 : c ≠ '0') : AW.next 6 c = some 20 := by
  simp [AW, h, h4, h0]

theorem run20 : ∀ ds : List Char, (∀ c ∈ ds, c.isDigit = true) → AW.run 20 ds = some 20 := by
  intro ds
  induction ds with
  | nil => intro _; rfl
  | cons c ds ih =>
    intro h
    simp only [DFA.run]
    rw [next20 (h c (by simp))]
    exact ih (fun x hx => h x (by simp [hx]))

theorem run8 : ∀ ds : List Char, (∀ c ∈ ds, c.isDigit = true) → ∀ k ≤ 8,
    AW.run (8 + k) ds = some (if k + ds.length ≤ 8 then 8 + k + ds.length else 20) := by
  intro ds
  induction ds with
  | nil => intro _ k hk; simp [DFA.run]; intro hh; omega
  | cons c ds ih =>
    intro h k hk
    have hc := h c (by simp)
    have hds : ∀ c ∈ ds, c.isDigit = true := fun x hx => h x (by simp [hx])
    simp only [DFA.run]
    by_cases hk8 : k < 8
    · rw [next8k hc hk8]; simp only [Option.bind_some]
      rw [show 8 + k + 1 = 8 + (k + 1) by omega, ih hds (k + 1) (by omega)]
      simp only [List.length_cons]
      split <;> split <;> first | rfl | (congr 1; omega) | omega
    · have hk' : k = 8 := by omega
      subst hk'
      rw [show 8 + 8 = 16 from rfl, next16 hc]; simp only [Option.bind_some]
      rw [run20 ds hds]
      simp; intro hh; omega

theorem tokRun {a : Nat} (h0 : 0 < a) (h1 : a < 4200000000) :
    ∃ q, AW.run 6 (Nat.toDigits 10 a) = some q ∧ TokEnd q := by
  obtain ⟨hdig, hne, hhead, _⟩ := toDigits_spec a
  have hhead := hhead h0
  have hn42 := toDigits_not42 h1
  generalize Nat.toDigits 10 a = ds at hdig hne hhead hn42
  match ds, hne with
  | d0 :: rest, _ =>
    have hd0 := hdig d0 (by simp)
    have hrest : ∀ c ∈ rest, c.isDigit = true := fun x hx => hdig x (by simp [hx])
    have hnz : d0 ≠ '0' := by simpa using hhead
    by_cases h4 : d0 = '4'
    · subst h4
      match rest, hrest with
      | [], _ => exact ⟨7, rfl, by decide⟩
      | d1 :: rest2, hrest =>
        have hd1 := hrest d1 (by simp)
        have hrest2 : ∀ c ∈ rest2, c.isDigit = true := fun x hx => hrest x (by simp [hx])
        by_cases h2 : d1 = '2'
        · subst h2
          have e := run8 rest2 hrest2 0 (by omega)
          simp only [Nat.add_zero, Nat.zero_add] at e
          have hl : rest2.length ≠ 8 := fun hl => hn42 rest2 hl rfl
          refine ⟨if rest2.length ≤ 8 then 8 + rest2.length else 20, ?_, ?_⟩
          · show (AW.next 6 '4').bind (fun q' => AW.run q' ('2' :: rest2)) = _
            have : AW.next 6 '4' = some 7 := rfl
            rw [this]; simp only [Option.bind_some, DFA.run]
            have : AW.next 7 '2' = some 8 := rfl
            rw [this]; simp only [Option.bind_some]
            exact e
          · split
            · rename_i hle
              have hlt : rest2.length < 8 := by omega
              have key : ∀ k < 8, TokEnd (8 + k) := by decide
              exact key _ hlt
            · decide
        · refine ⟨20, ?_, by decide⟩
          show (AW.next 6 '4').bind (fun q' => AW.run q' (d1 :: rest2)) = _
          have : AW.next 6 '4' = some 7 := rfl
          rw [this]; simp only [Option.bind_some, DFA.run]
          rw [next7 hd1 h2]; simp only [Option.bind_some]
          exact run20 rest2 hrest2
    · refine ⟨20, ?_, by decide⟩
      simp only [DFA.run]
      rw [next6 hd0 h4 hnz]; simp only [Option.bind_some]
      exact run20 rest hrest


/-! ## Renderings -/

theorem toString_single (a : Nat) : toString (AsSet.single a) = toString a := by
  show AsSet.toString (AsSet.single a) = toString a
  simp [AsSet.toString, AsSet.single, String.intercalate_singleton]

theorem render_map (L : List Nat) : AsPath.render (L.map AsSet.single).toArray = " ".intercalate (L.map toString) := by
  simp only [AsPath.render, List.map_map]
  congr 1

theorem intercalate_cons (y : String) : ∀ ys : List String,
    (" ".intercalate (y :: ys)).toList = y.toList ++ (ys.map (fun z => ' ' :: z.toList)).flatten := by
  intro ys
  induction ys generalizing y with
  | nil => simp [String.intercalate_singleton]
  | cons z zs ih =>
    rw [String.intercalate_cons_cons, String.toList_append, String.toList_append, ih]
    simp

theorem intercalate_append (y : String) (ys : List String) : ∀ xs : List String,
    (" ".intercalate (xs ++ y :: ys)).toList =
      (xs.map (fun x => x.toList ++ [' '])).flatten ++ (" ".intercalate (y :: ys)).toList := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons_append]
      rw [String.intercalate_cons_cons, String.toList_append, String.toList_append]
      simp
    | cons x' xs' =>
      rw [List.cons_append, List.cons_append, String.intercalate_cons_cons, String.toList_append,
        String.toList_append, ← List.cons_append, ih]
      simp

theorem toList_toString (a : Nat) : (toString a).toList = Nat.toDigits 10 a := by simp [toString, Nat.repr]

def wChars (asns : List Nat) : List Char :=
  Nat.toDigits 10 64500 ++ (asns.map (fun a => ' ' :: Nat.toDigits 10 a)).flatten

def fChars (fs : List Nat) : List Char := (fs.map (fun f => Nat.toDigits 10 f ++ [' '])).flatten

theorem render_W (asns : List Nat) :
    (AsPath.render ((64500 :: asns).map AsSet.single).toArray).toList = wChars asns := by
  rw [render_map, List.map_cons, intercalate_cons]
  simp [wChars, Function.comp_def, toList_toString]

theorem render_FW (fs asns : List Nat) :
    (AsPath.render ((fs ++ 64500 :: asns).map AsSet.single).toArray).toList = fChars fs ++ wChars asns := by
  rw [render_map, List.map_append, List.map_cons, intercalate_append, intercalate_cons]
  simp [wChars, fChars, Function.comp_def, toList_toString]

/-! ## Acceptance -/

/-- The AS numbers of the fabric. -/
def fabASes : List Nat :=
  [4200100000, 4200100001, 4200100002, 4200100003,
   4200000100, 4200000101, 4200001100, 4200001101, 4200002100, 4200002101, 4200003100, 4200003101,
   4200000200, 4200000201, 4200001200, 4200001201, 4200002200, 4200002201, 4200003200, 4200003201]

theorem fab_tok : ∀ f ∈ fabASes, AF.run 0 (Nat.toDigits 10 f ++ [' ']) = some 0 ∧
    ∀ c ∈ Nat.toDigits 10 f, c ∈ alpha := by decide

theorem AF_run : ∀ fs : List Nat, (∀ f ∈ fs, f ∈ fabASes) → AF.run 0 (fChars fs) = some 0 := by
  intro fs
  induction fs with
  | nil => intro _; rfl
  | cons f fs ih =>
    intro h
    simp only [fChars, List.map_cons, List.flatten_cons]
    rw [DFA.run_append, (fab_tok f (h f (by simp))).1]
    exact ih (fun x hx => h x (by simp [hx]))

theorem AF_accepts {fs : List Nat} (h : ∀ f ∈ fs, f ∈ fabASes) : AF.Accepts (fChars fs) :=
  ⟨0, AF_run fs h, rfl⟩

theorem AE_accepts : AE.Accepts (fChars []) := ⟨0, rfl, rfl⟩

theorem AW_run_toks : ∀ asns : List Nat, (∀ a ∈ asns, 0 < a ∧ a < 4200000000) → ∀ q, TokEnd q →
    ∃ q', AW.run q (asns.map (fun a => ' ' :: Nat.toDigits 10 a)).flatten = some q' ∧ TokEnd q' := by
  intro asns
  induction asns with
  | nil => intro _ q hq; exact ⟨q, rfl, hq⟩
  | cons a as ih =>
    intro h q hq
    obtain ⟨q1, hq1, hte⟩ := tokRun (h a (by simp)).1 (h a (by simp)).2
    have hsp : AW.next q ' ' = some 6 := by
      simp only [TokEnd, Bool.and_eq_true, beq_iff_eq] at hq; exact hq.2
    simp only [List.map_cons, List.flatten_cons, List.cons_append, DFA.run, hsp, Option.bind_some]
    rw [DFA.run_append]
    rw [hq1]
    simp only [Option.bind_some]
    exact ih (fun x hx => h x (by simp [hx])) q1 hte

theorem AW_accepts {asns : List Nat} (h : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) : AW.Accepts (wChars asns) := by
  have h5 : AW.run 0 (Nat.toDigits 10 64500) = some 5 := by decide
  obtain ⟨q, hq, hte⟩ := AW_run_toks asns h 5 (by decide)
  refine ⟨q, ?_, ?_⟩
  · show AW.run 0 _ = _
    simp only [wChars]; rw [DFA.run_append, h5]; exact hq
  · simp only [TokEnd, Bool.and_eq_true] at hte; exact hte.1

theorem chars_alpha_W {asns : List Nat} : ∀ c ∈ wChars asns, c ∈ alpha := by
  intro c hc
  simp only [wChars, List.mem_append, List.mem_flatten, List.mem_map] at hc
  rcases hc with hc | ⟨l, ⟨a, _, rfl⟩, hc⟩
  · have : ∀ c ∈ Nat.toDigits 10 64500, c ∈ alpha := by decide
    exact this c hc
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · decide
    · exact digit_alpha ((toDigits_spec a).1 c hc)

theorem chars_alpha_F {fs : List Nat} (h : ∀ f ∈ fs, f ∈ fabASes) : ∀ c ∈ fChars fs, c ∈ alpha := by
  intro c hc
  simp only [fChars, List.mem_flatten, List.mem_map] at hc
  obtain ⟨l, ⟨f, hf, rfl⟩, hc⟩ := hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | rfl
  · exact (fab_tok f (h f hf)).2 c hc
  · decide


/-! ## The regex oracle -/

def isDotStar : Regex → Bool
  | .seq .empty (.rep _ 0 _) => true
  | _ => false

theorem find_dotStar {R : Regex} (h : isDotStar R = true) (s : String) : R.find s = true := by
  match R, h with
  | .seq .empty (.rep a 0 mx), _ =>
    obtain ⟨un, ins, it, _, _, hU, h0, h1, hRep, hit0, hit1⟩ := priv_all
    have hmem : 0 ∈ Regex.ends s.toList.toArray (.seq .empty (.rep a 0 mx)) 0 := by
      rw [mem_seq]
      refine ⟨0, by simp [Regex.ends], ?_⟩
      rw [hRep]
      exact it_mono (mem_un hU h0 h1) hit0 hit1 _ _ _ _ _ _ _ (by simp)
    unfold Regex.find
    simp only [List.any_eq_true, List.mem_range]
    refine ⟨0, by omega, ?_⟩
    cases hh : Regex.ends s.toList.toArray (.seq .empty (.rep a 0 mx)) 0 with
    | nil => rw [hh] at hmem; simp at hmem
    | cons _ _ => simp

def classR (u : Nat) : Option Regex :=
  match Regex.parse (FatTree.classRegex u) with
  | .ok C => some C
  | .error _ => none

def chkDeny (A1 : DFA) (R C : Regex) : Bool :=
  check A1 AW [R] [C] (fun fs ws => match fs, ws with | [f], [w] => !f || w | _, _ => false)

def chkNever (A1 : DFA) (R : Regex) : Bool :=
  check A1 AW [R] [] (fun fs _ => match fs with | [f] => !f | _ => false)

def RO (A1 : DFA) (t : Nat) (re : String) : Option Bool :=
  match Regex.parse re with
  | .error _ => none
  | .ok R =>
    if isDotStar R then some true
    else if chkNever A1 R then some false
    else if (List.range 8).any (fun u => u + 1 != t &&
        match classR (u + 1) with | some C => chkDeny A1 R C | none => false) then some false
    else none

def classesOK : Bool :=
  (List.range 8).all fun u => match classR (u + 1) with | some C => CompOK C | none => false

theorem classesOK_true : classesOK = true := by native_decide

theorem classR_spec {v : Nat} (h1 : 1 ≤ v) (h8 : v ≤ 8) :
    ∃ C, Regex.parse (FatTree.classRegex v) = .ok C ∧ classR v = some C ∧ CompOK C = true := by
  have := classesOK_true
  simp only [classesOK, List.all_eq_true, List.mem_range] at this
  have h := this (v - 1) (by omega)
  rw [show v - 1 + 1 = v by omega] at h
  cases hp : Regex.parse (FatTree.classRegex v) with
  | ok C => simp [classR, hp] at h ⊢; exact h
  | error e => simp [classR, hp] at h

theorem regexFind_of_parse {re : String} {R : Regex} (h : Regex.parse re = .ok R) (s : String) :
    regexFind re s = .ok (R.find s) := by
  simp [regexFind, h]; rfl

theorem allRel_single {α β : Type} {R : α → β → Prop} {a : α} {l : List β} (h : AllRel R [a] l) :
    ∃ b, l = [b] ∧ R a b := by
  cases h with
  | cons hab hrest => cases hrest; exact ⟨_, rfl, hab⟩

theorem allRel_nil {α β : Type} {R : α → β → Prop} {l : List β} (h : AllRel R ([] : List α) l) : l = [] := by
  cases h; rfl

/-- The setting of the regex facts: a path rendered as `u ++ w`. -/
def PathStr (A1 : DFA) (t : Nat) (S SW : String) : Prop :=
  ∃ u w, S.toList = u ++ w ∧ SW.toList = w ∧ A1.Accepts u ∧ AW.Accepts w ∧ (∀ c ∈ u ++ w, c ∈ alpha) ∧
  ∀ v, 1 ≤ v → v ≤ 8 → (regexFind (FatTree.classRegex v) SW = .ok true ↔ v = t)

theorem RO_sound {A1 : DFA} {t : Nat} {re : String} {b : Bool} (h : RO A1 t re = some b)
    {S SW : String} (hp : PathStr A1 t S SW) : regexFind re S = .ok b := by
  obtain ⟨u, w, hS, hSW, hu, hw, halpha, hcls⟩ := hp
  unfold RO at h
  cases hpr : Regex.parse re with
  | error e => rw [hpr] at h; simp at h
  | ok R =>
    rw [hpr] at h
    simp only at h
    rw [regexFind_of_parse hpr]
    have hSarr : S.toList.toArray = (u ++ w).toArray := by rw [hS]
    split at h
    · rename_i hd; simp at h; subst h; rw [find_dotStar hd]
    · split at h
      · rename_i _ hn
        simp at h; subst h
        obtain ⟨fs, ws, hf, _, hφ⟩ := check_sound hn u w hu hw halpha
        obtain ⟨f, rfl, hfR⟩ := allRel_single hf
        simp only at hφ
        cases hfind : R.find S
        · rfl
        · have hm := find_sound hfind
          rw [hSarr] at hm
          have := hfR.mpr hm
          rw [this] at hφ; simp at hφ
      · split at h
        · rename_i _ _ hany
          simp at h; subst h
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at hany
          obtain ⟨u0, hu0, hne, hchk⟩ := hany
          obtain ⟨C, hCp, hCr, hCok⟩ := classR_spec (v := u0 + 1) (by omega) (by omega)
          rw [hCr] at hchk
          simp only at hchk
          obtain ⟨fs, ws, hf, hw', hφ⟩ := check_sound hchk u w hu hw halpha
          obtain ⟨f, rfl, hfR⟩ := allRel_single hf
          obtain ⟨w1, rfl, hwR⟩ := allRel_single hw'
          simp only at hφ
          cases hfind : R.find S
          · rfl
          · exfalso
            have hm := find_sound hfind
            rw [hSarr] at hm
            have hf1 := hfR.mpr hm
            rw [hf1] at hφ
            simp at hφ
            have hmC := hwR.mp hφ
            have hfC : C.find SW = true := find_complete hCok (by rw [hSW]; exact hmC)
            have := (hcls (u0 + 1) (by omega) (by omega)).mp (by rw [regexFind_of_parse hCp, hfC])
            exact hne this
        · simp at h

def classTransferOK : Bool :=
  (List.range 8).all fun u => match classR (u + 1) with
    | some C => check AF AW [C] [C] (fun fs ws => fs == ws)
    | none => false

theorem classTransferOK_true : classTransferOK = true := by native_decide

theorem class_transfer {S SW : String} {u w : List Char} (hS : S.toList = u ++ w) (hSW : SW.toList = w)
    (hu : AF.Accepts u) (hw : AW.Accepts w) (halpha : ∀ c ∈ u ++ w, c ∈ alpha)
    {v : Nat} (h1 : 1 ≤ v) (h8 : v ≤ 8) :
    regexFind (FatTree.classRegex v) S = regexFind (FatTree.classRegex v) SW := by
  obtain ⟨C, hCp, hCr, hCok⟩ := classR_spec h1 h8
  have := classTransferOK_true
  simp only [classTransferOK, List.all_eq_true, List.mem_range] at this
  have hc := this (v - 1) (by omega)
  rw [show v - 1 + 1 = v by omega, hCr] at hc
  simp only at hc
  obtain ⟨fs, ws, hf, hw', hφ⟩ := check_sound hc u w hu hw halpha
  obtain ⟨f, rfl, hfR⟩ := allRel_single hf
  obtain ⟨w1, rfl, hwR⟩ := allRel_single hw'
  simp at hφ
  subst hφ
  rw [regexFind_of_parse hCp, regexFind_of_parse hCp]
  congr 1
  have hSarr : S.toList.toArray = (u ++ w).toArray := by rw [hS]
  have hSWarr : SW.toList.toArray = w.toArray := by rw [hSW]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hx
    have := find_sound hx; rw [hSarr] at this
    exact find_complete hCok (by rw [hSWarr]; exact hwR.mp (hfR.mpr this))
  · intro hx
    have := find_sound hx; rw [hSWarr] at this
    exact find_complete hCok (by rw [hSarr]; exact hfR.mp (hwR.mpr this))

end FT
