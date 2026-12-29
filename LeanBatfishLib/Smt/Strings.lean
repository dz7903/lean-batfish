import LeanBatfishLib.Smt.RegularTactic

/-!
# Conditions on strings, decided

What a verification condition says of strings (`Regex.find r t`, `InRe t L`, of a rendered AS path or of AS
numbers prepended to one) is a question about regular languages. String solvers often do not decide it in a
minute, and whether they do depends on how the languages are written. The tactic `strings` decides it by
derivatives (`Cre.inclH`, proved sound), without a solver:

* What a hypothesis says of one string `x`, with its connectives, conditionals and the literals prepended to
  `x`, is that `x` is in one regular language (`Strings.compile`, with a proof that the two are equivalent).
  So is each conjunct of the goal.
* The goal follows if the intersection of the hypotheses' languages is included in the goal's. All the
  hypotheses together would make the search large, so they are added one at a time: a string that satisfies
  those chosen so far and not the goal is excluded by another one, or it is a **counterexample**, which the
  tactic reports.
* Terms of several variables (the string of an AS number that is not a literal, before a path) are in the
  concatenation of what their variables are in.
* A condition inside a hypothesis that is not about strings is looked up among the hypotheses, and split on if
  the goal does not follow without it.

The checks it relies on are left as goals `c = true` with the tag `check`, for `native_decide`:
`link_classes` proves those of all its classes with one evaluation.
-/

namespace LeanBatfish.Smt

open LeanBatfish

deriving instance Hashable for Cre

register_option smt.strings.pairs : Nat := {
  defValue := 20000
  descr := "`strings`: how many pairs of derivatives to look at for one inclusion before giving it up"
}

register_option smt.strings.seconds : Nat := {
  defValue := 60
  descr := "`strings`: how long to look for the facts that decide one goal"
}

namespace Cre

/-- What a search for a word of `a` that is not in `b` finds. -/
inductive Search where
  /-- There is none: the pairs of derivatives met, which are closed under derivatives. -/
  | closed (pairs : Array (Cre × Cre))
  /-- A shortest one. -/
  | word (w : List Nat)
  | unknown
  deriving Inhabited

/-- Look for a shortest word of `a` that is not in `b`. -/
partial def search (a b : Cre) (limit : Nat) : Search :=
  -- Each pair with the pair and the character it comes from.
  let rec back (q : Array ((Cre × Cre) × Nat × Nat)) (i : Nat) (w : List Nat) : List Nat :=
    if i == 0 then w else match q[i]? with
      | some (_, parent, c) => back q parent (c :: w)
      | Option.none => w
  let rec go (i : Nat) (q : Array ((Cre × Cre) × Nat × Nat)) (seen : Std.HashSet (Cre × Cre)) : Search :=
    match q[i]? with
    | Option.none => .closed (q.map (·.1))
    | some (p, _, _) =>
      if p.1 == .none then go (i + 1) q seen
      else if p.1.nullable && !p.2.nullable then .word (back q i [])
      else if q.size > limit then .unknown
      else
        let (q, seen) := ((0 :: (p.1.points ++ p.2.points)).eraseDups).foldl (init := (q, seen)) fun (q, seen) c =>
          let d := (deriv c p.1, deriv c p.2)
          if seen.contains d then (q, seen) else (q.push (d, i, c), seen.insert d)
        go (i + 1) q seen
  go 0 #[((a, b), 0, 0)] (({} : Std.HashSet (Cre × Cre)).insert (a, b))

/-- Whether `a`'s language is included in `b`'s, with hashing for the search. Only the closure of
what it finds is trusted to a proof (`closedT_sound`). -/
def inclH (a b : Cre) : Bool :=
  match search a b 200000 with
  | .closed S =>
    let sorted := S.qsort (fun p q => cmpPair p q == .lt)
    inclT (PTree.ofSorted sorted 0 sorted.size) a b
  | _ => false

theorem inclH_sound {a b : Cre} (h : inclH a b = true) (w : List Char) (ha : a.lang w) : b.lang w := by
  unfold inclH at h
  split at h
  · exact inclT_sound h w ha
  · cases h

/-- The strings that give one of `r` when `s` is put before them. -/
def after (r : Cre) (s : String) : Cre := r.derivs (s.toList.map Char.toNat)

/-- The strings that give one of `r` when `s` is put after them. -/
def before (r : Cre) (s : String) : Cre := rev ((rev r).derivs (s.toList.reverse.map Char.toNat))

/-- Every string if `s` is in `r`, or none. -/
def constant (r : Cre) (s : String) : Cre := if (r.after s).nullable then .all else .none

theorem after_iff (r : Cre) (s t : String) : r.lang (s ++ t).toList ↔ (r.after s).lang t.toList := by
  rw [after, lang_derivs, String.toList_append]

theorem before_iff (r : Cre) (s t : String) : r.lang (t ++ s).toList ↔ (r.before s).lang t.toList := by
  rw [before, lang_rev, lang_derivs, lang_rev, String.toList_append, List.reverse_append, List.reverse_reverse,
    List.reverse_reverse]

theorem constant_iff (r : Cre) (s : String) (w : List Char) : r.lang s.toList ↔ (r.constant s).lang w := by
  have h := lang_derivs r s.toList []
  rw [List.append_nil] at h
  rw [← h, constant, after]
  split
  · next hn => exact iff_of_true ((nullable_iff _).mp hn) trivial
  · next hn => exact iff_of_false (fun h => hn ((nullable_iff _).mpr h)) (fun h => h)

end Cre

/-- The regex is one that `find_iff_findCre` covers. -/
def regexOk (r : Regex) : Bool := r.dropEmpty.repOk && r.dropEmpty.anchorsSafe

theorem lang_of_findOk {r : Regex} {s : String} (hr : regexOk r = true) (hs : Plain s)
    (h : Regex.find r s = true) : (findCre r).lang s.toList := by
  simp only [regexOk, Bool.and_eq_true] at hr
  exact lang_of_find hs hr.1 hr.2 h

theorem lang_of_findOk_false {r : Regex} {s : String} (hr : regexOk r = true) (hs : Plain s)
    (h : Regex.find r s = false) : (Cre.mkComp (findCre r)).lang s.toList := by
  simp only [regexOk, Bool.and_eq_true] at hr
  exact lang_of_find_false hs hr.1 hr.2 h

theorem findOk_of_lang {r : Regex} {s : String} (hr : regexOk r = true) (hs : Plain s)
    (h : (findCre r).lang s.toList) : Regex.find r s = true := by
  simp only [regexOk, Bool.and_eq_true] at hr
  exact (find_iff_findCre r s hs hr.1 hr.2).mpr h

theorem findOk_false_of_lang {r : Regex} {s : String} (hr : regexOk r = true) (hs : Plain s)
    (h : (Cre.mkComp (findCre r)).lang s.toList) : Regex.find r s = false := by
  simp only [regexOk, Bool.and_eq_true] at hr
  cases hf : Regex.find r s with
  | false => rfl
  | true => exact absurd ((find_iff_findCre r s hs hr.1 hr.2).mp hf) ((Cre.lang_mkComp_iff _ _).mp h)

theorem lang_of_inRe {r : Re} {s : String} (h : InRe s r.lang) : (Cre.ofRe r).lang s.toList := by
  rw [Cre.lang_ofRe]; exact h

theorem inRe_of_lang {r : Re} {s : String} (h : (Cre.ofRe r).lang s.toList) : InRe s r.lang := by
  rw [Cre.lang_ofRe] at h; exact h

/-- **A conclusion about a term**, from the languages of its variables and what else is known of it. -/
theorem lang_of_term {s : String} {vals : List String} {res : List Cre} {t : List Piece} {L G : Cre}
    (h : Holds vals res) (heq : s = termVal vals t) (hL : L.lang s.toList)
    (hc : Cre.inclH (Cre.mkInter (termRe res t) L) G = true) : G.lang s.toList :=
  Cre.inclH_sound hc _ ((Cre.lang_mkInter_iff _ _ _).mpr ⟨heq ▸ lang_termRe h t, hL⟩)

theorem false_of_term {s : String} {vals : List String} {res : List Cre} {t : List Piece} {L : Cre}
    (h : Holds vals res) (heq : s = termVal vals t) (hL : L.lang s.toList)
    (hc : Cre.inclH (Cre.mkInter (termRe res t) L) .none = true) : False :=
  lang_of_term h heq hL hc

/-! ## What a proposition says of a string, as a language -/

section Compile
variable {p q : Prop} {a b : Bool} {A B C : Cre} {w : List Char}

theorem iff_holds (h : p) : p ↔ Cre.all.lang w := iff_of_true h trivial
theorem iff_fails (h : ¬ p) : p ↔ Cre.none.lang w := iff_of_false h fun h => h
theorem iff_and (h1 : p ↔ A.lang w) (h2 : q ↔ B.lang w) : p ∧ q ↔ (Cre.mkInter A B).lang w := by
  rw [Cre.lang_mkInter_iff, h1, h2]
theorem iff_or (h1 : p ↔ A.lang w) (h2 : q ↔ B.lang w) : p ∨ q ↔ (Cre.mkUnion A B).lang w := by
  rw [Cre.lang_mkUnion, h1, h2]; rfl
theorem iff_not (h1 : p ↔ A.lang w) : ¬ p ↔ (Cre.mkComp A).lang w := by
  rw [Cre.lang_mkComp_iff, h1]
theorem iff_imp (h1 : p ↔ A.lang w) (h2 : q ↔ B.lang w) : (p → q) ↔ (Cre.mkUnion (Cre.mkComp A) B).lang w := by
  rw [← iff_or (iff_not h1) h2]; exact ⟨fun h => (Classical.em p).elim (fun hp => .inr (h hp)) .inl, fun h hp => h.elim (absurd hp) id⟩
theorem iff_cases {c r : Prop} (hc : c ↔ C.lang w) (h1 : p ↔ A.lang w) (h2 : q ↔ B.lang w)
    (h : r ↔ (c ∧ p) ∨ (¬ c ∧ q)) :
    r ↔ (Cre.mkUnion (Cre.mkInter C A) (Cre.mkInter (Cre.mkComp C) B)).lang w := by
  rw [h]; exact iff_or (iff_and hc h1) (iff_and (iff_not hc) h2)
theorem iff_ite {c : Prop} [Decidable c] (hc : c ↔ C.lang w) (h1 : p ↔ A.lang w) (h2 : q ↔ B.lang w) :
    (if c then p else q) ↔ (Cre.mkUnion (Cre.mkInter C A) (Cre.mkInter (Cre.mkComp C) B)).lang w :=
  iff_cases hc h1 h2 (by
    split
    · next h => exact ⟨fun x => .inl ⟨h, x⟩, fun x => x.elim (·.2) fun y => absurd h y.1⟩
    · next h => exact ⟨fun x => .inr ⟨h, x⟩, fun x => x.elim (fun y => absurd y.1 h) (·.2)⟩)
theorem iff_iteBool {c : Prop} [Decidable c] (hc : c ↔ C.lang w) (h1 : a = true ↔ A.lang w)
    (h2 : b = true ↔ B.lang w) :
    (if c then a else b) = true ↔ (Cre.mkUnion (Cre.mkInter C A) (Cre.mkInter (Cre.mkComp C) B)).lang w :=
  iff_cases hc h1 h2 (by
    split
    · next h => exact ⟨fun x => .inl ⟨h, x⟩, fun x => x.elim (·.2) fun y => absurd h y.1⟩
    · next h => exact ⟨fun x => .inr ⟨h, x⟩, fun x => x.elim (fun y => absurd y.1 h) (·.2)⟩)
theorem iff_cond {c : Bool} (hc : c = true ↔ C.lang w) (h1 : a = true ↔ A.lang w) (h2 : b = true ↔ B.lang w) :
    (cond c a b) = true ↔ (Cre.mkUnion (Cre.mkInter C A) (Cre.mkInter (Cre.mkComp C) B)).lang w :=
  iff_cases hc h1 h2 (by cases c <;> simp)
theorem iff_iteStr {c : Prop} [Decidable c] {G : Cre} {s t : String} (hc : c ↔ C.lang w)
    (h1 : G.lang s.toList ↔ A.lang w) (h2 : G.lang t.toList ↔ B.lang w) :
    G.lang (if c then s else t).toList ↔
      (Cre.mkUnion (Cre.mkInter C A) (Cre.mkInter (Cre.mkComp C) B)).lang w :=
  iff_cases hc h1 h2 (by
    split
    · next h => exact ⟨fun x => .inl ⟨h, x⟩, fun x => x.elim (·.2) fun y => absurd h y.1⟩
    · next h => exact ⟨fun x => .inr ⟨h, x⟩, fun x => x.elim (fun y => absurd y.1 h) (·.2)⟩)
theorem iff_band (h1 : a = true ↔ A.lang w) (h2 : b = true ↔ B.lang w) :
    (a && b) = true ↔ (Cre.mkInter A B).lang w := by rw [Bool.and_eq_true]; exact iff_and h1 h2
theorem iff_bor (h1 : a = true ↔ A.lang w) (h2 : b = true ↔ B.lang w) :
    (a || b) = true ↔ (Cre.mkUnion A B).lang w := by rw [Bool.or_eq_true]; exact iff_or h1 h2
theorem iff_isFalse (h1 : a = true ↔ A.lang w) : a = false ↔ (Cre.mkComp A).lang w := by
  rw [← iff_not h1, Bool.not_eq_true]
theorem iff_bnot (h1 : a = true ↔ A.lang w) : (!a) = true ↔ (Cre.mkComp A).lang w := by
  rw [Bool.not_eq_true']; exact iff_isFalse h1
theorem iff_beq (h1 : a = true ↔ A.lang w) (h2 : b = true ↔ B.lang w) :
    a = b ↔ (Cre.mkUnion (Cre.mkInter A B) (Cre.mkInter (Cre.mkComp A) (Cre.mkComp B))).lang w := by
  rw [← iff_or (iff_and h1 h2) (iff_and (iff_not h1) (iff_not h2))]; cases a <;> cases b <;> simp
theorem iff_decide [Decidable p] (h1 : p ↔ A.lang w) : decide p = true ↔ A.lang w := by
  rw [decide_eq_true_eq, h1]
theorem iff_find {r : Regex} {s : String} (hr : regexOk r = true) (hs : Plain s)
    (h : (findCre r).lang s.toList ↔ A.lang w) : Regex.find r s = true ↔ A.lang w := by
  simp only [regexOk, Bool.and_eq_true] at hr
  rw [find_iff_findCre r s hs hr.1 hr.2, h]
theorem iff_inRe {r : Re} {s : String} (h : (Cre.ofRe r).lang s.toList ↔ A.lang w) : InRe s r.lang ↔ A.lang w := by
  rw [← h, Cre.lang_ofRe]; rfl
theorem iff_eqLit {s t : String} (h : (Cre.word (s.toList.map Char.toNat)).lang t.toList ↔ A.lang w) :
    t = s ↔ A.lang w := by
  rw [← h]
  show _ ↔ t.toList.map Char.toNat = s.toList.map Char.toNat
  rw [Cre.map_toNat_inj, String.toList_inj]
theorem iff_after {G : Cre} {s t : String} (h : (G.after s).lang t.toList ↔ A.lang w) :
    G.lang (s ++ t).toList ↔ A.lang w := by rw [Cre.after_iff, h]
theorem iff_before {G : Cre} {s t : String} (h : (G.before s).lang t.toList ↔ A.lang w) :
    G.lang (t ++ s).toList ↔ A.lang w := by rw [Cre.before_iff, h]
theorem iff_symm {α : Type} {x y : α} (h : x = y ↔ A.lang w) : y = x ↔ A.lang w := by rw [← h]; exact eq_comm

end Compile

open Lean Elab Meta Tactic Regular

initialize registerTraceClass `smt.strings

namespace Strings

/-- A language as a value and as a term, with a proof about it. -/
structure Compiled where
  cre : Cre
  term : Expr
  proof : Expr
  deriving Inhabited

/-- A fact about a string: a language it is in. -/
structure Fact extends Compiled where
  pieces : List Piece
  str : Expr
  /-- The fact gives the shape of the string (`InRe`), or the values of an identifier. -/
  shape : Bool
  deriving Inhabited

/-- The run's state. -/
structure State where
  /-- When to give up, in milliseconds of the monotone clock. -/
  deadline : Nat := 0
  /-- How many pairs of derivatives to look at for one inclusion. -/
  pairs : Nat := 0
  /-- The string variables. -/
  atoms : Array Expr := #[]
  facts : Array Fact := #[]
  /-- The hypotheses, to look up conditions in. -/
  hyps : Array (Expr × Expr) := #[]
  /-- The checks relied on, as goals. -/
  checks : Array (Expr × MVarId) := #[]
  /-- The conditions that are not about strings and that no hypothesis settles. -/
  open_ : Array Expr := #[]
  /-- Whether something said about strings was not understood. -/
  partly : Bool := false

abbrev M := StateRefT State TacticM

initialize findCache : IO.Ref (Std.HashMap Expr (Regex × Cre × Bool)) ← IO.mkRef {}

unsafe def evalRegexUnsafe (r : Expr) : MetaM Regex := evalExpr Regex (mkConst ``Regex) r

/-- The value of a closed regex, by evaluation: only what to look for, as the checks are about the term. -/
@[implemented_by evalRegexUnsafe]
opaque evalRegex (r : Expr) : MetaM Regex

/-- The regex a term denotes, its language for `find`, and whether it is covered. -/
def regexValue (r : Expr) : TacticM (Regex × Cre × Bool) := do
  let env ← getEnv
  let key := match r with
    | .const n [] => match env.find? n with
      | some (.defnInfo d) => d.value
      | _ => r
    | _ => r
  if let some v := (← findCache.get)[key]? then return v
  if r.hasFVar || r.hasMVar then throwError "strings: not a closed regex: {r}"
  let re ← try regexOf r catch _ => evalRegex r
  let v := (re, findCre re, regexOk re)
  findCache.modify (·.insert key v)
  return v

/-- A proof of `c = true`, for a closed `c`: a goal for later. -/
def check (c : Expr) : M Expr := do
  if let some (_, m) := (← get).checks.find? (·.1 == c) then return mkMVar m
  let ty ← mkEq c (mkConst ``Bool.true)
  let m ← mkFreshExprSyntheticOpaqueMVar ty (tag := `check)
  modify fun s => { s with checks := s.checks.push (c, m.mvarId!) }
  return m

def plainProof (x : Expr) : TacticM Expr := do
  proveBy (mkApp (mkConst ``Plain) x) (← `(tactic| plain_tac))

/-- `InRe t L` as `(t, r)` with `L` the language of `r`. -/
def inRe? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  unless ty.isAppOfArity ``InRe 2 do return none
  try return some (ty.appFn!.appArg!, ← reifyLang ty.appArg!) catch _ => return none

def isStrLit : Expr → Option String
  | .lit (.strVal s) => some s
  | _ => none

mutual
/-- The variables of a string term. -/
partial def atomsOfStr (t : Expr) (acc : Array Expr) : Array Expr :=
  if t.isAppOfArity ``HAppend.hAppend 6 then atomsOfStr (t.getArg! 5) (atomsOfStr (t.getArg! 4) acc)
  else if t.isAppOfArity ``ite 5 then
    atomsOfStr (t.getArg! 4) (atomsOfStr (t.getArg! 3) (atomsOf (t.getArg! 1) acc))
  else if (isStrLit t).isSome || t.hasLooseBVars || acc.contains t then acc else acc.push t

/-- The string variables a proposition is about. -/
partial def atomsOf (e : Expr) (acc : Array Expr) : Array Expr :=
  if e.isAppOfArity ``Regex.find 2 then atomsOfStr e.appArg! acc
  else if e.isAppOfArity ``InRe 2 then atomsOfStr e.appFn!.appArg! acc
  else if e.isAppOfArity ``Eq 3 && (e.getArg! 0).isConstOf ``String then
    atomsOfStr (e.getArg! 2) (atomsOfStr (e.getArg! 1) acc)
  -- Not the instances, which may mention the terms in another form.
  else if e.isAppOfArity ``ite 5 then atomsOf (e.getArg! 4) (atomsOf (e.getArg! 3) (atomsOf (e.getArg! 1) acc))
  else if e.isAppOfArity ``Decidable.decide 2 then atomsOf (e.getArg! 0) acc
  else match e with
    | .app f a => atomsOf a (atomsOf f acc)
    | .forallE _ d b _ => atomsOf b (atomsOf d acc)
    | .mdata _ e => atomsOf e acc
    | _ => acc
end

/-- The string terms a proposition is about, whole. -/
partial def termsOf (e : Expr) (acc : Array Expr) : Array Expr :=
  let add (t : Expr) (acc : Array Expr) := if (isStrLit t).isSome || acc.contains t then acc else acc.push t
  if e.isAppOfArity ``Regex.find 2 then add e.appArg! acc
  else if e.isAppOfArity ``InRe 2 then add e.appFn!.appArg! acc
  else if e.isAppOfArity ``Eq 3 && (e.getArg! 0).isConstOf ``String then add (e.getArg! 2) (add (e.getArg! 1) acc)
  else if e.isAppOfArity ``ite 5 then termsOf (e.getArg! 4) (termsOf (e.getArg! 3) (termsOf (e.getArg! 1) acc))
  else if e.isAppOfArity ``Decidable.decide 2 then termsOf (e.getArg! 0) acc
  else match e with
    | .app f a => termsOf a (termsOf f acc)
    | .forallE _ d b _ => termsOf b (termsOf d acc)
    | .mdata _ e => termsOf e acc
    | _ => acc

/-- A condition that is not about strings: settled by a hypothesis or by computation. -/
def leaf (e : Expr) : M Compiled := do
  let holds (h : Expr) : M Compiled := return { cre := .all, term := mkConst ``Cre.all, proof := h }
  let fails (h : Expr) : M Compiled := return { cre := .none, term := mkConst ``Cre.none, proof := h }
  let x := (← get).atoms.back!
  let w ← mkAppM ``String.toList #[x]
  let yes (h : Expr) : M Compiled := do holds (← mkAppOptM ``iff_holds #[e, w, h])
  let no (h : Expr) : M Compiled := do fails (← mkAppOptM ``iff_fails #[e, w, h])
  for (ty, h) in (← get).hyps do
    if ty == e then return ← yes h
    if ty.isAppOfArity ``Not 1 && ty.appArg! == e then return ← no h
    if let (some (_, a, b), some (_, a', b')) := (ty.eq?, e.eq?) then
      if a == a' then
        if b.isConstOf ``Bool.true && b'.isConstOf ``Bool.false then
          return ← no (← mkAppM ``ne_false_of_eq_true #[h])
        if b.isConstOf ``Bool.false && b'.isConstOf ``Bool.true then
          return ← no (← mkAppM ``ne_true_of_eq_false #[h])
  unless e.hasFVar || e.hasExprMVar do
    if let some inst ← synthInstance? (mkApp (mkConst ``Decidable) e) then
      let d ← withAtLeastTransparency .default <| whnf (mkApp2 (mkConst ``Decidable.decide) e inst)
      if d.isConstOf ``Bool.true then return ← yes (← mkDecideProof e)
      if d.isConstOf ``Bool.false then return ← no (← mkDecideProof (mkNot e))
  unless e.hasLooseBVars do
    modify fun s => { s with open_ := if s.open_.contains e then s.open_ else s.open_.push e }
  throwError "strings: a condition that is not about the string: {e}"

mutual
/-- What a string term's being in the language `G` says of the variable. -/
partial def compileStr (x t : Expr) (G : Cre) (GE : Expr) : M Compiled := do
  let w ← mkAppM ``String.toList #[x]
  if t == x then
    return { cre := G, term := GE, proof := ← mkAppM ``Iff.refl #[mkApp2 (mkConst ``Cre.lang) GE w] }
  if let some s := isStrLit t then
    return { cre := G.constant s, term := mkApp2 (mkConst ``Cre.constant) GE t
             proof := mkApp3 (mkConst ``Cre.constant_iff) GE t w }
  if t.isAppOfArity ``HAppend.hAppend 6 then
    let a := t.getArg! 4
    let b := t.getArg! 5
    if let some s := isStrLit a then
      let r ← compileStr x b (G.after s) (mkApp2 (mkConst ``Cre.after) GE a)
      return { r with proof := ← mkAppOptM ``iff_after #[r.term, w, GE, a, b, r.proof] }
    if let some s := isStrLit b then
      let r ← compileStr x a (G.before s) (mkApp2 (mkConst ``Cre.before) GE b)
      return { r with proof := ← mkAppOptM ``iff_before #[r.term, w, GE, b, a, r.proof] }
  if t.isAppOfArity ``ite 5 then
    let c ← compile x (t.getArg! 1)
    let a ← compileStr x (t.getArg! 3) G GE
    let b ← compileStr x (t.getArg! 4) G GE
    return ← cases c a b fun hs =>
      mkAppOptM ``iff_iteStr (#[a.term, b.term, c.term, w, t.getArg! 1, t.getArg! 2, GE, t.getArg! 3, t.getArg! 4].map some ++ hs)
  throwError "strings: not a term of one variable: {t}"

/-- The language of a conditional. -/
partial def cases (c a b : Compiled) (proof : Array (Option Expr) → MetaM Expr) : M Compiled := do
  return {
    cre := Cre.mkUnion (Cre.mkInter c.cre a.cre) (Cre.mkInter (Cre.mkComp c.cre) b.cre)
    term := mkApp2 (mkConst ``Cre.mkUnion) (mkApp2 (mkConst ``Cre.mkInter) c.term a.term)
      (mkApp2 (mkConst ``Cre.mkInter) (mkApp (mkConst ``Cre.mkComp) c.term) b.term)
    proof := ← proof #[some c.proof, some a.proof, some b.proof] }

/-- What `b = true` says of the variable. -/
partial def compileBool (x b : Expr) : M Compiled := do
  let b := b.consumeMData
  let w ← mkAppM ``String.toList #[x]
  match b.getAppFnArgs with
  | (``and, #[p, q]) =>
    let p ← compileBool x p; let q ← compileBool x q
    return { cre := Cre.mkInter p.cre q.cre, term := mkApp2 (mkConst ``Cre.mkInter) p.term q.term
             proof := ← mkAppM ``iff_band #[p.proof, q.proof] }
  | (``or, #[p, q]) =>
    let p ← compileBool x p; let q ← compileBool x q
    return { cre := Cre.mkUnion p.cre q.cre, term := mkApp2 (mkConst ``Cre.mkUnion) p.term q.term
             proof := ← mkAppM ``iff_bor #[p.proof, q.proof] }
  | (``not, #[p]) =>
    let p ← compileBool x p
    return { cre := Cre.mkComp p.cre, term := mkApp (mkConst ``Cre.mkComp) p.term
             proof := ← mkAppM ``iff_bnot #[p.proof] }
  | (``cond, #[_, c, p, q]) =>
    let c ← compileBool x c; let p ← compileBool x p; let q ← compileBool x q
    cases c p q fun hs => mkAppM ``iff_cond (hs.filterMap id)
  | (``ite, #[_, c, inst, p', q']) =>
    let c' ← compile x c; let p ← compileBool x p'; let q ← compileBool x q'
    cases c' p q fun hs =>
      mkAppOptM ``iff_iteBool (#[p', q', p.term, q.term, c'.term, w, c, inst].map some ++ hs)
  | (``Decidable.decide, #[p, inst]) =>
    let r ← compile x p
    return { r with proof := ← mkAppOptM ``iff_decide #[p, r.term, w, inst, r.proof] }
  | (``Regex.find, #[r, t]) =>
    let (_, cre, ok) ← regexValue r
    unless ok do throwError "strings: a regex that is not covered: {r}"
    let k ← compileStr x t cre (mkApp (mkConst ``findCre) r)
    let hr ← check (mkApp (mkConst ``regexOk) r)
    let hp ← plainProof t
    return { k with proof := ← mkAppOptM ``iff_find #[k.term, w, r, t, hr, hp, k.proof] }
  | _ => leaf (← mkEq b (mkConst ``Bool.true))

/-- What a proposition says of the variable: a language, and a proof that the proposition holds iff the
variable is in it. -/
partial def compile (x e : Expr) : M Compiled := do
  let e := e.consumeMData
  let w ← mkAppM ``String.toList #[x]
  if e.isArrow then
    let p ← compile x e.bindingDomain!; let q ← compile x e.bindingBody!
    return { cre := Cre.mkUnion (Cre.mkComp p.cre) q.cre
             term := mkApp2 (mkConst ``Cre.mkUnion) (mkApp (mkConst ``Cre.mkComp) p.term) q.term
             proof := ← mkAppM ``iff_imp #[p.proof, q.proof] }
  match e.getAppFnArgs with
  | (``True, _) => return { cre := .all, term := mkConst ``Cre.all
                            proof := ← mkAppOptM ``iff_holds #[e, w, mkConst ``True.intro] }
  | (``False, _) => return { cre := .none, term := mkConst ``Cre.none
                             proof := ← mkAppOptM ``iff_fails #[e, w, mkConst ``not_false] }
  | (``And, #[p, q]) =>
    let p ← compile x p; let q ← compile x q
    return { cre := Cre.mkInter p.cre q.cre, term := mkApp2 (mkConst ``Cre.mkInter) p.term q.term
             proof := ← mkAppM ``iff_and #[p.proof, q.proof] }
  | (``Or, #[p, q]) =>
    let p ← compile x p; let q ← compile x q
    return { cre := Cre.mkUnion p.cre q.cre, term := mkApp2 (mkConst ``Cre.mkUnion) p.term q.term
             proof := ← mkAppM ``iff_or #[p.proof, q.proof] }
  | (``Not, #[p]) => negation x p
  | (``Ne, #[_, a, b]) =>
    let r ← negation x (← mkEq a b)
    return { r with proof := ← mkExpectedTypeHint r.proof (← mkAppM ``Iff #[e, mkApp2 (mkConst ``Cre.lang) r.term w]) }
  | (``ite, #[_, c, inst, p', q']) =>
    let c' ← compile x c; let p ← compile x p'; let q ← compile x q'
    cases c' p q fun hs => mkAppOptM ``iff_ite (#[p', q', p.term, q.term, c'.term, w, c, inst].map some ++ hs)
  | (``InRe, _) =>
    let some (t, r) ← inRe? e | throwError "strings: not a regular language: {e}"
    let some re ← evalRe r | throwError "strings: not a closed regex: {r}"
    let k ← compileStr x t (Cre.ofRe re) (mkApp (mkConst ``Cre.ofRe) r)
    let pf ← mkAppOptM ``iff_inRe #[k.term, w, r, t, k.proof]
    return { k with proof := ← mkExpectedTypeHint pf (← mkAppM ``Iff #[e, mkApp2 (mkConst ``Cre.lang) k.term w]) }
  | (``Eq, #[α, a, b]) =>
    if α.isConstOf ``Bool then
      if (atomsOf e #[]).isEmpty then return ← leaf e
      if b.isConstOf ``Bool.true then return ← compileBool x a
      if b.isConstOf ``Bool.false then
        let r ← compileBool x a
        return { cre := Cre.mkComp r.cre, term := mkApp (mkConst ``Cre.mkComp) r.term
                 proof := ← mkAppM ``iff_isFalse #[r.proof] }
      let p ← compileBool x a; let q ← compileBool x b
      return {
        cre := Cre.mkUnion (Cre.mkInter p.cre q.cre) (Cre.mkInter (Cre.mkComp p.cre) (Cre.mkComp q.cre))
        term := mkApp2 (mkConst ``Cre.mkUnion) (mkApp2 (mkConst ``Cre.mkInter) p.term q.term)
          (mkApp2 (mkConst ``Cre.mkInter) (mkApp (mkConst ``Cre.mkComp) p.term) (mkApp (mkConst ``Cre.mkComp) q.term))
        proof := ← mkAppM ``iff_beq #[p.proof, q.proof] }
    if α.isConstOf ``String then
      if let some s := isStrLit b then
        let wordE := mkApp (mkConst ``Cre.word)
          (← mkAppM ``List.map #[mkConst ``Char.toNat, ← mkAppM ``String.toList #[b]])
        let k ← compileStr x a (.word (s.toList.map Char.toNat)) wordE
        return { k with proof := ← mkAppOptM ``iff_eqLit #[k.term, w, b, a, k.proof] }
      if (isStrLit a).isSome then
        let r ← compile x (← mkEq b a)
        return { r with proof := ← mkAppM ``iff_symm #[r.proof] }
      throwError "strings: an equation between two strings: {e}"
    leaf e
  | _ => leaf e

partial def negation (x p : Expr) : M Compiled := do
  let r ← compile x p
  return { cre := Cre.mkComp r.cre, term := mkApp (mkConst ``Cre.mkComp) r.term
           proof := ← mkAppM ``iff_not #[r.proof] }
end

/-- The position of a string variable. -/
def atom (e : Expr) : M Nat := do
  if let some i := (← get).atoms.idxOf? e then return i
  modify fun s => { s with atoms := s.atoms.push e }
  return (← get).atoms.size - 1

/-- The variables and literals of a string term. -/
partial def piecesOf (e : Expr) : M (List Piece) := do
  if e.isAppOfArity ``HAppend.hAppend 6 then
    return (← piecesOf (e.getArg! 4)) ++ (← piecesOf (e.getArg! 5))
  match isStrLit e with
  | some s => return [.lit s]
  | none =>
    if e.isAppOfArity ``ite 5 then
      let c := e.getArg! 1
      unless c.hasLooseBVars do
        modify fun s => { s with open_ := if s.open_.contains c then s.open_ else s.open_.push c }
      throwError "strings: a conditional in a term of several variables: {e}"
    return [.var (← atom e)]

/-- A fact about a term of several variables. -/
def termFact (ty h : Expr) : M Unit := do
  if let some (r, t, b) := findFact? ty then
    let (_, cre, ok) ← regexValue r
    unless ok do throwError "strings: a regex that is not covered: {r}"
    let pieces ← piecesOf t
    let hr ← check (mkApp (mkConst ``regexOk) r)
    let hp ← plainProof t
    let term := mkApp (mkConst ``findCre) r
    let proof ← mkAppOptM (if b then ``lang_of_findOk else ``lang_of_findOk_false) #[r, t, hr, hp, h]
    let f : Fact := if b then { pieces, str := t, cre, term, proof, shape := false }
      else { pieces, str := t, cre := Cre.mkComp cre, term := mkApp (mkConst ``Cre.mkComp) term, proof, shape := false }
    modify fun s => { s with facts := s.facts.push f }
  else if let some (t, r) ← inRe? ty then
    let some re ← evalRe r | throwError "strings: not a closed regex: {r}"
    let pieces ← piecesOf t
    let h ← mkExpectedTypeHint h (mkApp2 (mkConst ``InRe) t (mkApp (mkConst ``Re.lang) r))
    let f : Fact := {
      pieces, str := t, cre := Cre.ofRe re, term := mkApp (mkConst ``Cre.ofRe) r
      proof := ← mkAppOptM ``lang_of_inRe #[r, t, h], shape := true }
    modify fun s => { s with facts := s.facts.push f }
  else throwError "strings: not understood: {ty}"

/-- The atom a proposition is compiled for: also the one of its place in the state that `leaf` reads. -/
def compileFor (x e : Expr) : M Compiled := do
  let saved := (← get).atoms
  modify fun s => { s with atoms := s.atoms.push x }
  try compile x e finally modify fun s => { s with atoms := saved }

/-- The facts of the context. -/
def collect : M Unit := do
  let mut hyps : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ← isProp ty then hyps := hyps.push (ty, d.toExpr)
  modify fun s => { s with hyps }
  for (ty, h) in hyps do
    if ty.isAppOfArity ``Plain 1 then continue
    let xs := atomsOf ty #[]
    if xs.isEmpty then continue
    try
      if h' : xs.size = 1 then
        let x := xs[0]
        -- A hypothesis is not to be settled by itself.
        modify fun s => { s with hyps := hyps.filter (·.2 != h) }
        let k ← compileFor x ty
        modify fun s => { s with hyps }
        let i ← atom x
        let shape := ty.isAppOfArity ``InRe 2 || !(x.isAppOf ``LeanBatfish.AsPath.render)
        modify fun s => { s with facts := s.facts.push {
          k with proof := mkApp4 (mkConst ``Iff.mp) ty (mkApp2 (mkConst ``Cre.lang) k.term (mkApp (mkConst ``String.toList) x)) k.proof h
                 pieces := [.var i], str := x, shape } }
      else match termsOf ty #[] with
        | #[t] =>
          -- Of several variables, but of one term: what it says of the term.
          let pieces ← piecesOf t
          modify fun s => { s with hyps := hyps.filter (·.2 != h) }
          let k ← compileFor t ty
          modify fun s => { s with hyps }
          modify fun s => { s with facts := s.facts.push {
            k with proof := mkApp4 (mkConst ``Iff.mp) ty (mkApp2 (mkConst ``Cre.lang) k.term (mkApp (mkConst ``String.toList) t)) k.proof h
                   pieces, str := t, shape := false } }
        | _ => termFact ty h
    catch e =>
      modify fun s => { s with hyps }
      trace[smt.strings] "not used: {ty}\n{e.toMessageData}"
      -- A loop check that is not known to hold says nothing.
      unless ty.isArrow do modify fun s => { s with partly := true }

/-- The languages of the variables: the shape of each, with the chosen facts about them. -/
def languages (chosen : List Fact) : M (Array (List Fact)) := do
  let s ← get
  return (Array.range s.atoms.size).map fun i =>
    (s.facts.filter fun f => f.shape && f.pieces == [.var i]).toList ++ chosen.filter (·.pieces == [.var i])

def meet (fs : List Fact) : Cre :=
  match fs with
  | [] => .all
  | f :: fs => fs.foldl (fun c f => Cre.mkInter c f.cre) f.cre

/-- The meet of facts about the string `t`, as a term, with its proof. -/
def meetProof (t : Expr) (fs : List Fact) : MetaM (Expr × Expr) := do
  match fs with
  | [] => return (mkConst ``Cre.all, ← mkAppM ``lang_all #[← mkAppM ``String.toList #[t]])
  | f :: fs => fs.foldlM (init := (f.term, f.proof)) fun (c, p) f =>
      return (mkApp2 (mkConst ``Cre.mkInter) c f.term, ← mkAppM ``lang_inter #[p, f.proof])

/-- A way to read a word as the pieces of a term: the part of each variable. -/
partial def splitWord (langs : Array Cre) : List Piece → List Nat → Option (List (Nat × List Nat))
  | [], w => if w.isEmpty then some [] else none
  | [.var i], w => if (langs[i]!).accepts w then some [(i, w)] else none
  | .lit s :: ps, w =>
    let cs := s.toList.map Char.toNat
    if cs.isPrefixOf w then splitWord langs ps (w.drop cs.length) else none
  | .var i :: ps, w => (List.range (w.length + 1)).findSome? fun n =>
    if (langs[i]!).accepts (w.take n) then (splitWord langs ps (w.drop n)).map ((i, w.take n) :: ·) else none

inductive Outcome where
  | proved (pf : Expr)
  /-- A value of the string that agrees with every fact and not with the goal. -/
  | counterexample (w : String)
  | unknown

/-- Is the string `t` in the language `G` (a value and a term)? The facts are added as counterexamples ask for
them. -/
partial def follows (ps : List Piece) (t : Expr) (G : Cre) (GE : Expr) (forFalse := false) : M Outcome := do
  let s ← get
  let mine := match ps with | [.var _] => true | _ => false
  let about := if mine then [] else s.facts.toList.filter (·.pieces == ps)
  let extras := s.facts.toList.filter fun f => !f.shape && (f.pieces matches [.var _])
  let rec go (chosen : List Fact) : M Outcome := do
    if (← IO.monoMsNow) > s.deadline then return .unknown
    let known ← languages chosen
    let cres := known.map meet
    let lhs := Cre.mkInter (termRe cres.toList ps) (meet about)
    match Cre.search lhs G s.pairs with
    | .unknown => return .unknown
    | .word w =>
      let parts := (splitWord cres ps w).getD []
      let next := extras.find? fun f => match f.pieces with
        | [.var i] => parts.any fun (j, v) => i == j && !f.cre.accepts v
        | _ => false
      match next with
      | some f => go (chosen ++ [f])
      | none => return .counterexample (String.ofList (w.map Char.ofNat))
    | .closed _ =>
      let mut terms : List Expr := []
      let mut holds := mkConst ``True.intro
      let mut proofs : Array Expr := #[]
      for x in s.atoms, fs in known do
        let (term, proof) ← meetProof x fs
        terms := terms ++ [term]
        proofs := proofs.push proof
      for p in proofs.reverse do holds ← mkAppM ``And.intro #[p, holds]
      let vals := listExpr (mkConst ``String) s.atoms.toList
      let res := listExpr (mkConst ``Cre) terms
      let hholds ← mkExpectedTypeHint holds (mkApp2 (mkConst ``Holds) vals res)
      let (LE, hL) ← meetProof t about
      let psE := listExpr (mkConst ``Piece) (ps.map pieceExpr)
      let hc ← check (mkApp2 (mkConst ``Cre.inclH) (mkApp2 (mkConst ``Cre.mkInter) (mkApp2 (mkConst ``termRe) res psE) LE) GE)
      let heq ← mkExpectedTypeHint (← mkEqRefl t) (← mkEq t (mkApp2 (mkConst ``termVal) vals psE))
      return .proved (← mkAppM (if forFalse then ``false_of_term else ``lang_of_term) #[hholds, heq, hL, hc])
  go []

/-- A proof of `False` from the facts. -/
def refute : M Outcome := do
  let s ← get
  let terms := (s.facts.toList.map fun f => (f.pieces, f.str)).foldl (init := ([] : List (List Piece × Expr)))
    fun acc p => if acc.any (·.1 == p.1) then acc else acc ++ [p]
  let mut out : Outcome := .counterexample ""
  for (ps, t) in terms do
    match ← follows ps t .none (mkConst ``Cre.none) (forFalse := true) with
    | .proved pf => return .proved pf
    | .unknown => out := .unknown
    | .counterexample w => if let .counterexample "" := out then out := .counterexample w
  return out

/-- A proof of one conjunct of the goal. -/
def goalPart (ty : Expr) : M Outcome := do
  let xs := atomsOf ty #[]
  if h : xs.size = 1 then
    let x := xs[0]
    let k ← compileFor x ty
    let i ← atom x
    match ← follows [.var i] x k.cre k.term with
    | .proved pf => return .proved (← mkAppM ``Iff.mpr #[k.proof, pf])
    | r => return r
  if let #[t] := termsOf ty #[] then
    let ps ← piecesOf t
    let k ← compileFor t ty
    match ← follows ps t k.cre k.term with
    | .proved pf => return .proved (← mkAppM ``Iff.mpr #[k.proof, pf])
    | r => return r
  throwError "strings: not about strings: {ty}"

partial def conjuncts (ty : Expr) : List Expr :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 then conjuncts (ty.getArg! 0) ++ conjuncts (ty.getArg! 1) else [ty]

partial def conjunction (ty : Expr) (pfs : List Expr) : MetaM (Expr × List Expr) := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 then
    let (a, pfs) ← conjunction (ty.getArg! 0) pfs
    let (b, pfs) ← conjunction (ty.getArg! 1) pfs
    return (mkApp4 (mkConst ``And.intro) (ty.getArg! 0) (ty.getArg! 1) a b, pfs)
  match pfs with
  | p :: pfs => return (p, pfs)
  | [] => throwError "strings: conjunction"

/-- What a pass on a goal gives. -/
inductive Answer where
  /-- The goal is closed; the checks relied on. -/
  | proved (checks : List MVarId)
  /-- The goal does not follow from what is said about strings, all of which was understood. -/
  | refuted (why : MessageData)
  /-- Not decided; conditions to split on. -/
  | unknown (why : MessageData) (conds : Array Expr)

/-- One pass. -/
def core : TacticM Answer := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let run : M Answer := do
    collect
    trace[smt.strings] "{(← get).atoms.size} strings, {(← get).facts.size} facts"
    let finish (pf : Expr) : M Answer := do
      goal.assign pf
      -- Only the checks that the proof uses.
      let used ← getMVars (← instantiateMVars (mkMVar goal))
      return .proved ((← get).checks.toList.map (·.2) |>.filter used.contains)
    let mut why : MessageData := m!""
    let mut certain := true
    let mut pfs : List Expr := []
    let mut failed := false
    for part in conjuncts target do
      if part.isConstOf ``False then
        failed := true
        break
      let r ← try goalPart part catch e =>
        why := e.toMessageData
        pure .unknown
      match r with
      | .proved pf => pfs := pfs ++ [pf]
      | .counterexample w =>
        failed := true
        why ← addMessageContextFull m!"counterexample: the string{indentD (repr w)}\nagrees with every hypothesis \
          about it, and not with{indentExpr part}"
        break
      | .unknown =>
        failed := true
        certain := false
        break
    unless failed do return ← finish (← conjunction target pfs).1
    match ← refute with
    | .proved pf => return ← finish (← mkFalseElim target pf)
    | .unknown => certain := false
    | .counterexample w =>
      if target.isConstOf ``False then
        why := m!"counterexample: the string{indentD (repr w)}\nagrees with every hypothesis about it"
    let s ← get
    if certain && !s.partly then return .refuted why
    return .unknown why s.open_
  let opts ← getOptions
  let t0 ← IO.monoMsNow
  let r ← run.run' {
    deadline := t0 + 1000 * smt.strings.seconds.get opts, pairs := smt.strings.pairs.get opts }
  trace[smt.strings] "{(← IO.monoMsNow) - t0} ms"
  if let .proved _ := r then replaceMainGoal []
  return r

/-- Passes, splitting on conditions that are not about strings when one is needed. -/
partial def loop (depth : Nat) : TacticM Answer := do
  match ← core with
  | .unknown why conds =>
    let some c := conds[0]? | return .unknown why conds
    if depth == 0 then return .unknown why conds
    let c ← withMainContext <| Term.exprToSyntax c
    evalTactic (← `(tactic| by_cases hcond : $c))
    let mut out : List MVarId := []
    for g in ← getUnsolvedGoals do
      setGoals [g]
      evalTactic (← `(tactic| first
        | simp only [ite_eq_left hcond] at *
        | simp only [ite_eq_right hcond] at *
        | skip))
      for g' in ← getUnsolvedGoals do
        setGoals [g']
        match ← loop (depth - 1) with
        | .proved cs => out := out ++ cs
        | r => return r
    setGoals []
    return .proved out
  | r => return r

/-- Decide the main goal, after putting its hypotheses in form. The state is as before unless it is proved,
and then the goals are the checks. -/
def decide : TacticM Answer := do
  let s ← saveState
  let others := (← getGoals).tail
  let r ← try
      setGoals [← getMainGoal]
      evalTactic (← `(tactic| (
        try simp only [not_or, Bool.not_eq_true, Bool.not_eq_false, String.append_assoc] at *
        try split_ands_at_hyps
        try subst_written)))
      if (← getUnsolvedGoals).isEmpty then pure (.proved []) else loop 6
    catch e => pure (.unknown e.toMessageData #[])
  match r with
  | .proved cs => setGoals (cs ++ others)
  | _ => s.restore
  return r

end Strings

/-- Decide what the goal says about strings; the checks this relies on are left as goals `c = true`. -/
elab "strings_core" : tactic => do
  match ← Strings.decide with
  | .proved _ => pure ()
  | .refuted why | .unknown why _ => throwError "strings: the goal does not follow from what is known of the strings.\n{why}"

/-- Close a goal about strings by the decision procedure for regular languages (see the module's
documentation). -/
macro "strings" : tactic => `(tactic| (strings_core; all_goals native_decide))

end LeanBatfish.Smt
