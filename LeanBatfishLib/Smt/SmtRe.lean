import Crush
import LeanBatfishLib.Smt.Lowerings

/-!
# SMT-LIB regular expressions in Lean

`Re` is the syntax of SMT-LIB's regular expressions over strings, and `Re.Mem` their meaning,
following the SMT-LIB theory of strings. `InRe s r` lowers to `str.in_re` one to one, each
constructor to its SMT-LIB operator, and certificates decode back the same way, so that `crush`
can replay a solver's proof about regular membership: the steps it takes are then theorems about
`Re.Mem`.
-/

namespace LeanBatfish.Smt

open Lean Meta Crush Crush.SMT

/-! ## Languages -/

/-- A language: SMT-LIB's sort `RegLan`, as a predicate on words. Equality of languages, as in
SMT-LIB, is extensional. -/
def RegLan := List Char → Prop

/-- The concatenations of words of a language. -/
inductive Star (p : List Char → Prop) : List Char → Prop
  | nil : Star p []
  | cons {u v : List Char} : p u → Star p v → Star p (u ++ v)

def reNone : RegLan := fun _ => False
def reAll : RegLan := fun _ => True
def reAllChar : RegLan := fun w => w.length = 1
def reStr (s : String) : RegLan := fun w => w = s.toList
def reRange (lo hi : String) : RegLan := fun w =>
  ∃ a b c, lo.toList = [a] ∧ hi.toList = [b] ∧ w = [c] ∧ a ≤ c ∧ c ≤ b
def reConcat (a b : RegLan) : RegLan := fun w => ∃ u v, w = u ++ v ∧ a u ∧ b v
def reUnion (a b : RegLan) : RegLan := fun w => a w ∨ b w
def reInter (a b : RegLan) : RegLan := fun w => a w ∧ b w
def reComp (a : RegLan) : RegLan := fun w => ¬ a w
def reStar (a : RegLan) : RegLan := Star a

instance : Inhabited RegLan := ⟨reNone⟩

/-- The concatenation of a list of languages. -/
def concatOf : List RegLan → RegLan
  | [] => reStr ""
  | [r] => r
  | r :: rs => reConcat r (concatOf rs)

/-- A decomposition of `s` along the languages `rs`: words of each, in order, that make up `s`. -/
def Decomposes (s : String) (rs : List RegLan) (ks : List String) : Prop :=
  ks.length = rs.length ∧ String.join ks = s ∧ ∀ j < ks.length, rs[j]! ks[j]!.toList

open Classical in
/-- cvc5's skolem `@re_unfold_pos_component s (re.++ rs…) i`: the `i`-th word of some
decomposition of `s` along `rs`, if there is one. -/
noncomputable def reUnfoldComp (s : String) (rs : List RegLan) (i : Int) : String :=
  if h : ∃ ks, Decomposes s rs ks then (Classical.choose h)[i.toNat]! else ""

/-- `s` is in the language `L` (SMT-LIB's `str.in_re`). -/
def InRe (s : String) (L : RegLan) : Prop := L s.toList

/-! ## Syntax, for decisions about concrete regexes -/

inductive Re where
  | none
  | all
  | allchar
  | str (s : String)
  | range (lo hi : String)
  | concat (a b : Re)
  | union (a b : Re)
  | inter (a b : Re)
  | comp (a : Re)
  | star (a : Re)
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The language of a regex: its constructors are the operations on languages, definitionally. -/
def Re.lang : Re → RegLan
  | .none => reNone
  | .all => reAll
  | .allchar => reAllChar
  | .str s => reStr s
  | .range lo hi => reRange lo hi
  | .concat a b => reConcat a.lang b.lang
  | .union a b => reUnion a.lang b.lang
  | .inter a b => reInter a.lang b.lang
  | .comp a => reComp a.lang
  | .star a => reStar a.lang

/-! ## Lowering and decoding

`InRe s L` lowers to `str.in_re` when `L` is written with the operations above, each to its
SMT-LIB operator; certificates decode back to the same operations. -/

private def app (f : String) (args : Array SMT.Term) : SMT.Term := .app (.symb f) args

/-- The SMT-LIB term of a regex. -/
def Re.term : Re → SMT.Term
  | .none => app "re.none" #[]
  | .all => app "re.all" #[]
  | .allchar => app "re.allchar" #[]
  | .str s => app "str.to_re" #[.lit (.str s)]
  | .range lo hi => app "re.range" #[.lit (.str lo), .lit (.str hi)]
  | .concat a b => app "re.++" #[a.term, b.term]
  | .union a b => app "re.union" #[a.term, b.term]
  | .inter a b => app "re.inter" #[a.term, b.term]
  | .comp a => app "re.comp" #[a.term]
  | .star a => app "re.*" #[a.term]

unsafe def evalReImpl (e : Expr) : MetaM (Option Re) := do
  if e.hasFVar || e.hasMVar then return none
  try some <$> evalExpr Re (mkConst ``Re) e catch _ => return none

/-- The value of a closed term of type `Re`. -/
@[implemented_by evalReImpl]
opaque evalRe (e : Expr) : MetaM (Option Re)

/-- The SMT-LIB term of a language written with the operations above, or as `Re.lang` of a closed
term. -/
partial def lowerLang (ctx : TranslationCtx) (e : Expr) : TranslateM (Option SMT.Term) := do
  let args := e.getAppArgs
  let bin (op : String) : TranslateM (Option SMT.Term) := do
    let some a ← lowerLang ctx args[0]! | return none
    let some b ← lowerLang ctx args[1]! | return none
    return some (app op #[a, b])
  match e.getAppFn.constName? with
  | some ``reNone => return app "re.none" #[]
  | some ``reAll => return app "re.all" #[]
  | some ``reAllChar => return app "re.allchar" #[]
  | some ``reStr => return app "str.to_re" #[← ctx.emitTerm args[0]!]
  | some ``reRange => return app "re.range" #[← ctx.emitTerm args[0]!, ← ctx.emitTerm args[1]!]
  | some ``reConcat => bin "re.++"
  | some ``reUnion => bin "re.union"
  | some ``reInter => bin "re.inter"
  | some ``reComp => do
    let some a ← lowerLang ctx args[0]! | return none
    return app "re.comp" #[a]
  | some ``reStar => do
    let some a ← lowerLang ctx args[0]! | return none
    return app "re.*" #[a]
  | some ``Re.lang => return (← evalRe args[0]!).map Re.term
  | _ => return none

@[crush_lower LeanBatfish.Smt.InRe] def lowerInRe : LoweringHandler := fun ctx => do
  let #[s, r] := ctx.args | return none
  -- Certificates may name these even when the query does not.
  TranslateM.recordSymbolExpr "re.all" (mkConst ``reAll)
  TranslateM.recordSymbolExpr "re.none" (mkConst ``reNone)
  TranslateM.recordSymbolExpr "re.allchar" (mkConst ``reAllChar)
  let some rr ← lowerLang ctx r | return none
  return some (app "str.in_re" #[← ctx.emitTerm s, rr])

register_crush_replay term << ("str.in_re" (term s : String) (term r : RegLan)) => InRe s r >>
register_crush_replay term << ("str.to_re" (term t : String)) => reStr t >>
register_crush_replay term << ("re.range" (term a : String) (term b : String)) => reRange a b >>
register_crush_replay term << ("re.comp" (term a : RegLan)) => reComp a >>
register_crush_replay term << ("re.*" (term a : RegLan)) => reStar a >>

/-- n-ary `re.++`, `re.union` and `re.inter`, nested to the right. -/
def decodeNary (op : Name) : ReplayTermHandler := fun ctx => do
  unless ctx.indices.isEmpty && ctx.args.size ≥ 2 do return none
  let args := ctx.args
  let mut acc := args[args.size - 1]!
  for i in (List.range (args.size - 1)).reverse do
    acc := mkApp2 (mkConst op) args[i]! acc
  return some acc

/-- The components of a concatenation, as cvc5 writes it (flat). -/
partial def concatComponents (e : Expr) : List Expr :=
  if e.isAppOfArity ``reConcat 2 then e.appFn!.appArg! :: concatComponents e.appArg! else [e]

@[crush_replay "@re_unfold_pos_component"] def decodeUnfoldComp : ReplayTermHandler := fun ctx => do
  let #[s, r, i] := ctx.args | return none
  let comps ← mkListLit (mkConst ``RegLan) (concatComponents r)
  let i ← if (← inferType i).isConstOf ``Int then pure i else mkAppM ``Int.ofNat #[i]
  return some (mkApp3 (mkConst ``reUnfoldComp) s comps i)

/-- cvc5's `str.to_code`: the code of a one-character string, else -1. cvc5's alphabet is the
codes below 196608 (SMT-LIB's, up to 0x2FFFF), and its certificates state that bound; a Lean
character beyond it is read as the last code of that alphabet, 196607. The queries never
mention `str.to_code`, so this reading only has to make the certificate's steps true. -/
def smtToCode (s : String) : Int :=
  match s.toList with
  | [c] => min (c.toNat : Int) 196607
  | _ => -1

register_crush_replay term << ("str.to_code" (term s : String)) => smtToCode s >>

@[crush_replay "re.++"] def decodeConcat : ReplayTermHandler := decodeNary ``reConcat
@[crush_replay "re.union"] def decodeUnion : ReplayTermHandler := decodeNary ``reUnion
@[crush_replay "re.inter"] def decodeInter : ReplayTermHandler := decodeNary ``reInter

end LeanBatfish.Smt

namespace LeanBatfish.Smt

open Lean Elab Term Meta

/-- The marker characters for `^` and `$`. -/
def startMarkStr : String := "\x02"
def finishMarkStr : String := "\x03"

/-- A string between the markers. -/
def mark (s : String) : String := startMarkStr ++ (s ++ finishMarkStr)

def charRangesRe : List (Char × Char) → Re
  | [] => .none
  | [(a, b)] => .range (String.singleton a) (String.singleton b)
  | (a, b) :: rs => .union (.range (String.singleton a) (String.singleton b)) (charRangesRe rs)

/-- The markers. -/
def markersRe : Re := .union (.str startMarkStr) (.str finishMarkStr)

/-- A character class, without the markers. -/
def classRe (c : LeanBatfish.CharClass) : Re :=
  let rs := charRangesRe c.ranges.toList
  if c.negated then .inter .allchar (.comp (.union rs markersRe))
  else if c.ranges.toList.all (fun (a, b) => b.toNat < 2 || 3 < a.toNat) then rs
  else .inter rs (.comp markersRe)

/-- `n` times `r`. -/
def Re.pow (r : Re) : Nat → Re
  | 0 => .str ""
  | n + 1 => .concat r (r.pow n)

/-- `r` repeated at least `min` times, without bound or at most once: the repetitions that
`FindBridge` covers (`Regex.repOk`). Nothing, for others. -/
def Re.rep (r : Re) (min : Nat) : Option Nat → Re
  | Option.none => .concat (r.pow min) (.star r)
  | Option.some 1 => if min = 0 then .union (.str "") r else if min = 1 then r else .none
  | Option.some _ => .none

/-- Batfish's regexes in SMT-LIB's, with the anchors as markers. -/
def _root_.LeanBatfish.Regex.toRe : LeanBatfish.Regex → Re
  | .empty => .str ""
  | .chars c => classRe c
  | .seq a b => .concat a.toRe b.toRe
  | .alt a b => .union a.toRe b.toRe
  | .rep a min max => a.toRe.rep min max
  | .start => .str startMarkStr
  | .finish => .str finishMarkStr

/-- What `Regex.find r` means on a marked string: some substring matches. -/
def findRe (r : LeanBatfish.Regex) : Re := .concat .all (.concat r.toRe .all)

/-- The plain strings: no marker, no line terminator. -/
def plainLang : Re := .star (.inter .allchar (.comp (.union markersRe
  (.union (.str "\n") (.union (.str "\r") (.union (.str "\x85") (.range "\u2028" "\u2029")))))))

/-- The plain strings, as a language. -/
def plainL : RegLan := Re.lang plainLang

/-- `findRe` of a literal regex, written out. -/
elab "find_re% " s:str : term => do
  match LeanBatfish.Regex.parse s.getString with
  | .ok r => return mkApp (mkConst ``Re.lang) (toExpr (findRe r.dropEmpty))
  | .error e => throwError "regex {s}: {e}"

end LeanBatfish.Smt
