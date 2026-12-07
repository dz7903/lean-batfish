import Crush
import LeanBatfish
import LeanBatfishLib.Smt.AsPaths

/-!
# SMT lowerings for AS paths

Two lowerings extend `crush` for the verification conditions of routing policies. They are
part of the trusted translation, like `crush`'s own lowerings.

* `toString n` for a natural number is `str.from_int n`: both write `n` in decimal, without
  leading zeros.
* `Regex.find r s` for a literal regex `r` (Batfish's `Matcher.find()`, which AS-path lists
  run on the rendered path) is a regular-membership constraint. The anchors `^` and `$`
  become two marker characters around `s`: `find r s` holds iff
  `"\x02" ++ s ++ "\x03"` matches `.* T(r) .*`, where `T` maps `^` to `\x02`, `$` to `\x03`,
  and character classes to their characters other than the markers. This is exact when `s` is
  `Plain` (no marker, no line terminator, before which Java's `$` also matches) and no two
  anchors of `r` can stand at the same position of a match, which `anchorsSafe` checks
  conservatively. For other strings the lowering uses an uninterpreted function of `s`, which is
  sound; for other regexes it declines. Rendered AS paths are plain (`AsPath.plain_render`),
  and `Plain s` itself lowers to membership in the plain strings.
-/

namespace LeanBatfish.Smt

open Lean Meta Crush SMT LeanBatfish

/-! ## Regular expressions -/

private def strLit (s : String) : SMT.Term := .lit (.str s)
private def app (f : String) (args : Array SMT.Term) : SMT.Term := .app (.symb f) args

def startMark : String := "\x02"
def finishMark : String := "\x03"

/-- The largest code point of SMT-LIB strings. -/
def maxCode : Nat := 0x2FFFF

/-- Code points `[lo, hi]` minus `[a, b]`. -/
def cut (a b : Nat) (r : Nat × Nat) : List (Nat × Nat) :=
  let (lo, hi) := r
  if b < lo || hi < a then [r]
  else (if lo < a then [(lo, a - 1)] else []) ++ (if b < hi then [(b + 1, hi)] else [])

/-- Remove the markers and the surrogates, which are no Lean characters. -/
def cleanRanges (rs : List (Nat × Nat)) : List (Nat × Nat) :=
  (rs.flatMap (cut 2 3)).flatMap (cut 0xD800 0xDFFF)

def complementRanges (rs : List (Nat × Nat)) : List (Nat × Nat) :=
  rs.foldl (fun acc (a, b) => acc.flatMap (cut a b)) [(0, maxCode)]

def rangesRe (rs : List (Nat × Nat)) : SMT.Term :=
  let parts := rs.map fun (lo, hi) =>
    app "re.range" #[strLit (String.singleton (Char.ofNat lo)), strLit (String.singleton (Char.ofNat hi))]
  match parts with
  | [] => app "re.none" #[]
  | [r] => r
  | rs => app "re.union" rs.toArray

/-- The characters of a class, other than the markers. -/
def charClassRe (c : CharClass) : SMT.Term :=
  let rs := c.ranges.toList.map fun (lo, hi) => (lo.toNat, hi.toNat)
  rangesRe (cleanRanges (if c.negated then complementRanges rs else rs))

/-- The plain strings (`LeanBatfish.Smt.Plain`): no marker, no line terminator. -/
def plainRe : SMT.Term :=
  app "re.*" #[rangesRe (cleanRanges (complementRanges
    [(2, 3), (0x0A, 0x0A), (0x0D, 0x0D), (0x85, 0x85), (0x2028, 0x2029)]))]

def regexRe : Regex → SMT.Term
  | .empty => app "str.to_re" #[strLit ""]
  | .chars c => charClassRe c
  | .seq a b => app "re.++" #[regexRe a, regexRe b]
  | .alt a b => app "re.union" #[regexRe a, regexRe b]
  | .rep a min none =>
    app "re.++" #[.app (.indexed "re.loop" #[.inr min, .inr min]) #[regexRe a], app "re.*" #[regexRe a]]
  | .rep a min (some max) => .app (.indexed "re.loop" #[.inr min, .inr max]) #[regexRe a]
  | .start => app "str.to_re" #[strLit startMark]
  | .finish => app "str.to_re" #[strLit finishMark]

/-- Drop concatenations with the empty regex, which the parser leaves around groups. -/
def _root_.LeanBatfish.Regex.dropEmpty : Regex → Regex
  | .seq a b => match a.dropEmpty, b.dropEmpty with
    | .empty, b' => b'
    | a', .empty => a'
    | a', b' => .seq a' b'
  | .alt a b => .alt a.dropEmpty b.dropEmpty
  | .rep a min max => .rep a.dropEmpty min max
  | r => r

def _root_.LeanBatfish.Regex.anchorFree : Regex → Bool
  | .start | .finish => false
  | .seq a b | .alt a b => a.anchorFree && b.anchorFree
  | .rep a _ _ => a.anchorFree
  | _ => true

/-- An alternation of single characters and anchors, such as Cisco's `_`. -/
def _root_.LeanBatfish.Regex.isAtomAlt : Regex → Bool
  | .alt a b => a.isAtomAlt && b.isAtomAlt
  | .chars _ | .start | .finish => true
  | _ => false

def _root_.LeanBatfish.Regex.minLen : Regex → Nat
  | .empty | .start | .finish => 0
  | .chars _ => 1
  | .seq a b => a.minLen + b.minLen
  | .alt a b => min a.minLen b.minLen
  | .rep a min _ => min * a.minLen

def _root_.LeanBatfish.Regex.seqItems : Regex → List Regex
  | .seq a b => a.seqItems ++ b.seqItems
  | r => [r]

/-- Every match of `r` passes its anchors at distinct positions: `r` is a sequence whose
items are anchor-free or alternations of characters and anchors, with an anchor-free item of
positive length between any two items with anchors. -/
def _root_.LeanBatfish.Regex.anchorsSafe (r : Regex) : Bool :=
  let items := r.seqItems
  items.all (fun i => i.anchorFree || i.isAtomAlt) &&
    (items.foldl (fun (st : Bool × Bool) i =>
        -- (ok, an item with anchors since the last item of positive length)
        if i.anchorFree then (st.1, st.2 && i.minLen == 0)
        else (st.1 && !st.2, true)) (true, false)).1

unsafe def evalRegex (e : Expr) : MetaM (Option Regex) := do
  if e.hasFVar || e.hasMVar then return none
  try some <$> evalExpr Regex (mkConst ``Regex) e catch _ => return none

@[implemented_by evalRegex]
opaque evalRegex' (e : Expr) : MetaM (Option Regex)

@[crush_lower LeanBatfish.Regex.find]
def regexFindLowering : LoweringHandler := fun ctx => do
  let #[r, s] := ctx.args | return none
  let some re ← evalRegex' r | return none
  let re := re.dropEmpty
  unless re.anchorsSafe do return none
  let ss ← ctx.emitTerm s
  let inside := app "str.in_re" #[app "str.++" #[strLit startMark, app "str.++" #[ss, strLit finishMark]],
    app "re.++" #[app "re.all" #[], regexRe re, app "re.all" #[]]]
  let guard := app "str.in_re" #[ss, plainRe]
  let boolSort := SSort.app (.symb "Bool") #[]
  let strSort := SSort.app (.symb "String") #[]
  let uf ← ctx.declare s!"regex-find:{repr re}" "regex_find" fun name =>
    return #[.declFun name #[strSort] boolSort]
  return some (app "ite" #[guard, inside, app uf #[ss]])

@[crush_lower LeanBatfish.Smt.Plain]
def plainLowering : LoweringHandler := fun ctx => do
  let #[s] := ctx.args | return none
  return some (app "str.in_re" #[← ctx.emitTerm s, plainRe])

/-! ## Numbers as strings -/

@[crush_lower ToString.toString]
def natToStringLowering : LoweringHandler := fun ctx => do
  let #[α, _, n] := ctx.args | return none
  unless (← whnf α).isConstOf ``Nat do return none
  return some (app "str.from_int" #[← ctx.emitTerm n])

@[crush_lower Nat.repr]
def natReprLowering : LoweringHandler := fun ctx => do
  let #[n] := ctx.args | return none
  return some (app "str.from_int" #[← ctx.emitTerm n])

end LeanBatfish.Smt
