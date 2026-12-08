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
  sound; for other regexes it declines. Where the anchors of `r` stand only at its two ends
  (`^...$`, `_..._`, and the like), the lowering gives the equivalent membership of `s` itself,
  without markers (`wholeRe`), which solvers decide much faster; the option `smt.regex.whole`
  turns this off. Rendered AS paths are plain (`AsPath.plain_render`),
  and `Plain s` itself lowers to membership in the plain strings.
-/

namespace LeanBatfish.Smt

open Lean Meta Crush SMT LeanBatfish

register_option smt.regex.whole : Bool := {
  defValue := true
  descr := "lower `Regex.find r s` to a membership of `s` itself where the anchors of `r` \
    allow it (`wholeRe`), instead of a membership of `s` between two marker characters"
}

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

/-- The characters of an alternation of characters and anchors, and whether it has `^`, `$`. -/
def _root_.LeanBatfish.Regex.atomAlt : Regex → List Regex × Bool × Bool
  | .alt a b =>
    let (ca, sa, fa) := a.atomAlt
    let (cb, sb, fb) := b.atomAlt
    (ca ++ cb, sa || sb, fa || fb)
  | .start => ([], true, false)
  | .finish => ([], false, true)
  | r => ([r], false, false)

def unionRe : List SMT.Term → SMT.Term
  | [] => app "re.none" #[]
  | [r] => r
  | rs => app "re.union" rs.toArray

def concatRe : List SMT.Term → SMT.Term
  | [] => app "str.to_re" #[strLit ""]
  | [r] => r
  | rs => app "re.++" rs.toArray

/-- A regex for the whole string `s` that is equivalent to `.* T(r) .*` on the marked string,
without markers, when the anchors of `r` stand only in the first and the last item of its
sequence and the items between them match at least one character. A first item `^` pins the
match to the start of `s`; a first item that is an alternation of characters and anchors (Cisco's
`_`) matches at the start or after one of its characters, anywhere (its `$` cannot match: a
character follows); an anchor-free first item may start anywhere. The last item is treated the
same way, mirrored. Solvers decide memberships in this form much faster. -/
def wholeRe (r : Regex) : Option SMT.Term := do
  let items := r.seqItems
  guard (items.length ≥ 2)
  let first := items.head!
  let last := items.getLast!
  let mid := (items.drop 1).dropLast
  let firstAnchored := !first.anchorFree
  let lastAnchored := !last.anchorFree
  let body := (if firstAnchored then [] else [first]) ++ mid ++ (if lastAnchored then [] else [last])
  guard (body.all (·.anchorFree))
  guard ((body.map (·.minLen)).sum > 0)
  let pre ← if firstAnchored then
      (if first.isAtomAlt then
        let (cs, st, _) := first.atomAlt
        some (unionRe ((if st then [app "str.to_re" #[strLit ""]] else []) ++
          (if cs.isEmpty then [] else [app "re.++" #[app "re.all" #[], unionRe (cs.map regexRe)]])))
      else none)
    else some (app "re.all" #[])
  let post ← if lastAnchored then
      (if last.isAtomAlt then
        let (cs, _, fi) := last.atomAlt
        some (unionRe ((if fi then [app "str.to_re" #[strLit ""]] else []) ++
          (if cs.isEmpty then [] else [app "re.++" #[unionRe (cs.map regexRe), app "re.all" #[]]])))
      else none)
    else some (app "re.all" #[])
  return concatRe ([pre] ++ body.map regexRe ++ [post])

/-! ### Reading a regex off its term

A literal regex is a term of constructors (`re%`, `ToExpr`), possibly behind a constant. It is
read off directly; running compiled code on it (`evalExpr`) is slower, and inside a proof
elaborated in parallel it waits for the declarations before it. -/

private partial def reifyList (e : Expr) : Option (List Expr) :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``List.nil, #[_] => some []
  | some ``List.cons, #[_, x, xs] => (reifyList xs).map (x :: ·)
  | _, _ => none

private def reifyArray (e : Expr) : Option (Array Expr) :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``List.toArray, #[_, l] => (reifyList l).map (·.toArray)
  | some ``Array.mk, #[_, l] => (reifyList l).map (·.toArray)
  | _, _ => none

/-- A natural number written as a literal, raw or through `OfNat`. -/
private def reifyNat (e : Expr) : Option Nat := e.rawNatLit? <|> e.nat?

private def reifyChar (e : Expr) : Option Char :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Char.ofNat, #[n] => (reifyNat n).map Char.ofNat
  | _, _ => none

private def reifyBool (e : Expr) : Option Bool :=
  if e.isConstOf ``Bool.true then some true
  else if e.isConstOf ``Bool.false then some false else none

private def reifyCharClass (e : Expr) : Option CharClass := do
  guard (e.isAppOfArity ``CharClass.mk 2)
  let ranges ← (← reifyArray (e.getArg! 0)).mapM fun p => do
    guard (p.isAppOfArity ``Prod.mk 4)
    return (← reifyChar (p.getArg! 2), ← reifyChar (p.getArg! 3))
  return { ranges, negated := ← reifyBool (e.getArg! 1) }

/-- The regex a term of constructors denotes; `unfold` gives the definitions of constants. -/
partial def reifyRegex (unfold : Name → Option Expr) (e : Expr) : Option Regex :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Regex.empty, #[] => some .empty
  | some ``Regex.start, #[] => some .start
  | some ``Regex.finish, #[] => some .finish
  | some ``Regex.chars, #[c] => (reifyCharClass c).map .chars
  | some ``Regex.seq, #[a, b] => do return .seq (← reifyRegex unfold a) (← reifyRegex unfold b)
  | some ``Regex.alt, #[a, b] => do return .alt (← reifyRegex unfold a) (← reifyRegex unfold b)
  | some ``Regex.rep, #[a, min, max] => do
    let max ← match max.getAppFn.constName?, max.getAppArgs with
      | some ``Option.none, #[_] => some none
      | some ``Option.some, #[_, n] => (reifyNat n).map some
      | _, _ => none
    return .rep (← reifyRegex unfold a) (← reifyNat min) max
  | some n, #[] => (unfold n).bind (reifyRegex unfold)
  | _, _ => none

/-- The regexes evaluated so far, by their terms. A constant is looked up by its definition, so
that the entry of a constant of the current file does not outlive a change of its definition
(in an editor a file is elaborated again). -/
initialize regexCache : IO.Ref (Std.HashMap Expr (Option Regex)) ← IO.mkRef {}

unsafe def evalRegex (e : Expr) : MetaM (Option Regex) := do
  if e.hasFVar || e.hasMVar then return none
  let env ← getEnv
  let key := match e with
    | .const n [] => match env.find? n with
      | some (.defnInfo d) => d.value
      | _ => e
    | _ => e
  if let some r := (← regexCache.get)[key]? then return r
  let unfold (n : Name) : Option Expr := match env.find? n with
    | some (.defnInfo d) => if d.levelParams.isEmpty then some d.value else none
    | _ => none
  if let some r := reifyRegex unfold e then
    regexCache.modify (·.insert key (some r))
    return some r
  let r ← try
      match e with
      | .const n [] => some <$> evalConst Regex n
      | _ => some <$> evalExpr Regex (mkConst ``Regex) e
    catch _ => pure none
  regexCache.modify (·.insert key r)
  return r

@[implemented_by evalRegex]
opaque evalRegex' (e : Expr) : MetaM (Option Regex)

@[crush_lower LeanBatfish.Regex.find]
def regexFindLowering : LoweringHandler := fun ctx => do
  let #[r, s] := ctx.args | return none
  let some re ← evalRegex' r | return none
  let re := re.dropEmpty
  unless re.anchorsSafe do return none
  let ss ← ctx.emitTerm s
  let whole := if smt.regex.whole.get (← getOptions) then wholeRe re else none
  let inside := match whole with
    | some w => app "str.in_re" #[ss, w]
    | none => app "str.in_re" #[app "str.++" #[strLit startMark, app "str.++" #[ss, strLit finishMark]],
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
