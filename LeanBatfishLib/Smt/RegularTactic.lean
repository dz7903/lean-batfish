import LeanBatfishLib.Smt.Regular
import LeanBatfishLib.Smt.Lowerings
import LeanBatfishLib.Smt.Staged.Tactic

/-!
# The tactic `regular`

`regular` settles what a goal says about strings and regexes with the decision procedure of
`LeanBatfishLib.Smt.Regular`, without the solver:

* it reads the hypotheses `Regex.find r x = true` or `= false` on a string `x` that is not a
  concatenation (a variable, the rendering of an AS path) as the language `x` is in, with
  `x ≠ ""` and, for a path that contains an AS (`Bgp.AsPath.containsAs`), the fact that its
  rendering holds the AS's string between delimiters;
* it closes the goal when the language of some string is empty, or when a hypothesis
  `Regex.find r t = b` on a concatenation `t` of such strings and literals cannot hold;
* it proves the parts of the goal of the form `Regex.find r t = b` that follow, and leaves
  the other parts.

Conditionals on `x = ""` (from `AsPath.render_prepend`) and disjunctions among the hypotheses
are split first. Each check is an inclusion of regular languages. By default the kernel checks
it from a certificate the tactic computes (`inclT`); with the option `smt.regular.native` it is
evaluated by `native_decide`, which is about a hundred times faster and trusts the compiler.

`clear_strings` then removes the hypotheses about strings, so that a goal sent to the solver
afterwards has none.
-/

namespace LeanBatfish.Smt

open Lean Elab Tactic Meta

register_option smt.regular.native : Bool := {
  defValue := false
  descr := "`regular` checks inclusions of regular languages by `native_decide` instead of \
    kernel-checked certificates"
}

initialize registerTraceClass `smt.regular

namespace Regular

/-- A string term that stands for itself: not a concatenation, a literal or a conditional. -/
def isAtom (e : Expr) : Bool :=
  !(e.isAppOfArity ``HAppend.hAppend 6) && !(e matches .lit (.strVal _)) &&
    !(e.isAppOfArity ``ite 5)

/-- The pieces of a concatenation of atoms and literals, right-associated or not. -/
partial def pieces (atoms : Array Expr) (e : Expr) : Option (List Piece) :=
  if e.isAppOfArity ``HAppend.hAppend 6 then do
    let a ← pieces atoms (e.getArg! 4)
    let b ← pieces atoms (e.getArg! 5)
    return a ++ b
  else match e with
    | .lit (.strVal s) => some [.lit s]
    | _ => (atoms.idxOf? e).map fun i => [.var i]

def pieceExpr : Piece → Expr
  | .var i => mkApp (mkConst ``Piece.var) (mkNatLit i)
  | .lit s => mkApp (mkConst ``Piece.lit) (mkStrLit s)

def listExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-- A proof of `p` by a tactic. -/
def proveBy (p : Expr) (tac : Syntax) : TacticM Expr := do
  let m ← mkFreshExprMVar p
  let gs ← Tactic.run m.mvarId! (evalTactic tac)
  unless gs.isEmpty do throwError "regular: could not prove {p}"
  instantiateMVars m

/-- A proof of a closed decidable proposition: by evaluation in the kernel, or natively. -/
def proveClosed (p : Expr) : TacticM Expr := do
  if smt.regular.native.get (← getOptions) then
    proveBy p (← `(tactic| native_decide))
  else
    mkDecideProof p

/-- What is known of an atom: its language as a value, the same as a term, and a proof that
the atom is in it. -/
structure Known where
  cre : Cre
  term : Expr
  proof : Expr
  deriving Inhabited

/-- A proof that every word of `a` is in `b`, both given as literal terms with their values,
if it is so. -/
def inclProof (a : Cre) (aE : Expr) (b : Cre) (bE : Expr) : TacticM (Option Expr) := do
  if smt.regular.native.get (← getOptions) then
    unless Cre.incl a b do return none
    let h ← proveClosed (← mkEq (mkApp2 (mkConst ``Cre.incl) aE bE) (mkConst ``Bool.true))
    return some (← mkAppOptM ``Cre.incl_sound #[aE, bE, h])
  else
    let some T := Cre.inclCert a b | return none
    let TE := toExpr T
    let h ← proveClosed (← mkEq (mkApp3 (mkConst ``inclT) TE aE bE) (mkConst ``Bool.true))
    return some (← mkAppOptM ``inclT_sound #[TE, aE, bE, h])

/-- The state of one run: the atoms, and what is known of each. -/
structure Ctx where
  atoms : Array Expr
  known : Array Known
  /-- Facts about strings that are not atoms: the string, and a language it is in. -/
  termFacts : Array (Expr × Known) := #[]

/-- The regex of a term `Regex.find r _`, read off `r`. -/
def regexOf (r : Expr) : MetaM Regex := do
  let env ← getEnv
  let unfold (n : Name) : Option Expr := match env.find? n with
    | some (.defnInfo d) => if d.levelParams.isEmpty then some d.value else none
    | _ => none
  match reifyRegex unfold r with
  | some re => return re
  | none => throwError "regular: {r} is not a literal regex"

/-- What is proved once about a regex term `r`: the value of `findCre r`, the same as a literal
term, a proof that they are equal, and proofs of the side conditions of `find_iff_findCre`. -/
structure RegexFacts where
  cre : Cre
  lit : Expr
  eq : Expr
  rep : Expr
  safe : Expr
  deriving Inhabited

/-- The facts about the regexes met so far, by term and by the definition of a constant (so
that an entry does not outlive a change of the definition), and by the way they are checked.
The proofs are closed terms, and a proof used several times in a theorem is checked once. -/
initialize regexFacts : IO.Ref (Std.HashMap (Expr × Expr × Bool) RegexFacts) ← IO.mkRef {}

def factsOf (r : Expr) : TacticM RegexFacts := do
  let env ← getEnv
  let defn := match r with
    | .const n [] => match env.find? n with
      | some (.defnInfo d) => d.value
      | _ => r
    | _ => r
  let key := (r, defn, smt.regular.native.get (← getOptions))
  if let some f := (← regexFacts.get)[key]? then return f
  let re ← regexOf r
  let cre := findCre re
  let lit := toExpr cre
  let eq ← proveClosed (← mkEq (mkApp (mkConst ``findCre) r) lit)
  let rep ← proveClosed (← mkEq (← mkAppM ``Regex.repFree #[← mkAppM ``Regex.dropEmpty #[r]])
    (mkConst ``Bool.true))
  let safe ← proveClosed (← mkEq
    (← mkAppM ``Regex.anchorsSafe #[← mkAppM ``Regex.dropEmpty #[r]]) (mkConst ``Bool.true))
  let f : RegexFacts := { cre, lit, eq, rep, safe }
  regexFacts.modify (·.insert key f)
  return f

/-- `findCre r` (or its complement) as a literal, with a proof that `x` is in it, from a
hypothesis `h : Regex.find r x = b`. -/
def knownOfFind (r x : Expr) (b : Bool) (h : Expr) : TacticM Known := do
  let f ← factsOf r
  let hp ← proveBy (mkApp (mkConst ``Plain) x) (← `(tactic| plain_tac))
  if b then
    return { cre := f.cre, term := f.lit
             proof := ← mkAppOptM ``lang_of_find' #[r, f.lit, x, f.eq, hp, f.rep, f.safe, h] }
  else
    return { cre := Cre.mkComp f.cre, term := mkApp (mkConst ``Cre.mkComp) f.lit
             proof := ← mkAppOptM ``lang_of_find_false' #[r, f.lit, x, f.eq, hp, f.rep, f.safe, h] }

/-- Two facts about one atom. -/
def Known.inter (a b : Known) : MetaM Known := do
  return { cre := Cre.mkInter a.cre b.cre
           term := mkApp2 (mkConst ``Cre.mkInter) a.term b.term
           proof := ← mkAppM ``lang_inter #[a.proof, b.proof] }

/-- The same fact with the language written out as a literal: the kernel evaluates the regex
once, here. -/
def Known.literal (k : Known) (x : Expr) : TacticM Known := do
  let lit := toExpr k.cre
  let heq ← proveClosed (← mkEq k.term lit)
  -- `heq ▸ proof`
  let motive ← withLocalDeclD `c (mkConst ``Cre) fun c => do
    mkLambdaFVars #[c] (mkApp2 (mkConst ``Cre.lang) c (← mkAppM ``String.toList #[x]))
  let proof ← mkAppOptM ``Eq.mp #[none, none, ← mkCongrArg motive heq, k.proof]
  return { cre := k.cre, term := lit, proof }

/-- `Holds vals res` for the atoms, with the literal languages. -/
def holdsProof (c : Ctx) : MetaM (Expr × Expr × Expr) := do
  let vals := listExpr (mkConst ``String) c.atoms.toList
  let res := listExpr (mkConst ``Cre) (c.known.toList.map (·.term))
  let mut proof := mkConst ``True.intro
  for k in c.known.reverse do
    proof ← mkAppM ``And.intro #[k.proof, proof]
  let ty := mkApp2 (mkConst ``Holds) vals res
  return (vals, res, ← mkExpectedTypeHint proof ty)

/-- A proof of `Regex.find r t = b` from what is known of the atoms of `t`, if it follows. -/
def proveFind (c : Ctx) (r t : Expr) (b : Bool) : TacticM (Option Expr) := do
  let some ps := pieces c.atoms t | return none
  let f ← factsOf r
  let target := if b then f.cre else Cre.mkComp f.cre
  let lhs := termRe (c.known.toList.map (·.cre)) ps
  -- Decide first, natively: a proof is only built for what holds.
  unless Cre.incl lhs target do return none
  let (vals, res, hholds) ← holdsProof c
  let psE := listExpr (mkConst ``Piece) (ps.map pieceExpr)
  let lhsE := mkApp2 (mkConst ``termRe) res psE
  let targetE := if b then f.lit else mkApp (mkConst ``Cre.mkComp) f.lit
  let some hincl ← inclProof lhs lhsE target targetE | return none
  let hp ← proveBy (mkApp (mkConst ``Plain) t) (← `(tactic| plain_tac))
  let heq ← mkEqRefl t
  let heq ← mkExpectedTypeHint heq (← mkEq t (mkApp2 (mkConst ``termVal) vals psE))
  let lemma := if b then ``find_of_incl' else ``find_false_of_incl'
  return some (← mkAppOptM lemma
    #[r, f.lit, t, vals, res, psE, f.eq, hp, f.rep, f.safe, hholds, heq, hincl])

/-- `Regex.find r x = b` as `(r, x, b)`. -/
def findFact? (ty : Expr) : Option (Expr × Expr × Bool) := do
  let (_, lhs, rhs) ← ty.eq?
  guard (lhs.isAppOfArity ``Regex.find 2)
  let b ← if rhs.isConstOf ``Bool.true then some true
    else if rhs.isConstOf ``Bool.false then some false else none
  return (lhs.appFn!.appArg!, lhs.appArg!, b)

/-- The hypotheses about atoms, as what is known of each. -/
def collect : TacticM Ctx := withMainContext do
  let mut atoms : Array Expr := #[]
  let mut facts : Array (Array Known) := #[]
  let mut contains : Array (Expr × Expr) := #[]  -- (containsAs p a = true, its proof)
  let mut implications : Array (Expr × Expr) := #[]  -- (antecedent, proof of the implication)
  let mut termFacts : Array (Expr × Known) := #[]
  let add (atoms : Array Expr) (facts : Array (Array Known)) (x : Expr) (k : Known) :
      Array Expr × Array (Array Known) :=
    match atoms.idxOf? x with
    | some i => (atoms, facts.modify i (·.push k))
    | none => (atoms.push x, facts.push #[k])
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (r, x, b) := findFact? ty then
      if isAtom x then
        (atoms, facts) := add atoms facts x (← knownOfFind r x b d.toExpr)
    else if ty.isAppOfArity ``Not 1 then
      if let some (_, x, rhs) := ty.appArg!.eq? then
        if (rhs matches .lit (.strVal "")) && isAtom x then
          if true then
            (atoms, facts) := add atoms facts x
              { cre := nonemptyCre, term := mkConst ``nonemptyCre
                proof := ← mkAppM ``lang_nonempty #[d.toExpr] }
    else if ty.isArrow then
      implications := implications.push (ty.bindingDomain!, d.toExpr)
    else if let some (_, lhs, rhs) := ty.eq? then
      if lhs.isAppOfArity ``LeanBatfish.Bgp.AsPath.containsAs 2 && rhs.isConstOf ``Bool.true then
        contains := contains.push (ty, d.toExpr)
      else if let .lit (.strVal lit) := rhs then
        -- an atom that is a literal (the empty rendering of an empty path, say)
        if isAtom lhs then
          let codes := lit.toList.map Char.toNat
          (atoms, facts) := add atoms facts lhs
            { cre := .word codes
              term := mkApp (mkConst ``Cre.word)
                (← mkAppM ``List.map #[mkConst ``Char.toNat, ← mkAppM ``String.toList #[rhs]])
              proof := ← mkAppM ``lang_of_eq_lit #[d.toExpr] }
  -- What is known so far, one language per atom.
  let combine (x : Expr) (ks : Array Known) : TacticM Known := do
    let mut k := ks[0]!
    for k' in ks[1:] do k ← k.inter k'
    k.literal x
  let mut known : Array Known := #[]
  for x in atoms, ks in facts do
    known := known.push (← combine x ks)
  -- A path that contains an AS: its rendering holds the AS's string between delimiters.
  for (ante, hc) in contains do
    for (dom, himp) in implications do
      unless ← isDefEq dom ante do continue
      let hex := mkApp himp hc
      let exTy ← whnfR (← inferType hex)
      -- `∃ pre post, x = pre ++ y ++ post ∧ _`
      let some (x, y, assocRight) ← (do
          unless exTy.isAppOfArity ``Exists 2 do return none
          let body1 := exTy.appArg!.bindingBody!
          unless body1.isAppOfArity ``Exists 2 do return none
          let body2 := body1.appArg!.bindingBody!
          unless body2.isAppOfArity ``And 2 do return none
          let some (_, x, rhs) := (body2.getArg! 0).eq? | return none
          unless rhs.isAppOfArity ``HAppend.hAppend 6 do return none
          -- `pre ++ y ++ post`, or `pre ++ (y ++ post)` after `String.append_assoc`
          let left := rhs.getArg! 4
          let right := rhs.getArg! 5
          let (y, assocRight) ←
            if left.isAppOfArity ``HAppend.hAppend 6 then pure (left.getArg! 5, false)
            else if right.isAppOfArity ``HAppend.hAppend 6 then pure (right.getArg! 4, true)
            else return none
          if x.hasLooseBVars || y.hasLooseBVars then return none
          return some (x, y, assocRight) : TacticM (Option (Expr × Expr × Bool))) | continue
      let ky : Known ← match atoms.idxOf? y with
        | some j => pure known[j]!
        | none =>
          if let .lit (.strVal lit) := y then
            -- the AS is a literal: its string is known exactly
            let term := mkApp (mkConst ``Cre.word)
              (← mkAppM ``List.map #[mkConst ``Char.toNat, ← mkAppM ``String.toList #[y]])
            let pf ← mkAppOptM ``lang_of_eq_lit #[y, y, ← mkEqRefl y]
            pure ({ cre := .word (lit.toList.map Char.toNat), term, proof := pf } : Known)
          else
            let pf ← mkAppM ``lang_all #[← mkAppM ``String.toList #[y]]
            pure ({ cre := Cre.all, term := mkConst ``Cre.all, proof := pf } : Known)
      let kx : Known := {
        cre := containsCre ky.cre, term := mkApp (mkConst ``containsCre) ky.term
        proof := ← mkAppOptM (if assocRight then ``lang_of_contains' else ``lang_of_contains)
          #[x, y, ky.term, hex, ky.proof] }
      let kx ← kx.literal x
      match atoms.idxOf? x with
      | some i =>
        let both ← Known.inter known[i]! kx
        known := known.set! i (← both.literal x)
      | none =>
        if isAtom x then
          atoms := atoms.push x
          known := known.push kx
        else
          termFacts := termFacts.push (x, kx)
  return { atoms, known, termFacts }

/-- Close the goal if some atom's language is empty, or some hypothesis about a concatenation
cannot hold. -/
def refute (c : Ctx) : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  for k in c.known do
    if Cre.incl k.cre .none then
      if let some hincl ← inclProof k.cre k.term .none (mkConst ``Cre.none) then
        let pf ← mkAppM ``false_of_incl #[k.proof, hincl]
        goal.assign (← mkFalseElim (← goal.getType) pf)
        replaceMainGoal []
        return true
  let cres := c.known.toList.map (·.cre)
  let termOf (x : Expr) : TacticM (Option (Cre × Expr × Expr × Expr)) := do
    -- the regex of `x` as a term, its expression, and `x = termVal vals ps`
    let some ps := pieces c.atoms x | return none
    let (vals, res, _) ← holdsProof c
    let psE := listExpr (mkConst ``Piece) (ps.map pieceExpr)
    let heq ← mkExpectedTypeHint (← mkEqRefl x) (← mkEq x (mkApp2 (mkConst ``termVal) vals psE))
    return some (termRe cres ps, mkApp2 (mkConst ``termRe) res psE, psE, heq)
  -- Two strings said to be equal that have no string in common.
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (α, x, y) := ty.eq? | continue
    unless α.isConstOf ``String do continue
    let some (ax, axE, _, hx) ← termOf x | continue
    let some (ay, ayE, _, hy) ← termOf y | continue
    let both := Cre.mkInter ax ay
    if Cre.incl both .none then
      let bothE := mkApp2 (mkConst ``Cre.mkInter) axE ayE
      if let some hincl ← inclProof both bothE .none (mkConst ``Cre.none) then
        let (_, _, hholds) ← holdsProof c
        let pf ← mkAppM ``false_of_term_eq #[d.toExpr, hholds, hx, hy, hincl]
        goal.assign (← mkFalseElim (← goal.getType) pf)
        replaceMainGoal []
        return true
  -- A string that is not an atom, in a language none of its strings is in.
  for (x, k) in c.termFacts do
    let some (ax, axE, _, hx) ← termOf x | continue
    let both := Cre.mkInter ax k.cre
    if Cre.incl both .none then
      let bothE := mkApp2 (mkConst ``Cre.mkInter) axE k.term
      if let some hincl ← inclProof both bothE .none (mkConst ``Cre.none) then
        let (_, _, hholds) ← holdsProof c
        let pf ← mkAppM ``false_of_term_lang #[k.proof, hholds, hx, hincl]
        goal.assign (← mkFalseElim (← goal.getType) pf)
        replaceMainGoal []
        return true
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (r, t, b) := findFact? ty | continue
    if isAtom t then continue
    if let some hneg ← proveFind c r t (!b) then
      let pf ← if b then mkAppM ``false_of_find #[d.toExpr, hneg]
        else mkAppM ``false_of_find #[hneg, d.toExpr]
      goal.assign (← mkFalseElim (← goal.getType) pf)
      replaceMainGoal []
      return true
  return false

/-- Prove the parts of the goal that are facts `Regex.find r t = b`; return what is left. -/
partial def proveGoal (c : Ctx) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  if ty.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    return (← gs.mapM (proveGoal c)).flatten
  if let some (r, t, b) := findFact? ty then
    if let some pf ← proveFind c r t b then
      g.assign pf
      return []
  return [g]

end Regular

open Regular in
/-- One pass of `regular` on the main goal, after splitting. -/
def regularCore : TacticM Unit := do
  let c ← collect
  trace[smt.regular] "{c.atoms.size} strings: {c.atoms}"
  if ← refute c then return
  let goal ← getMainGoal
  replaceMainGoal (← proveGoal c goal)

/-- A condition `x = ""` of a conditional, or a disjunction among the hypotheses, to split on. -/
def Regular.splitTarget? : TacticM (Option (Sum Expr FVarId)) := withMainContext do
  let isEmptyEq (c : Expr) : Bool := match c.eq? with
    | some (_, _, .lit (.strVal "")) => !c.hasLooseBVars
    | _ => false
  let emptyCond (e : Expr) : Option Expr :=
    (e.find? fun t => t.isAppOfArity ``ite 5 && isEmptyEq (t.getArg! 1)).map (·.getArg! 1)
  if let some cond := emptyCond (← instantiateMVars (← getMainTarget)) then
    return some (.inl cond)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some cond := emptyCond ty then return some (.inl cond)
    if ty.isAppOfArity ``Or 2 then return some (.inr d.fvarId)
  return none

/-- Settle what the goal says about strings and regexes; see the module's documentation. -/
partial def regularLoop : TacticM Unit := do
  match ← Regular.splitTarget? with
  | some (.inl cond) =>
    let c ← Term.exprToSyntax cond
    evalTactic (← `(tactic| by_cases hempty : $c))
    let gs ← getUnsolvedGoals
    let mut rest : List MVarId := []
    for g in gs do
      setGoals [g]
      -- Only the conditionals: rewriting with `hempty` everywhere would rewrite `hempty` itself
      -- to `True` and lose the fact.
      evalTactic (← `(tactic| first
        | simp only [ite_eq_left hempty] at *
        | simp only [ite_eq_right hempty] at *
        | skip))
      for g' in ← getUnsolvedGoals do
        setGoals [g']
        regularLoop
        rest := rest ++ (← getUnsolvedGoals)
    setGoals rest
  | some (.inr h) =>
    let g ← getMainGoal
    let subgoals ← g.cases h
    let mut rest : List MVarId := []
    for s in subgoals do
      setGoals [s.mvarId]
      regularLoop
      rest := rest ++ (← getUnsolvedGoals)
    setGoals rest
  | none => regularCore

elab "regular_core" : tactic => regularLoop

/-- Settle what the goal says about strings and regexes with the decision procedure for regular
languages, and leave the rest. -/
macro "regular" : tactic => `(tactic| (
  try simp only [not_or, Bool.not_eq_true, Bool.not_eq_false, String.append_assoc] at *
  try split_ands_at_hyps
  try subst_written
  regular_core))

/-- The proposition is about strings: regexes, rendered AS paths, loop checks. -/
def mentionsStrings (e : Expr) : Bool :=
  (e.find? fun t =>
    t.isConstOf ``Regex.find || t.isConstOf ``Plain || t.isConstOf ``InRe ||
      t.isConstOf ``LeanBatfish.AsPath.render || t.isConstOf ``LeanBatfish.Bgp.AsPath.containsAs).isSome

/-- Remove the hypotheses about strings and regexes. -/
elab "clear_strings" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in (← getLCtx).decls.toArray.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let about := mentionsStrings ty
    if about then
      if let some g' ← observing? (g.clear d.fvarId) then g := g'
  replaceMainGoal [g]

end LeanBatfish.Smt
