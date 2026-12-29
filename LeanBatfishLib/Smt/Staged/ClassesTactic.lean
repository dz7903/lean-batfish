import LeanBatfishLib.Smt.Staged.Classes
import LeanBatfishLib.Smt.Staged.Tactic
import LeanBatfishLib.Smt.RegularTactic
import LeanBatfishLib.Smt.Strings
import LeanBatfishLib.Smt.PrefixBits

/-!
# The command `link_classes`

`link_classes name : table unfolding [defs]` proves the verification conditions of every link
of a `LinkTable` (a constant, `table`, whose labels have a `ToExpr` instance):

```
theorem name : ∀ l ∈ table.links, table.Vc l
```

What it does:

1. It computes the residual of every link with compiled code, and puts in one class the links
   with the same label whose residuals are equal up to their identifiers (`LinkRes.skeleton`).
   `trace.smt.classes` lists the classes and the time of each step.
2. For each class it defines the residual as a function of the identifiers that vary within
   the class (`name.T<i>`; the class is `name.class<i>`), and the condition on the numbers among
   them (`name.side<i>`): each, written in decimal, is one of the values it takes in the class,
   given as a regex. Regexes are constants (`name.re<k>`), so that proofs do not carry them
   written out.
3. It proves each class's verification condition, `LinkClass.Ok table name.class<i>`
   (`name.ok<i>`), with the SMT solver: it unfolds `table` and `defs` in the precondition and
   the postcondition (do not unfold the regexes of your interfaces: the solver reads them from
   their constants), unfolds the residual, and states what is known of the numbers on their
   decimal strings (`ids_as_strings`). What the condition says about strings (regexes on AS paths) is
   decided by the procedure for regular languages (`LeanBatfishLib.Smt.Strings`), the rest by the solver.
   The classes are proved in parallel.
   A condition whose part about the AS path does not hold is reported with a path, a **counterexample**: all that is
   known of the path is true of it, and what is asked is not. Then the interface lacks a fact that excludes the path,
   or the postcondition asks too much, unless the other hypotheses (prefix, communities) contradict each other and the
   solver did not find it.
4. It concludes with `LinkTable.vc_of_classes`, whose check that every link is an instance of a
   class is one `native_decide`. With the option `smt.classes.check` off, the theorem takes
   that check as a hypothesis instead (`table.covered name.classes = true`), so that a proof can
   decide it together with its other checks and evaluate the network once.

The identifiers of a class are abstracted independently of each other. Where a condition needs
more (that an address is not another one of the link, say), give the links finer labels, or
turn the abstraction off (`smt.classes.ids`): a class is then a set of links with the same
residual.
-/

namespace LeanBatfish.Staged

open Lean Elab Meta Command Term LeanBatfish

register_option smt.classes.ids : Bool := {
  defValue := true
  descr := "`link_classes` abstracts the identifiers of links (AS numbers, addresses) that vary \
    within a class; when off, a class is a set of links with the same residual"
}

register_option smt.classes.check : Bool := {
  defValue := true
  descr := "`link_classes` checks that every link is of a class by `native_decide`; when off, \
    the theorem takes the check as a hypothesis (`table.covered name.classes = true`), to be \
    decided together with the proof's other checks, so that the network is evaluated once"
}

register_option smt.classes.strings : Bool := {
  defValue := true
  descr := "`link_classes`: decide what the conditions say about strings by the procedure for regular \
    languages (`LeanBatfishLib.Smt.Strings`) before asking the solvers"
}

register_option smt.classes.split : Bool := {
  defValue := true
  descr := "`link_classes`: split a class whose condition the solver does not decide into two halves, \
    down to single links, whose identifiers are literals; only a link that fails on its own is an \
    error"
}

register_option smt.classes.min : Nat := {
  defValue := 4
  descr := "`link_classes`: a class of fewer links than this whose identifiers vary is not proved as one, \
    but link by link, with literal identifiers, which the solver decides faster"
}

register_option smt.classes.checked : Bool := {
  defValue := false
  descr := "`link_classes` proves each class without trusting the solver for strings: the facts \
    about regexes are decided by `regular` (inclusions of regular languages, checked by the \
    kernel or, with `smt.regular.native`, by `native_decide`), and what is left goes to \
    `decide`, `simp` or `crush` as it is configured (`crush.trust`)"
}

initialize registerTraceClass `smt.classes

/-! ## A set of strings as a regex -/

/-- The characters of a list as ranges, in order. -/
def charRanges (cs : List Char) : Array (Char × Char) :=
  let sorted := (cs.toArray.qsort (· < ·)).toList.eraseDups
  sorted.foldl (fun (acc : Array (Char × Char)) c =>
    match acc.back? with
    | some (lo, hi) => if hi.toNat + 1 == c.toNat then acc.pop.push (lo, c) else acc.push (c, c)
    | none => #[(c, c)]) #[]

/-- A regex that matches exactly the strings of a list, with shared prefixes written once and
characters followed by the same suffixes gathered in a class. -/
partial def trieRegex (ss : List (List Char)) : Regex :=
  let rest := ss.filter (!·.isEmpty)
  if rest.isEmpty then .empty
  else
    let heads := (rest.filterMap (·.head?)).eraseDups
    let subs : List (Char × Regex) := heads.map fun c =>
      (c, trieRegex ((rest.filter (·.head? == some c)).map (·.drop 1)).eraseDups)
    -- Characters with the same continuation.
    let merged : List (List Char × Regex) := subs.foldl (fun acc (c, r) =>
      if acc.any (·.2 == r) then acc.map fun (cs, r') => if r' == r then (cs ++ [c], r') else (cs, r')
      else acc ++ [([c], r)]) []
    let alts := merged.map fun (cs, r) =>
      let head := Regex.chars { ranges := charRanges cs }
      if r == .empty then head else .seq head r
    let body := match alts with
      | [] => Regex.empty
      | a :: as => as.foldl .alt a
    if rest.length < ss.length then .alt .empty body else body

/-- The regex `^(s₁|...|sₙ)$` of a set of strings. -/
def setRegex (ss : List String) : Regex :=
  .seq .start (.seq (trieRegex (ss.map (·.toList))) .finish)

/-! ## A residual as a term with variables for identifiers -/

/-- The regexes of an AS-path test. -/
def PTest.regexes : PTest → Array Regex → Array Regex
  | .regex r, acc => if acc.contains r then acc else acc.push r
  | .ff, acc => acc
  | .or a b, acc => b.regexes (a.regexes acc)
  | .acl r _ rest, acc => rest.regexes (if acc.contains r then acc else acc.push r)

/-- The regexes of a residual program's tests. -/
def Tree.regexes {α : Type} : Tree α → Array Regex → Array Regex
  | .ite (.path _ t) a b, acc | .ite (.legacyPath _ t) a b, acc =>
    b.regexes (a.regexes (t.regexes acc))
  | .ite _ a b, acc => b.regexes (a.regexes acc)
  | .act _ k, acc => k.regexes acc
  | _, acc => acc

/-- The terms that stand for identifiers, by value, for those that are abstracted, and for
regexes: constants, so that the terms of a proof do not carry the regexes written out. -/
structure Abs where
  nat : Nat → Option Expr
  ip : Ip → Option Expr
  comm : Community → Option Expr := fun _ => none
  re : Regex → Expr := fun r => toExpr r

namespace Abs

def ptest (a : Abs) : PTest → Expr
  | .regex r => mkApp (Lean.mkConst ``PTest.regex) (a.re r)
  | .ff => Lean.mkConst ``PTest.ff
  | .or x y => mkApp2 (Lean.mkConst ``PTest.or) (a.ptest x) (a.ptest y)
  | .acl r permit rest =>
    mkApp3 (Lean.mkConst ``PTest.acl) (a.re r) (toExpr permit) (a.ptest rest)

def cond (a : Abs) : Cond → Expr
  | .path useOut t => mkApp2 (Lean.mkConst ``Cond.path) (toExpr useOut) (a.ptest t)
  | .legacyPath useOut t => mkApp2 (Lean.mkConst ``Cond.legacyPath) (toExpr useOut) (a.ptest t)
  | c => toExpr c

def natE (a : Abs) (n : Nat) : Expr := (a.nat n).getD (toExpr n)
def ipE (a : Abs) (i : Ip) : Expr := (a.ip i).getD (toExpr i)

def natArr (a : Abs) (xs : Array Nat) : Expr :=
  let nat := Lean.mkConst ``Nat
  let l := xs.foldr (fun x acc => mkApp3 (Lean.mkConst ``List.cons [Level.zero]) nat (a.natE x) acc)
    (mkApp (Lean.mkConst ``List.nil [Level.zero]) nat)
  mkApp2 (Lean.mkConst ``List.toArray [Level.zero]) nat l

def cset (a : Abs) : CSet → Expr
  | .lit cs =>
    let comm := Lean.mkConst ``Community
    let l := cs.foldr (fun x acc => mkApp3 (Lean.mkConst ``List.cons [Level.zero]) comm
      ((a.comm x).getD (toExpr x)) acc) (mkApp (Lean.mkConst ``List.nil [Level.zero]) comm)
    mkApp (Lean.mkConst ``CSet.lit) (mkApp2 (Lean.mkConst ``List.toArray [Level.zero]) comm l)
  | .cons x y => mkApp2 (Lean.mkConst ``CSet.cons) (a.cset x) (a.cset y)
  | .union p => mkApp (Lean.mkConst ``CSet.union) (a.cset p)
  | s => toExpr s

def act (a : Abs) : Act → Expr
  | .setComm b cs => mkApp2 (Lean.mkConst ``Act.setComm) (toExpr b) (a.cset cs)
  | .prepend asns => mkApp (Lean.mkConst ``Act.prepend) (a.natArr asns)
  | .setNextHop (.ip i) =>
    mkApp (Lean.mkConst ``Act.setNextHop) (mkApp (Lean.mkConst ``NextHop.ip) (a.ipE i))
  | x => toExpr x

def tree (a : Abs) : Tree Bool → Expr
  | .ite c t f =>
    mkApp4 (Lean.mkConst ``Tree.ite) (Lean.mkConst ``Bool) (a.cond c) (a.tree t) (a.tree f)
  | .act x k => mkApp3 (Lean.mkConst ``Tree.act) (Lean.mkConst ``Bool) (a.act x) (a.tree k)
  | t => toExpr t

/-- The residual `L` as a term, with the terms of `a` at the positions `LinkRes.ids` reads. -/
def linkRes (a : Abs) (L : LinkRes) : Expr :=
  let nat := Lean.mkConst ``Nat
  let treeTy := mkApp (Lean.mkConst ``Tree) (Lean.mkConst ``Bool)
  let pre := mkAppN (Lean.mkConst ``PreInfo.mk) #[toExpr L.pre.isEbgp, toExpr L.pre.mode,
    a.natE L.pre.remoteAs, a.ipE L.pre.remoteIp, a.ipE L.pre.remoteRouterId,
    a.ipE L.pre.localRouterId, toExpr L.pre.clientToClient, toExpr L.pre.rrClient,
    a.natArr L.pre.receiverIds,
    (match L.pre.clusterId with
      | some c => mkApp2 (Lean.mkConst ``Option.some [Level.zero]) nat (a.natE c)
      | none => mkApp (Lean.mkConst ``Option.none [Level.zero]) nat),
    toExpr L.pre.admin]
  let main := mkAppN (Lean.mkConst ``MainInfo.mk) #[toExpr L.main.isEbgp, a.ipE L.main.routerId,
    a.ipE L.main.localIp, toExpr L.main.admin]
  let post := mkAppN (Lean.mkConst ``PostInfo.mk) #[toExpr L.post.isEbgp, a.natE L.post.localAs,
    a.ipE L.post.localIp, toExpr L.post.sendCommunity, toExpr L.post.sendExtendedCommunity]
  let imp := mkAppN (Lean.mkConst ``ImportInfo.mk) #[toExpr L.imp.isEbgp, a.natE L.imp.localAs,
    a.ipE L.imp.remoteIp, toExpr L.imp.admin, toExpr L.imp.rrClient]
  let impPolicy := match L.impPolicy with
    | some t => mkApp2 (Lean.mkConst ``Option.some [Level.zero]) treeTy (a.tree t)
    | none => mkApp (Lean.mkConst ``Option.none [Level.zero]) treeTy
  mkAppN (Lean.mkConst ``LinkRes.mk) #[pre, main, a.tree L.exp, post, imp, impPolicy]

end Abs

/-! ## Tactics of a class's proof -/

/-- Take a route and its BGP attributes apart. -/
macro "route_cases " r:ident : tactic => `(tactic| (
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := $r:ident
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩))

/-- State what is known of the numbers `as` that identify routers on their decimal strings,
the form the solver reasons about best: equations between one of them and another number
become equations between their strings (`Nat.repr_inj`), and the string of each becomes a
variable, known to be plain. The solver then never converts a number to a string. -/
syntax "ids_as_strings" " [" ident,* "]" : tactic

macro_rules
  | `(tactic| ids_as_strings [$as,*]) => do
    let as := as.getElems
    if as.isEmpty then return ← `(tactic| skip)
    let l1 ← as.mapM fun a => `(Lean.Parser.Tactic.simpLemma|
      (show ∀ n : Nat, ($a = n) = (toString $a = toString n) from
        fun _ => propext Nat.repr_inj.symm))
    let l2 ← as.mapM fun a => `(Lean.Parser.Tactic.simpLemma|
      (show ∀ n : Nat, (n = $a) = (toString n = toString $a) from
        fun _ => propext Nat.repr_inj.symm))
    let haves ← as.mapM fun a => `(tactic|
      have : LeanBatfish.Smt.Plain (toString $a) := LeanBatfish.Smt.plain_repr $a)
    let gens ← as.mapM fun a => `(tactic| generalize toString $a = s at *)
    `(tactic| (
      $[$haves:tactic]*
      try simp only [$(l1 ++ l2),*, LeanBatfish.Smt.reduceClosed] at *
      $[$gens:tactic]*))

/-- The conjuncts of a goal, each a goal. -/
partial def andParts (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``And 2 then
    return (← (← g.apply (mkConst ``And.intro)).mapM andParts).flatten
  else return [g]

/-- One goal for the conjunction of several goals in the same context. -/
def joinGoals (gs : List MVarId) : MetaM (List MVarId) := do
  match gs with
  | [] | [_] => return gs
  | g :: _ => g.withContext do
    let tys ← gs.mapM fun g => do instantiateMVars (← g.getType)
    let conj := tys.dropLast.foldr mkAnd tys.getLast!
    let m ← mkFreshExprSyntheticOpaqueMVar conj
    let mut pf := m
    for g in gs.dropLast do
      g.assign (← mkAppM ``And.left #[pf])
      pf ← mkAppM ``And.right #[pf]
    gs.getLast!.assign pf
    return [m.mvarId!]

/-- Whether a goal tests the prefix in two ways, which only its bits relate. -/
def testsPrefix (g : MVarId) : MetaM Bool := g.withContext do
  let mut seen := LeanBatfish.Smt.prefixTestsIn (← instantiateMVars (← g.getType))
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    -- A bound on the prefix's length is a test as well.
    if (ty.find? fun t => t.isAppOf ``LeanBatfish.Prefix.len).isSome then seen := seen.push ty
    for t in LeanBatfish.Smt.prefixTestsIn ty do
      unless seen.contains t do seen := seen.push t
  return seen.size > 1 && seen.any fun t => !(t.isAppOf ``LeanBatfish.Prefix.len)

/-- The hypothesis that says which literals the variable `c` may be (`c = x₁ ∨ ... ∨ c = xₙ`, or one equation). -/
partial def valuesOf? (g : MVarId) (c : FVarId) : MetaM (Option FVarId) := g.withContext do
  let rec oneOf (ty : Expr) : Bool := match ty.getAppFnArgs with
    | (``Or, #[a, b]) => oneOf a && oneOf b
    | (``Eq, #[_, a, b]) => a == .fvar c && !b.hasFVar && !b.hasExprMVar
    | _ => false
  for d in ← getLCtx do
    if !d.isImplementationDetail && oneOf (← instantiateMVars d.type) then return some d.fvarId
  return none

open Lean.Elab.Tactic in
/-- A goal about nothing but variables of which the hypotheses list the values: computed for each value. -/
partial def byValues (g : MVarId) (fuel : Nat := 400) : TacticM Bool := do
  if fuel == 0 then return false
  let ty ← instantiateMVars (← g.getType)
  let vars := (collectFVars {} ty).fvarIds
  match vars[0]? with
  | none =>
    setGoals [g]
    try evalTactic (← `(tactic| first | decide | (simp; done))); return (← getUnsolvedGoals).isEmpty catch _ => return false
  | some c =>
    unless ← vars.allM fun v => return (← valuesOf? g v).isSome do return false
    let some h ← valuesOf? g c | return false
    let hty ← g.withContext do instantiateMVars (← h.getType)
    if hty.isAppOfArity ``Or 2 then
      for s in ← g.cases h do
        unless ← byValues s.mvarId (fuel - 1) do return false
      return true
    else
      let g ← subst g h
      byValues g (fuel - 1)

/-- The proposition tests a prefix against a closed list or block, or bounds its length. -/
def aboutPrefix (e : Expr) : Bool :=
  !(LeanBatfish.Smt.prefixTestsIn e).isEmpty || (e.find? fun t => t.isAppOf ``LeanBatfish.Prefix.len).isSome

/-- Forget the hypotheses that are not about prefixes. -/
def onlyPrefix (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in (← getLCtx).decls.toArray.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (← isProp ty) && !aboutPrefix ty then
      if let some g' ← observing? (g.clear d.fvarId) then g := g'
  return g

open Lean.Elab.Tactic in
/-- The solver, for a short time, on what is not about strings; prefixes in bits where they are tested in two ways. -/
def lightSolve (g : MVarId) : TacticM Bool := do
  let light (o : Options) : Options :=
    LeanBatfish.Smt.smt.solve.portfolio.set (_root_.crush.timeout.set o 3) false
  let attempt (x : TacticM Unit) : TacticM Bool := do
    let s ← saveState
    try x; return (← getUnsolvedGoals).isEmpty
    catch e =>
      let why ← e.toMessageData.toString
      s.restore
      trace[smt.strings] "without the strings, not decided: {why}"
      return false
  setGoals [g]
  if ← testsPrefix g then
    -- With the facts about the prefix alone, first: others, of no use here, can cost the solver all its time.
    let ty ← instantiateMVars (← g.getType)
    if ty.isConstOf ``False || aboutPrefix ty then
      if ← attempt (withOptions light do
          setGoals [← onlyPrefix g]
          evalTactic (← `(tactic| (prefix_bits; all_goals solve_vc)))) then return true
      setGoals [g]
    attempt (withOptions light do evalTactic (← `(tactic| (clear_strings; prefix_bits; all_goals solve_vc))))
  else
    attempt (withOptions light do evalTactic (← `(tactic| (clear_strings; solve_vc))))

open Lean.Elab.Tactic in
/-- Close a prepared goal in parts. The conjuncts of the target that are not about strings go first, one by
one: by a hypothesis if possible, else by the solver without the hypotheses about strings (regular
expressions on AS paths), which cost the solvers much time. What is left, the conjuncts about strings and
those that need them, as where the AS path shows a branch to be impossible, goes to the solvers together,
with every hypothesis. -/
elab "solve_parts" : tactic => do
  let attempt (x : TacticM Unit) : TacticM Bool := do
    let s ← saveState
    try x; return (← getUnsolvedGoals).isEmpty
    catch _ => s.restore; return false
  let others := (← getGoals).tail
  let mut left : List MVarId := []
  let mut strings : List MVarId := []
  let main ← getMainGoal
  -- What the strings say of the goal, if it is `False`.
  let mut answer : Option LeanBatfish.Smt.Strings.Answer := none
  if smt.classes.strings.get (← getOptions) then
    -- A branch that the AS path makes impossible, first: a solver that is not told of the strings would search
    -- in vain for as long as it may.
    unless (← instantiateMVars (← main.getType)).consumeMData.isAppOf ``True do
      let absurd ← main.withContext do mkFreshExprSyntheticOpaqueMVar (Lean.mkConst ``False)
      setGoals [absurd.mvarId!]
      match ← LeanBatfish.Smt.Strings.decide with
      | .proved cs =>
        main.withContext do main.assign (← mkFalseElim (← main.getType) absurd)
        setGoals (cs ++ others)
        return
      | r =>
        if (← instantiateMVars (← main.getType)).consumeMData.isConstOf ``False then answer := some r
        setGoals [main]
  for g in ← andParts (← getMainGoal) do
    setGoals [g]
    if ← attempt (do evalTactic (← `(tactic|
      with_reducible (first | exact True.intro | assumption | rfl)))) then continue
    -- A closed condition is computed.
    if !(← instantiateMVars (← g.getType)).hasFVar then
      setGoals [g]
      if ← attempt (do evalTactic (← `(tactic| first | decide | (simp; done)))) then continue
    let about ← g.withContext do
      return LeanBatfish.Smt.mentionsStrings (← instantiateMVars (← g.getType))
    unless about do
      if ← attempt (do unless ← byValues g do throwError "not by values") then continue
      if ← lightSolve g then continue
    if about then strings := strings ++ [g] else left := left ++ [g]
  -- What is about strings, or impossible because of them: decided without a solver if possible. The checks
  -- this relies on are left as goals.
  let mut checks : List MVarId := []
  let mut hard : List MVarId := []
  for g in left ++ (← joinGoals strings) do
    setGoals [g]
    unless smt.classes.strings.get (← getOptions) do
      hard := hard ++ [g]
      continue
    match ← (match answer with | some r => pure r | none => LeanBatfish.Smt.Strings.decide) with
    | .proved cs => checks := checks ++ cs
    | .unknown why _ =>
      trace[smt.strings] "not decided: {why}"
      hard := hard ++ [g]
    | .refuted why =>
      -- It is not for what is said about strings that this holds. A contradiction elsewhere?
      let g' ← g.withContext do mkFreshExprSyntheticOpaqueMVar (Lean.mkConst ``False)
      -- With its usual time: what is said about strings has no part in it.
      let s0 ← saveState
      let other ← try
          if !answer.isSome then
            if ← lightSolve g'.mvarId! then pure true else throwError "not decided"
          else
            setGoals [g'.mvarId!]
            if ← testsPrefix g'.mvarId! then
              evalTactic (← `(tactic| (clear_strings; prefix_bits; all_goals solve_vc)))
            else evalTactic (← `(tactic| (clear_strings; solve_vc)))
            pure (← getUnsolvedGoals).isEmpty
        catch _ => s0.restore; pure false
      if other then
        g.withContext do g.assign (← mkFalseElim (← g.getType) g')
      else throwError "the condition is not proved. {if answer.isSome then
          m!"This branch is impossible only if a hypothesis says so. For all that is known of the AS path it is possible, and \
            the solver found no contradiction among the other hypotheses"
        else m!"What it says of the AS path does not follow, and the solver found no contradiction among the other \
            hypotheses"}. Most often a fact is missing from the interface.\n{why}\nThe condition:\n{g}"
  setGoals (← joinGoals hard)
  unless hard.isEmpty do
    let g ← getMainGoal
    try
      if ← testsPrefix g then evalTactic (← `(tactic| (prefix_bits; all_goals solve_vc)))
      else evalTactic (← `(tactic| solve_vc))
    catch e =>
      -- What was asked says more than how long the solvers took: often a hypothesis is missing, or a
      -- definition is still folded.
      throwError "{e.toMessageData}\nThe condition the solvers did not decide (if it does not hold, no time limit \
        helps: look for a fact that the interface lacks, or a definition that is not unfolded):\n{g}"
  setGoals (checks ++ others)

/-- Prove the verification condition of a class, `LinkClass.Ok table cls`. `T` and `side` are
the class's residual and condition as functions of its identifiers, `as` and `is` the numbers
and addresses among them (variables to introduce, with their positions in `Ids`), and `ip` the
address the receiver hears the sender from. `ls` unfolds the table, the label and the user's
definitions in the precondition and the postcondition. -/
syntax "class_vc_prepare " ident ident ident " [" (ident num),* "]" " [" (ident num),* "]" " [" (ident num),* "]"
  " [" Lean.Parser.Tactic.simpLemma,* "]" " from " term : tactic
syntax "class_vc " ident ident ident " [" (ident num),* "]" " [" (ident num),* "]" " [" (ident num),* "]"
  " [" Lean.Parser.Tactic.simpLemma,* "]" " from " term : tactic

syntax "class_vc_checked " ident ident ident " [" (ident num),* "]" " [" (ident num),* "]" " [" (ident num),* "]"
  " [" Lean.Parser.Tactic.simpLemma,* "]" " from " term : tactic

macro_rules
  | `(tactic| class_vc $cls $side $T [$[$as $aj],*] [$[$is $ij],*] [$[$cs $cj],*] [$ls,*] from $ip) =>
    `(tactic| (
    class_vc_prepare $cls $side $T [$[$as $aj],*] [$[$is $ij],*] [$[$cs $cj],*] [$ls,*] from $ip
    all_goals solve_parts))

/-- `class_vc` without trusting the solver for strings: `regular` decides the facts about
regexes, and what is left, which mentions no string, is closed by `decide`, `simp` or
`crush`. -/
macro_rules
  | `(tactic| class_vc_checked $cls $side $T [$[$as $aj],*] [$[$is $ij],*] [$[$cs $cj],*] [$ls,*] from $ip) =>
    `(tactic| (
    class_vc_prepare $cls $side $T [$[$as $aj],*] [$[$is $ij],*] [$[$cs $cj],*] [$ls,*] from $ip
    all_goals regular
    all_goals clear_strings
    all_goals first | decide | (simp; done) | solve_parts))

/-- `class_vc` without the solver: the goals it would send to it. -/
macro_rules
  | `(tactic| class_vc_prepare $cls $side $T [$[$as $aj],*] [$[$is $ij],*] [$[$cs $cj],*] [$ls,*] from $ip) => do
    let as : Array Ident := as.map (⟨·.raw⟩)
    let is : Array Ident := is.map (⟨·.raw⟩)
    let aj : Array NumLit := aj.map (⟨·.raw⟩)
    let ij : Array NumLit := ij.map (⟨·.raw⟩)
    let cs : Array Ident := cs.map (⟨·.raw⟩)
    let cj : Array NumLit := cj.map (⟨·.raw⟩)
    -- One tactic, not three splices: consecutive empty splices drop what follows them.
    let mut gens ← `(tactic| skip)
    for a in as, j in aj do
      gens ← `(tactic| ($gens; generalize ρ.nats.getD $j 0 = $a:ident at hside hat ⊢))
    for i in is, j in ij do
      gens ← `(tactic| ($gens; generalize ρ.ips.getD $j LeanBatfish.Ip.zero = $i:ident at hside hat ⊢))
    for c in cs, j in cj do
      let c0 ← `(LeanBatfish.Community.standard 0)
      gens ← `(tactic| ($gens; generalize ρ.comms.getD $j $c0 = $c:ident at hside hat ⊢))
    `(tactic| (
    intro ρ hside r hnet hpre hat
    dsimp only [$cls:ident] at hside hpre hat ⊢
    $gens:tactic
    clear ρ
    rw [show ($T $as* $is* $cs*).imp.remoteIp = $ip from rfl] at hat ⊢
    try simp only [$side:ident, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hside
    try split_ands_at_hyps
    route_cases r
    -- The accessors of a route are unfolded too, so that an interface may use them.
    all_goals try simp only [$ls,*, LeanBatfish.Route.isBgpRoute, LeanBatfish.Route.asPath,
      LeanBatfish.Route.communities, LeanBatfish.Route.localPreference, LeanBatfish.Route.nextHopIp?,
      Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.isSome_some,
      Option.isSome_none, Bool.not_false, Bool.not_true, Bool.and_true, Bool.true_and, Bool.and_false,
      Bool.false_and, Bool.and_eq_true, Bool.not_eq_true',
      Option.some.injEq, forall_eq', exists_eq_left', reduceCtorEq,
      false_and, and_false, exists_false, true_and, and_true, ↓reduceIte,
      Bool.false_eq_true] at hpre hat hnet ⊢
    all_goals try contradiction
    -- Closed facts of the user's definitions, such as `decide (0 ≠ 2)`.
    all_goals try simp only [LeanBatfish.Smt.closedCommunity, LeanBatfish.Smt.closedFilter, ne_eq, Nat.reduceEqDiff,
      Nat.reduceDiv, Nat.reduceMod, Nat.reduceBEq, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceMul,
      beq_self_eq_true, not_false_eq_true, not_true_eq_false, decide_true, decide_false, Bool.decide_eq_true,
      reduceCtorEq, ↓reduceIte, false_implies, implies_true, true_and, and_true] at hpre hnet
    all_goals split_ands_at_hyps
    all_goals subst_written
    all_goals fold_post hQ
    all_goals dsimp only [$T:ident]
    all_goals staged_prepare hQ [$ls,*]
    all_goals ids_as_strings [$as,*]))

/-! ## The command -/

/-- A class being gathered: its first link's residual, identifiers and skeleton, and the
values each identifier takes in the class. -/
structure ClassAcc where
  label : Expr
  hop : Hop
  rep : LinkRes
  ids : Ids
  skel : LinkRes
  /-- The class's links: residual, identifiers, sender and receiver. -/
  members : Array (LinkRes × Ids × Nat × Nat)
  nats : Array (Array Nat)
  ips : Array (Array Ip)
  comms : Array (Array Community) := #[]
  count : Nat := 1
  /-- The sender and the receiver of the class's first link. -/
  first : Nat × Nat := (0, 0)
  deriving Inhabited

/-- A link with its residual, the residual's identifiers and its skeleton. -/
structure Resolved where
  label : Expr
  hop : Hop
  res : LinkRes
  ids : Ids
  skel : LinkRes
  sender : Nat
  receiver : Nat
  deriving Inhabited

/-- The residuals of the links of a table. Links that differ only in their label follow each other in
the usual tables: they share one residual, computed once. -/
def LinkTable.resolved {κ : Type} [ToExpr κ] (t : LinkTable κ) (abstractIds : Bool) : Array Resolved :=
  -- The skeletons need the communities that the policies ask for, of all the links.
  let raw := (t.links.foldl (init := ((#[] : Array Resolved), (none : Option (Bgp.Session × Resolved)))) fun (out, last) l =>
    let fresh : Unit → Resolved := fun _ =>
      let L := resolveHop l.hop t.net (t.cfg l.sender) (t.cfg l.receiver) l.session
      let ρ := if abstractIds then L.ids else {}
      { label := toExpr l.label, hop := l.hop, res := L, ids := ρ, skel := L
        sender := l.sender, receiver := l.receiver }
    let r := match last with
      | some (s, r) =>
        if r.sender == l.sender && r.receiver == l.receiver && r.hop == l.hop &&
            s.localIp == l.session.localIp && s.remoteIp == l.session.remoteIp then
          { r with label := toExpr l.label }
        else fresh ()
      | none => fresh ()
    (out.push r, some (l.session, r))).1
  let same (a b : Resolved) : Bool := a.sender == b.sender && a.receiver == b.receiver && a.hop == b.hop &&
    a.res.imp.remoteIp == b.res.imp.remoteIp && a.res.post.localIp == b.res.post.localIp
  let marks := (raw.foldl (init := ((#[] : Array Community), (none : Option Resolved)))
    fun (acc, last) r => (if last.any (same r) then acc else
      match r.res.impPolicy with
      | some t => t.asked (r.res.exp.asked acc)
      | none => r.res.exp.asked acc, some r)).1
  (raw.foldl (init := ((#[] : Array Resolved), (none : Option Resolved))) fun (out, last) r =>
    let skel := match last with
      | some p => if same r p then p.skel else r.res.skeleton r.ids marks
      | none => r.res.skeleton r.ids marks
    let r := { r with skel }
    (out.push r, some r)).1

syntax (name := linkClassesCmd) "link_classes " ident " : " ident
  (" unfolding " "[" Lean.Parser.Tactic.simpLemma,* "]")? : command

unsafe def evalLinks (tbl : Ident) (abstractIds : Bool) : TermElabM (Array Resolved) := do
  let tyStx ← `(Array LeanBatfish.Staged.Resolved)
  let ty ← elabType tyStx
  let ab : Term ← if abstractIds then `(true) else `(false)
  let e ← elabTermEnsuringType (← `(LeanBatfish.Staged.LinkTable.resolved $tbl $ab)) ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  evalExpr (Array Resolved) ty e

@[implemented_by evalLinks]
opaque evalLinks' (tbl : Ident) (abstractIds : Bool) : TermElabM (Array Resolved)

/-- The class of links with the same label, kind and skeleton: what each identifier's values are,
each once, and as representative the first link. -/
def ClassAcc.ofMembers (c : ClassAcc) (members : Array (LinkRes × Ids × Nat × Nat)) : ClassAcc :=
  match members[0]? with
  | none => c
  | some (rep, ids, first) =>
    { c with
      rep, ids, members, first, count := members.size
      nats := (Array.range ids.nats.size).map fun j =>
        ((members.map (·.2.1.nats[j]!)).qsort (· < ·)).toList.eraseDups.toArray
      ips := (Array.range ids.ips.size).map fun j =>
        ((members.map (·.2.1.ips[j]!.bits.toNat)).qsort (· < ·)).toList.eraseDups.toArray.map
          fun b => ⟨b.toUInt32⟩
      comms := (Array.range ids.comms.size).map fun j =>
        (members.map (·.2.1.comms[j]!)).toList.eraseDups.toArray }

/-- Some identifier differs among the links of the class. -/
def ClassAcc.varies (c : ClassAcc) : Bool := c.nats.any (·.size > 1) || c.ips.any (·.size > 1) || c.comms.any (·.size > 1)

/-- The two halves of a class. -/
def ClassAcc.halves (c : ClassAcc) : Array ClassAcc :=
  let k := c.members.size / 2
  #[c.ofMembers (c.members.extract 0 k), c.ofMembers (c.members.extract k c.members.size)]

/-- The classes of the links: by label, kind and skeleton, in order of first appearance. The
classes of a label are searched from the last one a link of that label fell in. -/
def gatherClasses (links : Array Resolved) : Array ClassAcc :=
  let (_, classes) := links.foldl
    (init := (({} : Std.HashMap (Expr × Hop) (Array Nat)), (#[] : Array ClassAcc)))
    fun (index, classes) l =>
      let cands := index.getD (l.label, l.hop) #[]
      let member := (l.res, l.ids, l.sender, l.receiver)
      match cands.find? fun i => classes[i]!.skel == l.skel with
      | some i =>
        (index, classes.modify i fun c => { c with members := c.members.push member })
      | none =>
        (index.insert (l.label, l.hop) (cands.push classes.size),
          classes.push { label := l.label, hop := l.hop, rep := l.res, ids := l.ids, skel := l.skel
                         nats := #[], ips := #[], members := #[member] })
  classes.map fun c => c.ofMembers c.members

/-- Whether every check holds, evaluated in parallel. -/
def allHold (cs : List (Unit → Bool)) : Bool := (cs.map Task.spawn).all Task.get

theorem holds_of_allHold {cs : List (Unit → Bool)} (h : allHold cs = true) (i : Nat) {c : Unit → Bool}
    (hc : cs[i]? = some c) : c () = true := by
  have hm : Task.spawn c ∈ cs.map Task.spawn := List.mem_map_of_mem (List.mem_of_getElem? hc)
  exact List.all_eq_true.mp h _ hm

@[command_elab linkClassesCmd]
def elabLinkClasses : CommandElab := fun stx => do
  let name := stx[1]
  let tbl : Ident := ⟨stx[3]⟩
  let userLemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) :=
    if stx[4].isNone then #[] else stx[4][2].getSepArgs.map (⟨·⟩)
  let declName := (← getCurrNamespace) ++ name.getId
  let sub (s : String) (i : Nat) : Name := declName ++ Name.mkSimple s!"{s}{i}"
  let abstractIds := smt.classes.ids.get (← getOptions)
  let checked := smt.classes.checked.get (← getOptions)
  let split := smt.classes.split.get (← getOptions)
  let gathered ← liftTermElabM do
    let t0 ← IO.monoMsNow
    let links ← evalLinks' tbl abstractIds
    let t1 ← IO.monoMsNow
    let classes := gatherClasses links
    let t2 ← IO.monoMsNow
    trace[smt.classes] "{links.size} links in {classes.size} classes \
      (residuals {t1 - t0} ms, classes {t2 - t1} ms)"
    return classes
  let t3 ← IO.monoMsNow
  -- The classes still to prove; those the solver does not decide come back in halves.
  let least := smt.classes.min.get (← getOptions)
  let singles (c : ClassAcc) : Array ClassAcc :=
    if split && c.varies && c.count < least then c.members.map fun m => c.ofMembers #[m] else #[c]
  let mut pending := gathered.flatMap singles
  let mut next := 0
  let mut failed := false
  let mut classIds : Array Term := #[]
  let mut okIds : Array Term := #[]
  let mut proved : Array (Name × Expr × Expr) := #[]
  let mut allChecks : Array (Name × Expr) := #[]
  -- The regexes of the classes, each a constant `name.re<k>`.
  let mut regexes : Array Regex := #[]
  while !pending.isEmpty do
   -- For each class the definitions of its label, residual and side condition.
   let start := next
   let current := pending
   pending := #[]
   next := next + current.size
   let regexes0 := regexes
   let (classes, regexes1) ← liftTermElabM do
    let tblE ← elabTerm tbl none
    let tblTy ← whnf (← inferType tblE)
    let κ := tblTy.appArg!
    let mut out : Array (ClassAcc × Array Nat × Array Nat × Array Nat) := #[]
    let mut regexes := regexes0
    let reName (k : Nat) : Name := sub "re" k
    for c in current, i in [start:start + current.size] do
      let natIdx := (List.range c.nats.size).toArray.filter fun j => c.nats[j]!.size > 1
      let ipIdx := (List.range c.ips.size).toArray.filter fun j => c.ips[j]!.size > 1
      let commIdx := (List.range c.comms.size).toArray.filter fun j => c.comms[j]!.size > 1
      trace[smt.classes] "class {i}: label {c.label}, {match c.hop with | .link => "" | .mainRib => "main-RIB, " | .external => "external, " | .export => "export, "}\
        {c.count} links (the first from router {c.first.1} to router {c.first.2}), \
        {natIdx.size} numbers, {ipIdx.size} addresses and {commIdx.size} communities vary"
      let natDecls := natIdx.map fun j =>
        (Name.mkSimple s!"a{j}", fun (_ : Array Expr) => (pure (Lean.mkConst ``Nat) : TermElabM Expr))
      let ipDecls := ipIdx.map fun j =>
        (Name.mkSimple s!"i{j}", fun (_ : Array Expr) => (pure (Lean.mkConst ``Ip) : TermElabM Expr))
      let commDecls := commIdx.map fun j =>
        (Name.mkSimple s!"c{j}", fun (_ : Array Expr) => (pure (Lean.mkConst ``Community) : TermElabM Expr))
      let sideRes := natIdx.map fun j => setRegex (c.nats[j]!.toList.map toString)
      let mut used := c.rep.exp.regexes sideRes
      if let some t := c.rep.impPolicy then used := t.regexes used
      for r in used do
        unless regexes.contains r do
          let n := reName regexes.size
          regexes := regexes.push r
          addAndCompile <| .defnDecl {
            name := n, levelParams := [], type := Lean.mkConst ``Regex, value := toExpr r
            hints := .regular 0, safety := .safe }
      let reE (r : Regex) : Expr := match regexes.idxOf? r with
        | some k => Lean.mkConst (reName k)
        | none => toExpr r
      let (tVal, tTy, sVal, sTy) ← withLocalDeclsD natDecls fun as =>
        withLocalDeclsD ipDecls fun is => withLocalDeclsD commDecls fun cs => do
          let abs : Abs := {
            nat := fun n => (c.ids.nats.idxOf? n).bind fun j => (natIdx.idxOf? j).map (as[·]!)
            ip := fun x => (c.ids.ips.idxOf? x).bind fun j => (ipIdx.idxOf? j).map (is[·]!)
            comm := fun x => (c.ids.comms.idxOf? x).bind fun j => (commIdx.idxOf? j).map (cs[·]!)
            re := reE }
          let body := abs.linkRes c.rep
          let tVal ← mkLambdaFVars (as ++ is ++ cs) body
          let tTy ← mkForallFVars (as ++ is ++ cs) (Lean.mkConst ``LinkRes)
          -- Each number, in decimal, and each community is one of its values in the class.
          let mut side := Lean.mkConst ``Bool.true
          for x in cs.reverse, j in commIdx.reverse do
            let test ← mkDecide (← mkAppM ``Membership.mem #[toExpr c.comms[j]!.toList, x])
            if side.isConstOf ``Bool.true then side := test
            else side ← mkAppM ``and #[test, side]
          for a in as.reverse, re in sideRes.reverse do
            let test ← mkAppM ``Regex.find #[reE re, ← mkAppM ``toString #[a]]
            if side.isConstOf ``Bool.true then side := test
            else side ← mkAppM ``and #[test, side]
          let sVal ← mkLambdaFVars (as ++ cs) side
          let sTy ← mkForallFVars (as ++ cs) (Lean.mkConst ``Bool)
          return (tVal, tTy, sVal, sTy)
      check tVal
      for (n, ty, val) in [(sub "T" i, tTy, tVal), (sub "side" i, sTy, sVal),
          (sub "label" i, κ, c.label)] do
        addAndCompile <| .defnDecl {
          name := n, levelParams := [], type := ty, value := val, hints := .regular 0
          safety := .safe }
        enableRealizationsForConst n
      out := out.push (c, natIdx, ipIdx, commIdx)
    return (out, regexes)
   regexes := regexes1
   -- Each class, and the proof of its verification condition as a job.
   let rho := mkIdent `ρ
   let mut jobs : Array (Name × Term × Syntax × ClassAcc × Term × Term) := #[]
   for (c, natIdx, ipIdx, commIdx) in classes, i in [start:start + classes.size] do
     let tId := mkIdent (sub "T" i)
     let sideId := mkIdent (sub "side" i)
     let labelId := mkIdent (sub "label" i)
     let classId := mkIdent (sub "class" i)
     let okId := mkIdent (sub "ok" i)
     let as := natIdx.map fun j => mkIdent (Name.mkSimple s!"a{j}")
     let is := ipIdx.map fun j => mkIdent (Name.mkSimple s!"i{j}")
     let aj := natIdx.map fun j => Syntax.mkNumLit (toString j)
     let ij := ipIdx.map fun j => Syntax.mkNumLit (toString j)
     let cs := commIdx.map fun j => mkIdent (Name.mkSimple s!"c{j}")
     let cj := commIdx.map fun j => Syntax.mkNumLit (toString j)
     -- `getD`, not `[j]!`: a class is also compared with links that have fewer identifiers
     -- (`LinkTable.covers`), and must not panic on them.
     let natArgs ← natIdx.mapM fun j => `(($rho).nats.getD $(quote j) 0)
     let ipArgs ← ipIdx.mapM fun j => `(($rho).ips.getD $(quote j) LeanBatfish.Ip.zero)
     let commArgs ← commIdx.mapM fun j => `(($rho).comms.getD $(quote j) (LeanBatfish.Community.standard 0))
     let mainStx : Term := match c.hop with
       | .link => mkIdent ``Hop.link
       | .mainRib => mkIdent ``Hop.mainRib
       | .external => mkIdent ``Hop.external
       | .export => mkIdent ``Hop.export
     elabCommand (← `(def $(mkIdent (`_root_ ++ sub "class" i)) :=
       LeanBatfish.Staged.LinkClass.mk $labelId $mainStx
       (fun $rho => $(Syntax.mkApp tId (natArgs ++ ipArgs ++ commArgs)))
       (fun $rho => $(Syntax.mkApp sideId (natArgs ++ commArgs)))))
     -- The address the receiver hears the sender from: a variable, or the class's own.
     let remote := c.rep.imp.remoteIp
     let ipTerm : Term ← match (c.ids.ips.idxOf? remote).bind fun j => ipIdx.idxOf? j with
       | some k => pure (is[k]! : Term)
       | none => `(LeanBatfish.Ip.mk $(quote remote.bits.toNat))
     let lemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) :=
       #[← `(Lean.Parser.Tactic.simpLemma| $tbl:ident),
         ← `(Lean.Parser.Tactic.simpLemma| $labelId:ident)] ++ userLemmas
     let ty ← `(LeanBatfish.Staged.LinkClass.Ok $tbl $classId)
     let tac ← if checked then `(tactic|
         class_vc_checked $classId $sideId $tId [$[$as $aj],*] [$[$is $ij],*] [$[$cs $cj],*] [$lemmas,*]
           from $ipTerm)
       else `(tactic|
         class_vc $classId $sideId $tId [$[$as $aj],*] [$[$is $ij],*] [$[$cs $cj],*] [$lemmas,*] from $ipTerm)
     liftCoreM do trace[smt.classes] "class {i} is proved by: {tac}"
     jobs := jobs.push (sub "ok" i, ty, tac, c, classId, okId)
   -- The classes are proved in parallel, each from the environment as it is now: a proof that
   -- is elaborated as a theorem of its own waits for the theorems before it whenever it loads a
   -- solver lowering, so that the classes would be proved one after the other.
   let prove (job : Name × Term × Syntax × ClassAcc × Term × Term) :
       CoreM (Except MessageData (Expr × Expr × Array Declaration × Array (Name × Expr)) × MessageLog) := do
     Core.resetMessageLog
     let env0 ← getEnv
     -- A class that can be split is not worth the solvers' longer limits.
     let quick (o : Options) : Options :=
       if split && job.2.2.2.1.varies then LeanBatfish.Smt.smt.solve.long.set o 0 else o
     let r : Except MessageData (Expr × Expr × Array Declaration × Array (Name × Expr)) ← withOptions quick <| try
         let (ty, pf, checks) ← (Term.TermElabM.run' (ctx := { declName? := some job.1 }) do
           let ty ← instantiateMVars (← Term.elabType job.2.1)
           let mvar ← mkFreshExprSyntheticOpaqueMVar ty
           let gs ← Term.withoutErrToSorry <|
             Tactic.run mvar.mvarId! (Tactic.withoutRecover (Tactic.evalTactic job.2.2.1))
           -- The checks of the string procedure become theorems, proved together later.
           let mut checks : Array (Name × Expr) := #[]
           for g in gs do
             let gty ← instantiateMVars (← g.getType)
             let some (_, c, rhs) := gty.eq? | throwError "{job.1}: unsolved goals {gs}"
             unless rhs.isConstOf ``Bool.true && !c.hasFVar && !c.hasExprMVar do
               throwError "{job.1}: unsolved goals {gs}"
             let n ← match checks.find? (·.2 == c) with
               | some (n, _) => pure n
               | none =>
                 let n := job.1 ++ Name.mkSimple s!"check{checks.size}"
                 checks := checks.push (n, c)
                 pure n
             g.assign (Lean.mkConst n)
           return (ty, ← instantiateMVars mvar, checks)).run'
         -- The auxiliary declarations the proof made (`simp`'s lemmas), which this
         -- environment has and the command's does not: they go back with the proof.
         let env ← getEnv
         let mut aux : Array Declaration := #[]
         let mut seen : NameSet := {}
         let mut todo := pf.getUsedConstants.toList
         while !todo.isEmpty do
           let n := todo.head!
           todo := todo.tail!
           if seen.contains n || env0.contains n || checks.any (·.1 == n) then continue
           seen := seen.insert n
           let info? ← try some <$> getConstInfo n catch _ => pure none
           match info? with
           | some (.thmInfo t) =>
             aux := aux.push (.thmDecl { name := n, levelParams := t.levelParams, type := t.type
                                         value := t.value })
             todo := t.value.getUsedConstants.toList ++ t.type.getUsedConstants.toList ++ todo
           | some (.defnInfo d) =>
             aux := aux.push (.defnDecl { name := n, levelParams := d.levelParams, type := d.type
                                          value := d.value, hints := d.hints, safety := d.safety })
             todo := d.value.getUsedConstants.toList ++ d.type.getUsedConstants.toList ++ todo
           | some (.axiomInfo a) =>
             -- The axiom `native_decide` made for a check it ran.
             aux := aux.push (.axiomDecl { name := n, levelParams := a.levelParams, type := a.type
                                           isUnsafe := a.isUnsafe })
             todo := a.type.getUsedConstants.toList ++ todo
           | _ => throwError "{job.1}: the proof uses {n}, which cannot be carried over"
         pure (.ok (ty, pf, aux.reverse, checks))
       catch e => pure (.error e.toMessageData)
     -- Traces are otherwise lost with the job.
     addTraceAsMessages
     -- The messages as text: in their other form they keep the job's environment.
     let msgs ← (← Core.getMessageLog).toArray.mapM fun m => do
       return { m with data := toMessageData (← m.data.toString) }
     let r : Except MessageData (Expr × Expr × Array Declaration × Array (Name × Expr)) ← match r with
       | .ok r => pure (Except.ok r)
       | .error e => pure (Except.error (toMessageData (← e.toString)))
     return (r, msgs.foldl (·.add ·) {})
   -- Each job gets name generators of its own, so that auxiliary declarations do not clash.
   -- As many at a time as there are processors, on threads of their own: jobs that wait for a solver's slot on the
   -- threads of the pool would leave none for the tasks that the running solvers' calls wait for.
   let acts ← jobs.mapM fun _ => liftCoreM <| Core.wrapAsync (cancelTk? := none) prove
   let promises ← jobs.mapM fun _ => (IO.Promise.new : BaseIO (IO.Promise (Except Exception
     (Except MessageData (Expr × Expr × Array Declaration × Array (Name × Expr)) × MessageLog))))
   let counter ← IO.mkRef 0
   let finished ← IO.mkRef 0
   let verbose ← liftCoreM <| isTracingEnabledFor `smt.classes
   let worker : BaseIO Unit := do
     let mut going := true
     while going do
       let k ← counter.modifyGet fun k => (k, k + 1)
       match jobs[k]?, acts[k]?, promises[k]? with
       | some job, some act, some promise =>
         let t ← IO.monoMsNow
         promise.resolve (← (act job).toBaseIO)
         let now ← IO.monoMsNow
         -- Written at once, from outside the command's own thread, whose output Lean keeps until it ends.
         if verbose && now - t > 30000 then
           discard <| (IO.eprintln s!"link_classes: {job.1} took {(now - t) / 1000} s").toBaseIO
         let n ← finished.modifyGet fun n => (n + 1, n + 1)
         if verbose && n % 100 == 0 then
           discard <| (IO.eprintln s!"link_classes: {n} of {jobs.size} classes done, {(now - t3) / 1000} s").toBaseIO
       | _, _, _ => going := false
   for _ in [0:min jobs.size LeanBatfish.Smt.processorCount] do
     discard <| BaseIO.asTask worker (prio := .dedicated)
   let tasks := promises.map (·.result!)
   for task in tasks, job in jobs do
     let result := task.get
     match result with
     | .ok (r, msgs) =>
       modify fun st => { st with messages := st.messages ++ msgs }
       match r with
       | .ok (ty, pf, aux, checks) =>
         liftCoreM do
           for d in aux do
             unless d.getNames.all (← getEnv).contains do addDecl d
         -- Added once the checks are proved.
         proved := proved.push (job.1, ty, pf)
         allChecks := allChecks ++ checks
         classIds := classIds.push job.2.2.2.2.1
         okIds := okIds.push job.2.2.2.2.2
       | .error e =>
         let c := job.2.2.2.1
         if split && c.varies then
           liftCoreM do trace[smt.classes] "{job.1} is not decided for its {c.count} links together: split"
           pending := pending ++ c.halves.flatMap singles
         else
           logError m!"{job.1} (router {c.first.1} to router {c.first.2}): {e}"
           failed := true
     | .error e =>
       logException e
       failed := true
  if failed then
    throwError "link_classes: the verification conditions of some classes are not proved"
  let t4 ← IO.monoMsNow
  -- The checks of all the classes, by one evaluation, and then the classes' theorems.
  unless allChecks.isEmpty do
    let mut index : Std.HashMap Expr Nat := {}
    let mut distinct : Array Expr := #[]
    for (_, c) in allChecks do
      unless index.contains c do
        index := index.insert c distinct.size
        distinct := distinct.push c
    let checkTy := mkForall `u .default (Lean.mkConst ``Unit) (Lean.mkConst ``Bool)
    let fns := distinct.map fun c => mkLambda `u .default (Lean.mkConst ``Unit) c
    -- In lists of 64: the kernel walks along a list to a check, for each one.
    let chunk := 64
    for k in [0:(fns.size + chunk - 1) / chunk] do
      let checksName := declName ++ Name.mkSimple s!"checks{k}"
      let part := fns.extract (k * chunk) ((k + 1) * chunk)
      let checksList := part.foldr (mkApp3 (Lean.mkConst ``List.cons [Level.zero]) checkTy)
        (mkApp (Lean.mkConst ``List.nil [Level.zero]) checkTy)
      liftTermElabM do addAndCompile <| .defnDecl {
        name := checksName, levelParams := [], type := mkApp (Lean.mkConst ``List [Level.zero]) checkTy
        value := checksList, hints := .abbrev, safety := .safe }
      let okName := mkIdent (`_root_ ++ declName ++ Name.mkSimple s!"checks{k}_ok")
      elabCommand (← `(theorem $okName : LeanBatfish.Staged.allHold $(mkIdent checksName) = true := by native_decide))
    liftCoreM do
      for (n, c) in allChecks do
        let i := index[c]!
        let hc := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (mkApp (Lean.mkConst ``Option [Level.zero]) checkTy)
          (mkApp2 (Lean.mkConst ``Option.some [Level.zero]) checkTy fns[i]!)
        let pf := mkAppN (Lean.mkConst ``holds_of_allHold)
          #[Lean.mkConst (declName ++ Name.mkSimple s!"checks{i / chunk}"),
            Lean.mkConst (declName ++ Name.mkSimple s!"checks{i / chunk}_ok"), mkNatLit (i % chunk), fns[i]!, hc]
        addDecl <| .thmDecl { name := n, levelParams := [], value := pf
                              type := mkApp3 (Lean.mkConst ``Eq [Level.one]) (Lean.mkConst ``Bool) c (Lean.mkConst ``Bool.true) }
    let t ← IO.monoMsNow
    liftCoreM do trace[smt.classes] "{distinct.size} checks about strings ({t - t4} ms, and their evaluation in the background)"
  liftCoreM do
    for (n, ty, pf) in proved do addDecl <| .thmDecl { name := n, levelParams := [], type := ty, value := pf }
  let t5 ← IO.monoMsNow
  liftCoreM do
    trace[smt.classes] "{okIds.size} classes proved in {t5 - t3} ms (conditions {t4 - t3} ms)"
  -- The list of the classes and the proof about it are as deep as there are classes.
  let classesId := mkIdent (declName ++ `classes)
  let allOkId := mkIdent (declName ++ `classesOk)
  elabCommand (← `(set_option maxRecDepth 1000000 in def $(mkIdent (`_root_ ++ declName ++ `classes)) := [$classIds,*]))
  elabCommand (← `(set_option maxRecDepth 1000000 in theorem $(mkIdent (`_root_ ++ declName ++ `classesOk)) :
      LeanBatfish.Staged.ClassesOk $tbl $classesId :=
    ⟨$okIds,*, trivial⟩))
  if smt.classes.check.get (← getOptions) then
    elabCommand (← `(set_option maxRecDepth 1000000 in theorem $(⟨name⟩):ident : ∀ l ∈ ($tbl).links, ($tbl).Vc l :=
      LeanBatfish.Staged.LinkTable.vc_of_classes $tbl $classesId $allOkId (by native_decide)))
  else
    elabCommand (← `(set_option maxRecDepth 1000000 in theorem $(⟨name⟩):ident
        (h : LeanBatfish.Staged.LinkTable.covered $tbl $classesId = true) :
        ∀ l ∈ ($tbl).links, ($tbl).Vc l :=
      LeanBatfish.Staged.LinkTable.vc_of_classes $tbl $classesId $allOkId h))
  let t6 ← IO.monoMsNow
  liftCoreM do trace[smt.classes] "every link is of a class: {t6 - t5} ms"

end LeanBatfish.Staged
