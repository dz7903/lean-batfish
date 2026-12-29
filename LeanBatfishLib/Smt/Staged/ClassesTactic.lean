import LeanBatfishLib.Smt.Staged.Classes
import LeanBatfishLib.Smt.Staged.Tactic
import LeanBatfishLib.Smt.RegularTactic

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
   decimal strings (`ids_as_strings`). The classes are proved in parallel.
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

register_option smt.classes.split : Bool := {
  defValue := true
  descr := "`link_classes`: split a class whose condition the solver does not decide into two halves, \
    down to single links, whose identifiers are literals; only a link that fails on its own is an \
    error"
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

def act (a : Abs) : Act → Expr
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

/-- Prove the verification condition of a class, `LinkClass.Ok table cls`. `T` and `side` are
the class's residual and condition as functions of its identifiers, `as` and `is` the numbers
and addresses among them (variables to introduce, with their positions in `Ids`), and `ip` the
address the receiver hears the sender from. `ls` unfolds the table, the label and the user's
definitions in the precondition and the postcondition. -/
syntax "class_vc_prepare " ident ident ident " [" (ident num),* "]" " [" (ident num),* "]"
  " [" Lean.Parser.Tactic.simpLemma,* "]" " from " term : tactic
syntax "class_vc " ident ident ident " [" (ident num),* "]" " [" (ident num),* "]"
  " [" Lean.Parser.Tactic.simpLemma,* "]" " from " term : tactic

syntax "class_vc_checked " ident ident ident " [" (ident num),* "]" " [" (ident num),* "]"
  " [" Lean.Parser.Tactic.simpLemma,* "]" " from " term : tactic

macro_rules
  | `(tactic| class_vc $cls $side $T [$[$as $aj],*] [$[$is $ij],*] [$ls,*] from $ip) =>
    `(tactic| (
    class_vc_prepare $cls $side $T [$[$as $aj],*] [$[$is $ij],*] [$ls,*] from $ip
    all_goals solve_vc))

/-- `class_vc` without trusting the solver for strings: `regular` decides the facts about
regexes, and what is left, which mentions no string, is closed by `decide`, `simp` or
`crush`. -/
macro_rules
  | `(tactic| class_vc_checked $cls $side $T [$[$as $aj],*] [$[$is $ij],*] [$ls,*] from $ip) =>
    `(tactic| (
    class_vc_prepare $cls $side $T [$[$as $aj],*] [$[$is $ij],*] [$ls,*] from $ip
    all_goals regular
    all_goals clear_strings
    all_goals first | decide | (simp; done) | solve_vc))

/-- `class_vc` without the solver: the goals it would send to it. -/
macro_rules
  | `(tactic| class_vc_prepare $cls $side $T [$[$as $aj],*] [$[$is $ij],*] [$ls,*] from $ip) =>
    let as : Array Ident := as.map (⟨·.raw⟩)
    let is : Array Ident := is.map (⟨·.raw⟩)
    let aj : Array NumLit := aj.map (⟨·.raw⟩)
    let ij : Array NumLit := ij.map (⟨·.raw⟩)
    `(tactic| (
    intro ρ hside r hnet hpre hat
    dsimp only [$cls:ident] at hside hpre hat ⊢
    $[generalize ρ.nats.getD $aj 0 = $as:ident at hside hat ⊢]*
    $[generalize ρ.ips.getD $ij LeanBatfish.Ip.zero = $is:ident at hside hat ⊢]*
    clear ρ
    rw [show ($T $as* $is*).imp.remoteIp = $ip from rfl] at hat ⊢
    try simp only [$side:ident, Bool.and_eq_true] at hside
    try split_ands_at_hyps
    route_cases r
    all_goals simp only [$ls,*, Option.some.injEq, forall_eq', exists_eq_left', reduceCtorEq,
      false_and, and_false, exists_false, true_and, and_true, ↓reduceIte,
      Bool.false_eq_true] at hpre hat hnet ⊢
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
  count : Nat := 1
  /-- The sender and the receiver of the class's first link. -/
  first : Nat × Nat := (0, 0)
  deriving Inhabited

syntax (name := linkClassesCmd) "link_classes " ident " : " ident
  (" unfolding " "[" Lean.Parser.Tactic.simpLemma,* "]")? : command

unsafe def evalLinks (tbl : Ident) : TermElabM (Array (Expr × Hop × LinkRes × Nat × Nat)) := do
  let tyStx ← `(Array (Lean.Expr × LeanBatfish.Staged.Hop × LeanBatfish.Staged.LinkRes × Nat × Nat))
  let ty ← elabType tyStx
  let stx ← `(($tbl).links.toArray.map fun l =>
    (Lean.toExpr l.label, l.hop,
      LeanBatfish.Staged.resolveHop l.hop ($tbl).net (($tbl).cfg l.sender) (($tbl).cfg l.receiver)
        l.session, l.sender, l.receiver))
  let e ← elabTermEnsuringType stx ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  evalExpr (Array (Expr × Hop × LinkRes × Nat × Nat)) ty e

@[implemented_by evalLinks]
opaque evalLinks' (tbl : Ident) : TermElabM (Array (Expr × Hop × LinkRes × Nat × Nat))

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
          fun b => ⟨b.toUInt32⟩ }

/-- Some identifier differs among the links of the class. -/
def ClassAcc.varies (c : ClassAcc) : Bool := c.nats.any (·.size > 1) || c.ips.any (·.size > 1)

/-- The two halves of a class. -/
def ClassAcc.halves (c : ClassAcc) : Array ClassAcc :=
  let k := c.members.size / 2
  #[c.ofMembers (c.members.extract 0 k), c.ofMembers (c.members.extract k c.members.size)]

/-- The classes of the links: by label, kind and skeleton, in order of first appearance. The
classes of a label are searched from the last one a link of that label fell in. -/
def gatherClasses (abstractIds : Bool) (links : Array (Expr × Hop × LinkRes × Nat × Nat)) :
    Array ClassAcc :=
  let (_, classes) := links.foldl
    (init := (({} : Std.HashMap (Expr × Hop) (Array Nat)), (#[] : Array ClassAcc)))
    fun (index, classes) (label, hop, L, sender, receiver) =>
      let ρ := if abstractIds then L.ids else {}
      let skel := L.skeleton ρ
      let cands := index.getD (label, hop) #[]
      match cands.find? fun i => classes[i]!.skel == skel with
      | some i =>
        (index, classes.modify i fun c => { c with
          members := c.members.push (L, ρ, sender, receiver) })
      | none =>
        (index.insert (label, hop) (cands.push classes.size),
          classes.push { label, hop, rep := L, ids := ρ, skel, nats := #[], ips := #[]
                         members := #[(L, ρ, sender, receiver)] })
  classes.map fun c => c.ofMembers c.members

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
    let links ← evalLinks' tbl
    let t1 ← IO.monoMsNow
    let classes := gatherClasses abstractIds links
    let t2 ← IO.monoMsNow
    trace[smt.classes] "{links.size} links in {classes.size} classes \
      (residuals {t1 - t0} ms, classes {t2 - t1} ms)"
    return classes
  let t3 ← IO.monoMsNow
  -- The classes still to prove; those the solver does not decide come back in halves.
  let mut pending := gathered
  let mut next := 0
  let mut failed := false
  let mut classIds : Array Term := #[]
  let mut okIds : Array Term := #[]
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
    let mut out : Array (ClassAcc × Array Nat × Array Nat) := #[]
    let mut regexes := regexes0
    let reName (k : Nat) : Name := sub "re" k
    for c in current, i in [start:start + current.size] do
      let natIdx := (List.range c.nats.size).toArray.filter fun j => c.nats[j]!.size > 1
      let ipIdx := (List.range c.ips.size).toArray.filter fun j => c.ips[j]!.size > 1
      trace[smt.classes] "class {i}: label {c.label}, {match c.hop with | .link => "" | .mainRib => "main-RIB, " | .external => "external, "}\
        {c.count} links (the first from router {c.first.1} to router {c.first.2}), \
        {natIdx.size} numbers and {ipIdx.size} addresses vary"
      let natDecls := natIdx.map fun j =>
        (Name.mkSimple s!"a{j}", fun (_ : Array Expr) => (pure (Lean.mkConst ``Nat) : TermElabM Expr))
      let ipDecls := ipIdx.map fun j =>
        (Name.mkSimple s!"i{j}", fun (_ : Array Expr) => (pure (Lean.mkConst ``Ip) : TermElabM Expr))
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
        withLocalDeclsD ipDecls fun is => do
          let abs : Abs := {
            nat := fun n => (c.ids.nats.idxOf? n).bind fun j => (natIdx.idxOf? j).map (as[·]!)
            ip := fun x => (c.ids.ips.idxOf? x).bind fun j => (ipIdx.idxOf? j).map (is[·]!)
            re := reE }
          let body := abs.linkRes c.rep
          let tVal ← mkLambdaFVars (as ++ is) body
          let tTy ← mkForallFVars (as ++ is) (Lean.mkConst ``LinkRes)
          -- Each number, in decimal, is one of its values in the class.
          let mut side := Lean.mkConst ``Bool.true
          for a in as.reverse, re in sideRes.reverse do
            let test ← mkAppM ``Regex.find #[reE re, ← mkAppM ``toString #[a]]
            if side.isConstOf ``Bool.true then side := test
            else side ← mkAppM ``and #[test, side]
          let sVal ← mkLambdaFVars as side
          let sTy ← mkForallFVars as (Lean.mkConst ``Bool)
          return (tVal, tTy, sVal, sTy)
      check tVal
      for (n, ty, val) in [(sub "T" i, tTy, tVal), (sub "side" i, sTy, sVal),
          (sub "label" i, κ, c.label)] do
        addAndCompile <| .defnDecl {
          name := n, levelParams := [], type := ty, value := val, hints := .regular 0
          safety := .safe }
        enableRealizationsForConst n
      out := out.push (c, natIdx, ipIdx)
    return (out, regexes)
   regexes := regexes1
   -- Each class, and the proof of its verification condition as a job.
   let rho := mkIdent `ρ
   let mut jobs : Array (Name × Term × Syntax × ClassAcc × Term × Term) := #[]
   for (c, natIdx, ipIdx) in classes, i in [start:start + classes.size] do
     let tId := mkIdent (sub "T" i)
     let sideId := mkIdent (sub "side" i)
     let labelId := mkIdent (sub "label" i)
     let classId := mkIdent (sub "class" i)
     let okId := mkIdent (sub "ok" i)
     let as := natIdx.map fun j => mkIdent (Name.mkSimple s!"a{j}")
     let is := ipIdx.map fun j => mkIdent (Name.mkSimple s!"i{j}")
     let aj := natIdx.map fun j => Syntax.mkNumLit (toString j)
     let ij := ipIdx.map fun j => Syntax.mkNumLit (toString j)
     -- `getD`, not `[j]!`: a class is also compared with links that have fewer identifiers
     -- (`LinkTable.covers`), and must not panic on them.
     let natArgs ← natIdx.mapM fun j => `(($rho).nats.getD $(quote j) 0)
     let ipArgs ← ipIdx.mapM fun j => `(($rho).ips.getD $(quote j) LeanBatfish.Ip.zero)
     let mainStx : Term := match c.hop with
       | .link => mkIdent ``Hop.link
       | .mainRib => mkIdent ``Hop.mainRib
       | .external => mkIdent ``Hop.external
     elabCommand (← `(def $(mkIdent (`_root_ ++ sub "class" i)) :=
       LeanBatfish.Staged.LinkClass.mk $labelId $mainStx
       (fun $rho => $(Syntax.mkApp tId (natArgs ++ ipArgs)))
       (fun $rho => $(Syntax.mkApp sideId natArgs))))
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
         class_vc_checked $classId $sideId $tId [$[$as $aj],*] [$[$is $ij],*] [$lemmas,*]
           from $ipTerm)
       else `(tactic|
         class_vc $classId $sideId $tId [$[$as $aj],*] [$[$is $ij],*] [$lemmas,*] from $ipTerm)
     liftCoreM do trace[smt.classes] "class {i} is proved by: {tac}"
     jobs := jobs.push (sub "ok" i, ty, tac, c, classId, okId)
   -- The classes are proved in parallel, each from the environment as it is now: a proof that
   -- is elaborated as a theorem of its own waits for the theorems before it whenever it loads a
   -- solver lowering, so that the classes would be proved one after the other.
   let prove (job : Name × Term × Syntax × ClassAcc × Term × Term) :
       CoreM (Except MessageData (Expr × Expr × Array Declaration) × MessageLog) := do
     Core.resetMessageLog
     let env0 ← getEnv
     -- A class that can be split is not worth the solvers' longer limits.
     let quick (o : Options) : Options :=
       if split && job.2.2.2.1.varies then LeanBatfish.Smt.smt.solve.long.set o 0 else o
     let r ← withOptions quick <| try
         let (ty, pf) ← (Term.TermElabM.run' (ctx := { declName? := some job.1 }) do
           let ty ← instantiateMVars (← Term.elabType job.2.1)
           let mvar ← mkFreshExprSyntheticOpaqueMVar ty
           let gs ← Term.withoutErrToSorry <|
             Tactic.run mvar.mvarId! (Tactic.withoutRecover (Tactic.evalTactic job.2.2.1))
           unless gs.isEmpty do
             throwError "{job.1}: unsolved goals {gs}"
           return (ty, ← instantiateMVars mvar)).run'
         -- The auxiliary declarations the proof made (`simp`'s lemmas), which this
         -- environment has and the command's does not: they go back with the proof.
         let env ← getEnv
         let mut aux : Array Declaration := #[]
         let mut seen : NameSet := {}
         let mut todo := pf.getUsedConstants.toList
         while !todo.isEmpty do
           let n := todo.head!
           todo := todo.tail!
           if seen.contains n || env0.contains n then continue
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
         pure (.ok (ty, pf, aux.reverse))
       catch e => pure (.error e.toMessageData)
     return (r, ← Core.getMessageLog)
   -- Each job gets name generators of its own, so that auxiliary declarations do not clash.
   let tasks ← jobs.mapM fun job => do
     let act ← liftCoreM <| Core.wrapAsync (cancelTk? := none) prove
     (act job).asTask
   for task in tasks, job in jobs do
     match task.get with
     | .ok (r, msgs) =>
       modify fun st => { st with messages := st.messages ++ msgs }
       match r with
       | .ok (ty, pf, aux) =>
         liftCoreM do
           for d in aux do
             unless d.getNames.all (← getEnv).contains do addDecl d
           addDecl <| .thmDecl { name := job.1, levelParams := [], type := ty, value := pf }
         classIds := classIds.push job.2.2.2.2.1
         okIds := okIds.push job.2.2.2.2.2
       | .error e =>
         let c := job.2.2.2.1
         if split && c.varies then
           liftCoreM do trace[smt.classes] "{job.1} is not decided for its {c.count} links together: split"
           pending := pending ++ c.halves
         else
           logError m!"{job.1} (router {c.first.1} to router {c.first.2}): {e}"
           failed := true
     | .error e =>
       logException e
       failed := true
  if failed then
    throwError "link_classes: the verification conditions of some classes are not proved"
  let t5 ← IO.monoMsNow
  liftCoreM do
    trace[smt.classes] "{okIds.size} classes proved in {t5 - t3} ms"
  let classesId := mkIdent (declName ++ `classes)
  let allOkId := mkIdent (declName ++ `classesOk)
  elabCommand (← `(def $(mkIdent (`_root_ ++ declName ++ `classes)) := [$classIds,*]))
  elabCommand (← `(theorem $(mkIdent (`_root_ ++ declName ++ `classesOk)) :
      LeanBatfish.Staged.ClassesOk $tbl $classesId :=
    ⟨$okIds,*, trivial⟩))
  if smt.classes.check.get (← getOptions) then
    elabCommand (← `(theorem $(⟨name⟩):ident : ∀ l ∈ ($tbl).links, ($tbl).Vc l :=
      LeanBatfish.Staged.LinkTable.vc_of_classes $tbl $classesId $allOkId (by native_decide)))
  else
    elabCommand (← `(theorem $(⟨name⟩):ident
        (h : LeanBatfish.Staged.LinkTable.covered $tbl $classesId = true) :
        ∀ l ∈ ($tbl).links, ($tbl).Vc l :=
      LeanBatfish.Staged.LinkTable.vc_of_classes $tbl $classesId $allOkId h))

end LeanBatfish.Staged
