import LeanBatfishLib

/-!
# Routing policies of a small fragment, evaluated on what they read

The policies of the fat tree use a small fragment of the policy language: `If`, `Conjunction`,
calls of other policies, matches of the route's own communities against named community lists
(`has(is c)` or an ACL of such lines), matches of the network against named prefix lists,
setting the local preference, the metric, or adding literal communities, and static
statements. On this fragment, a policy reads the route only through the membership of
communities (`ν`) and the prefix lists its network matches (`π`), and writes the output route
through a list of effects.

`ab c ν π fuel` evaluates the fragment from `ν` and `π` only; `ab_sound` says that the
interpreter agrees with it.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Policy

/-! ## Loops as list recursion -/

def execAllL (fuel : Nat) : List Statement → PolicyM (Option Result)
  | [] => pure none
  | st :: sts => do
    let r ← exec fuel st
    if r.exit || r.ret then pure (some r) else execAllL fuel sts

theorem execAll_eq (fuel : Nat) (stmts : Array Statement) :
    execAll (fuel + 1) stmts = execAllL fuel stmts.toList := by
  rw [execAll, ← Array.forIn_toList]
  generalize stmts.toList = l
  induction l with
  | nil => simp [execAllL]
  | cons a l ih =>
    simp only [List.forIn_cons, execAllL, bind_assoc]
    congr 1; funext r
    split
    · simp
    · simp only [pure_bind]; exact ih

def callL (fuel : Nat) : List Statement → PolicyM Result
  | [] => do return { fallThrough := true, value := (← get).defaultAction }
  | st :: sts => do
    let r ← exec fuel st
    if r.exit then pure r
    else if r.ret then pure { r with ret := false }
    else callL fuel sts

theorem callPolicy_eq (fuel : Nat) (p : RoutingPolicy) :
    callPolicy (fuel + 1) p = callL fuel p.statements.toList := by
  rw [callPolicy, ← Array.forIn_toList]
  generalize p.statements.toList = l
  induction l with
  | nil => simp [callL]
  | cons a l ih =>
    simp only [List.forIn_cons, callL, bind_assoc]
    congr 1; funext r
    split
    · simp
    · split
      · simp
      · simp only [pure_bind]; exact ih

def conjL (fuel : Nat) : List BooleanExpr → PolicyM Result
  | [] => pure { value := true }
  | e :: es => do
    let r ← eval fuel e
    if r.exit then pure r
    else if !r.value then pure { r with ret := false }
    else conjL fuel es

theorem conj_eq (fuel : Nat) (es : Array BooleanExpr) :
    eval (fuel + 1) (.conjunction es) = conjL fuel es.toList := by
  rw [eval, ← Array.forIn_toList]
  generalize es.toList = l
  induction l with
  | nil => simp [conjL]
  | cons a l ih =>
    simp only [List.forIn_cons, conjL, bind_assoc]
    congr 1; funext r
    split
    · simp
    · split
      · simp
      · simp only [pure_bind]; exact ih

end FatTree.Exits.K40.Trial

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Policy

/-! ## The evaluation from what a policy reads -/

/-- What a policy of the fragment writes. -/
inductive Eff
  | lp (v : Int)
  | med (v : Int)
  | comm (cs : Array Community)
  | weight (w : Int)
  | origin (o : OriginType)

/-- The communities `union [input, literal cs]` gives on the input `input`. -/
def addComms (input : CommunitySet) (cs : Array Community) : CommunitySet :=
  .ofArray (#[input, CommunitySet.ofArray cs].foldl (· ++ ·.toArray) #[])

def applyEff (orig : CommunitySet) (o : Route) : Eff → Route
  | .lp v => o.modifyBgp ({ · with localPreference := toU32 v })
  | .med v => { o with metric := v.toNat }
  | .comm cs => o.modifyBgp ({ · with communities := addComms orig cs })
  | .weight w => o.modifyBgp ({ · with weight := toU32 w })
  | .origin og => o.modifyBgp ({ · with originType := og })

def applyEffs (orig : CommunitySet) (o : Route) (es : List Eff) : Route :=
  es.foldl (applyEff orig) o

/-- A community-set match of the fragment, on the membership `ν`. -/
def csmAb (ν : Community → Bool) : CommunitySetMatchExpr → Option Bool
  | .hasCommunity (.is c) => some (ν c)
  | .acl lines =>
    if lines.all fun l => l.1 == .permit && (match l.2 with | .hasCommunity (.is _) => true | _ => false)
    then some (lines.any fun l => match l.2 with | .hasCommunity (.is c) => ν c | _ => false)
    else none
  | _ => none

def staticAb : StaticStatementType → Option Result
  | .exitAccept => some { exit := true, value := true }
  | .exitReject => some { exit := true, value := false }
  | .returnFalse => some { ret := true, value := false }
  | .returnTrue => some { ret := true, value := true }
  | .returnLocalDefaultAction => some { ret := true, value := false }
  | _ => none

def seqAll (ex : Statement → Option (Result × List Eff)) :
    List Statement → List Eff → Option (Option Result × List Eff)
  | [], acc => some (none, acc)
  | st :: sts, acc => do
    let (r, e) ← ex st
    if r.exit || r.ret then some (some r, acc ++ e) else seqAll ex sts (acc ++ e)

def seqCall (ex : Statement → Option (Result × List Eff)) :
    List Statement → List Eff → Option (Result × List Eff)
  | [], acc => some ({ fallThrough := true, value := false }, acc)
  | st :: sts, acc => do
    let (r, e) ← ex st
    if r.exit then some (r, acc ++ e)
    else if r.ret then some ({ r with ret := false }, acc ++ e)
    else seqCall ex sts (acc ++ e)

def seqConj (ev : BooleanExpr → Option (Result × List Eff)) :
    List BooleanExpr → List Eff → Option (Result × List Eff)
  | [], acc => some ({ value := true }, acc)
  | e :: es, acc => do
    let (r, f) ← ev e
    if r.exit then some (r, acc ++ f)
    else if !r.value then some ({ r with ret := false }, acc ++ f)
    else seqConj ev es (acc ++ f)

structure AbF where
  all : Array Statement → Option (Option Result × List Eff)
  call : RoutingPolicy → Option (Result × List Eff)
  exec : Statement → Option (Result × List Eff)
  eval : BooleanExpr → Option (Result × List Eff)

def isAddLiteral : CommunitySetExpr → Option (Array Community)
  | .union es => match es.toList with
    | [.input, .literal cs] => some cs
    | _ => none
  | _ => none

def ab (c : Configuration) (ν : Community → Bool) (π : BooleanExpr → Bool) : Nat → AbF
  | 0 => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
  | n + 1 =>
    let p := ab c ν π n
    { all := fun stmts => seqAll p.exec stmts.toList []
      call := fun pol => seqCall p.exec pol.statements.toList []
      exec := fun st => match st with
        | .static t => (staticAb t).map (·, [])
        | .ifThen g ts fs => do
          let (gr, e1) ← p.eval g
          if gr.exit then some (gr, e1) else do
            let (o, e2) ← p.all (if gr.value then ts else fs)
            some (o.getD { fallThrough := true }, e1 ++ e2)
        | .traceable inner => do
          let (o, e) ← p.all inner
          some (o.getD { fallThrough := true }, e)
        | .setLocalPreference (.literal v) => some ({}, [.lp v])
        | .setMetric (.literal v) => some ({}, [.med v])
        | .setCommunities e => (isAddLiteral e).map fun cs => ({}, [.comm cs])
        | .setWeight w => some ({}, [.weight w])
        | .setOrigin o => some ({}, [.origin o])
        | _ => none
      eval := fun e => match e with
        | .static .true => some ({ value := true }, [])
        | .static .false => some ({ value := false }, [])
        | .call name => match c.routingPolicies.find? name with
          | some pol => (p.call pol).map fun (r, f) => ({ r with ret := false }, f)
          | none => none
        | .conjunction es => seqConj p.eval es.toList []
        | .matchCommunities .input (.reference n) =>
          match c.communitySetMatchExprs.find? n with
          | some m => (csmAb ν m).map fun b => ({ value := b }, [])
          | none => none
        | .matchPrefixSet (.named n) => match c.routeFilterLists.find? n with
          | some _ => some ({ value := π (.matchPrefixSet (.named n)) }, [])
          | none => none
        | .matchPrefixSet (.explicit sp) => some ({ value := π (.matchPrefixSet (.explicit sp)) }, [])
        | .matchProtocol ps => some ({ value := π (.matchProtocol ps) }, [])
        | .not e => (p.eval e).map fun (r, f) => (if r.exit then r else { value := !r.value }, f)
        | _ => none }

end FatTree.Exits.K40.Trial

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Policy

/-! ## Soundness -/

theorem run_bind {α β : Type} (x : PolicyM α) (f : α → PolicyM β) (ctx : Context) (s : State) :
    ((x >>= f).run ctx).run s = match (x.run ctx).run s with
      | .ok (a, s') => ((f a).run ctx).run s'
      | .error e => .error e := by
  simp only [bind, ReaderT.bind, ReaderT.run, StateT.bind, StateT.run, Except.bind]
  rcases x ctx s with _ | ⟨a, s'⟩ <;> rfl

theorem seqAll_acc (ex : Statement → Option (Result × List Eff)) :
    ∀ l acc, seqAll ex l acc = (seqAll ex l []).map fun x => (x.1, acc ++ x.2)
  | [], acc => by simp [seqAll]
  | st :: sts, acc => by
    simp only [seqAll, bind, Option.bind]
    cases ex st with
    | none => rfl
    | some re =>
      obtain ⟨r, e⟩ := re
      simp only [List.nil_append]
      split
      · simp
      · rw [seqAll_acc ex sts (acc ++ e), seqAll_acc ex sts e]
        cases seqAll ex sts [] <;> simp
theorem csm_has_eval (ctx : CommunityContext) (f : Nat) (c : Community) (s : CommunitySet) :
    CommunitySetMatchExpr.eval ctx (f + 2) (.hasCommunity (.is c)) s = .ok (s.contains c) := by
  simp only [CommunitySetMatchExpr.eval, CommunityMatchExpr.eval, CommunitySet.contains]
  rw [Array.anyM_pure]
  show pure _ = _
  congr 1
  rw [Array.contains_eq_any_beq]
  congr; funext x; exact BEq.comm

theorem csm_acl_eval (ctx : CommunityContext) (f : Nat) (s : CommunitySet)
    (lines : Array (LineAction × CommunitySetMatchExpr)) (ν : Community → Bool)
    (hν : ∀ x, ν x = s.contains x) (b : Bool) (h : csmAb ν (.acl lines) = some b) :
    CommunitySetMatchExpr.eval ctx (f + 3) (.acl lines) s = .ok b := by
  simp only [csmAb] at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq] at h
    subst h
    rw [CommunitySetMatchExpr.eval, ← Array.forIn_toList]
    rw [Array.all_eq_true'] at hall
    rw [← Array.any_toList]
    have hall' : ∀ l ∈ lines.toList, _ := fun l hl => hall l (Array.mem_toList_iff.mp hl)
    clear hall
    generalize lines.toList = L at hall' ⊢
    induction L with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨act, e⟩ := a
      have ha := hall' (act, e) (by simp)
      simp only [Bool.and_eq_true, beq_iff_eq] at ha
      obtain ⟨rfl, he⟩ := ha
      split at he
      · rename_i c
        simp only [List.forIn_cons, csm_has_eval, ← hν]
        cases hc : ν c
        · have := ih (fun l hl => hall' l (by simp [hl]))
          simp only [bind, Except.bind] at this ⊢
          simpa [hc, pure, Except.pure] using this
        · simp [hc, pure, Except.pure, bind, Except.bind]
      · cases he
  · cases h
end FatTree.Exits.K40.Trial

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Policy

structure CtxOk (c : Configuration) (ν : Community → Bool) (π : BooleanExpr → Bool) (ctx : Context) :
    Prop where
  config : ctx.config = c
  useOut : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp
  mem : ∀ x, ν x = ctx.original.communities.contains x
  pfx : ∀ n l, c.routeFilterLists.find? n = some l →
    π (.matchPrefixSet (.named n)) = l.permits ctx.original.network
  pfxE : ∀ sp, π (.matchPrefixSet (.explicit sp)) = sp.containsPrefix ctx.original.network
  proto : ∀ ps, π (.matchProtocol ps) = ps.contains ctx.original.protocol

def StOk (s : State) : Prop :=
  s.defaultAction = false ∧ s.localDefaultAction = false ∧ s.writeToIntermediate = false ∧
    s.readFromIntermediate = false

def after (ctx : Context) (s : State) (es : List Eff) : State :=
  { s with output := applyEffs ctx.original.communities s.output es }

theorem after_nil (ctx : Context) (s : State) : after ctx s [] = s := rfl

theorem after_append (ctx : Context) (s : State) (e f : List Eff) :
    after ctx (after ctx s e) f = after ctx s (e ++ f) := by
  simp [after, applyEffs, List.foldl_append]

theorem stOk_after {ctx : Context} {s : State} (es : List Eff) (h : StOk s) :
    StOk (after ctx s es) := h

/-- The interpreter's run of `x` agrees with the evaluation `a`. -/
def Agrees {α : Type} (ctx : Context) (x : PolicyM α) (a : Option (α × List Eff)) : Prop :=
  ∀ v es, a = some (v, es) → ∀ s, StOk s → (x.run ctx).run s = .ok (v, after ctx s es)

theorem seqAll_sound {ctx : Context} {n : Nat} {ex : Statement → Option (Result × List Eff)}
    (h : ∀ st, Agrees ctx (exec n st) (ex st)) :
    ∀ l, Agrees ctx (execAllL n l) (seqAll ex l [])
  | [] => by
    intro v es hv s _
    simp only [seqAll, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    rfl
  | st :: sts => by
    intro v es hv s hs
    simp only [seqAll, bind, Option.bind] at hv
    cases hst : ex st with
    | none => rw [hst] at hv; cases hv
    | some re =>
      obtain ⟨r, e⟩ := re
      rw [hst] at hv
      simp only [List.nil_append] at hv
      simp only [execAllL]
      rw [run_bind, h st r e hst s hs]
      split at hv
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        simp only [hx, ↓reduceIte]
        rfl
      · rename_i hx
        simp only [hx, Bool.false_eq_true, ↓reduceIte]
        rw [seqAll_acc] at hv
        cases hr : seqAll ex sts [] with
        | none => rw [hr] at hv; cases hv
        | some w =>
          rw [hr] at hv
          simp only [Option.map_some, Option.some.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          rw [seqAll_sound h sts w.1 w.2 hr _ (stOk_after e hs), after_append]

theorem seqCall_acc (ex : Statement → Option (Result × List Eff)) :
    ∀ l acc, seqCall ex l acc = (seqCall ex l []).map fun x => (x.1, acc ++ x.2)
  | [], acc => by simp [seqCall]
  | st :: sts, acc => by
    simp only [seqCall, bind, Option.bind]
    cases ex st with
    | none => rfl
    | some re =>
      obtain ⟨r, e⟩ := re
      simp only [List.nil_append]
      split
      · simp
      · split
        · simp
        · rw [seqCall_acc ex sts (acc ++ e), seqCall_acc ex sts e]
          cases seqCall ex sts [] <;> simp

theorem seqConj_acc (ev : BooleanExpr → Option (Result × List Eff)) :
    ∀ l acc, seqConj ev l acc = (seqConj ev l []).map fun x => (x.1, acc ++ x.2)
  | [], acc => by simp [seqConj]
  | st :: sts, acc => by
    simp only [seqConj, bind, Option.bind]
    cases ev st with
    | none => rfl
    | some re =>
      obtain ⟨r, e⟩ := re
      simp only [List.nil_append]
      split
      · simp
      · split
        · simp
        · rw [seqConj_acc ev sts (acc ++ e), seqConj_acc ev sts e]
          cases seqConj ev sts [] <;> simp

theorem seqCall_sound {ctx : Context} {n : Nat} {ex : Statement → Option (Result × List Eff)}
    (h : ∀ st, Agrees ctx (exec n st) (ex st)) :
    ∀ l, Agrees ctx (callL n l) (seqCall ex l [])
  | [] => by
    intro v es hv s hs
    simp only [seqCall, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    simp only [callL]
    show Except.ok _ = _
    rw [hs.1]; rfl
  | st :: sts => by
    intro v es hv s hs
    simp only [seqCall, bind, Option.bind] at hv
    cases hst : ex st with
    | none => rw [hst] at hv; cases hv
    | some re =>
      obtain ⟨r, e⟩ := re
      rw [hst] at hv
      simp only [List.nil_append] at hv
      simp only [callL]
      rw [run_bind, h st r e hst s hs]
      split at hv
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        simp only [hx, ↓reduceIte]
        rfl
      · rename_i hx
        simp only [hx, Bool.false_eq_true, ↓reduceIte]
        split at hv
        · rename_i hy
          simp only [Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          simp only [hy, ↓reduceIte]
          rw [Bool.not_eq_true] at hx
          rw [hx]; rfl
        · rename_i hy
          simp only [hy, Bool.false_eq_true, ↓reduceIte]
          rw [seqCall_acc] at hv
          cases hr : seqCall ex sts [] with
          | none => rw [hr] at hv; cases hv
          | some w =>
            rw [hr] at hv
            simp only [Option.map_some, Option.some.injEq] at hv
            obtain ⟨rfl, rfl⟩ := hv
            rw [seqCall_sound h sts w.1 w.2 hr _ (stOk_after e hs), after_append]

theorem seqConj_sound {ctx : Context} {n : Nat} {ev : BooleanExpr → Option (Result × List Eff)}
    (h : ∀ e, Agrees ctx (eval n e) (ev e)) :
    ∀ l, Agrees ctx (conjL n l) (seqConj ev l [])
  | [] => by
    intro v es hv s hs
    simp only [seqConj, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    rfl
  | st :: sts => by
    intro v es hv s hs
    simp only [seqConj, bind, Option.bind] at hv
    cases hst : ev st with
    | none => rw [hst] at hv; cases hv
    | some re =>
      obtain ⟨r, e⟩ := re
      rw [hst] at hv
      simp only [List.nil_append] at hv
      simp only [conjL]
      rw [run_bind, h st r e hst s hs]
      split at hv
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        simp only [hx, ↓reduceIte]
        rfl
      · rename_i hx
        simp only [hx, Bool.false_eq_true, ↓reduceIte]
        split at hv
        · rename_i hy
          simp only [Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          simp only [hy, ↓reduceIte]
          rw [Bool.not_eq_true] at hx
          rw [hx]; rfl
        · rename_i hy
          simp only [hy, Bool.false_eq_true, ↓reduceIte]
          rw [seqConj_acc] at hv
          cases hr : seqConj ev sts [] with
          | none => rw [hr] at hv; cases hv
          | some w =>
            rw [hr] at hv
            simp only [Option.map_some, Option.some.injEq] at hv
            obtain ⟨rfl, rfl⟩ := hv
            rw [seqConj_sound h sts w.1 w.2 hr _ (stOk_after e hs), after_append]

theorem static_sound (ctx : Context) (t : StaticStatementType) (n : Nat) :
    Agrees ctx (exec (n + 1) (.static t)) ((staticAb t).map (·, [])) := by
  intro v es hv s hs
  cases t <;> simp [staticAb] at hv <;> obtain ⟨rfl, rfl⟩ := hv <;>
    simp only [exec, staticStatement] <;> try rfl
  show Except.ok _ = _
  rw [hs.2.1]; rfl

theorem setLp_sound {c ν π} {ctx : Context} (hc : CtxOk c ν π ctx) (v : Int) (n : Nat) :
    Agrees ctx (exec (n + 1) (.setLocalPreference (.literal v))) (some ({}, [.lp v])) := by
  intro r es hv s hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  simp only [exec, evalLong, writeBgp, write]
  have hk := hc.kind
  have hw := hs.2.2.1
  simp [hk, hw, OutputKind.hasBgpAttributes, after, applyEffs, applyEff, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, read, ReaderT.read, MonadReader.read, MonadReaderOf.read, modify, modifyGet, MonadState.modifyGet, StateT.modifyGet, MonadStateOf.modifyGet, monadLift, MonadLift.monadLift, readThe, StateT.modifyGet]

theorem setMed_sound {c ν π} {ctx : Context} (hc : CtxOk c ν π ctx) (v : Int) (n : Nat) :
    Agrees ctx (exec (n + 1) (.setMetric (.literal v))) (some ({}, [.med v])) := by
  intro r es hv s hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  simp only [exec, evalLong, write]
  show Except.ok _ = _
  simp [hs.2.2.1, after, applyEffs, applyEff]

theorem input_eval (cc : CommunityContext) (f : Nat) : CommunitySetExpr.eval cc (f+1) .input = .ok cc.input := by
  rw [CommunitySetExpr.eval]; rfl
theorem literal_eval (cc : CommunityContext) (f : Nat) (cs) : CommunitySetExpr.eval cc (f+1) (.literal cs) = .ok (.ofArray cs) := by
  rw [CommunitySetExpr.eval]; rfl
theorem union_eval (cc : CommunityContext) (cs : Array Community) :
    CommunitySetExpr.eval cc policyFuel (.union #[.input, .literal cs]) =
      .ok (addComms cc.input cs) := by
  rw [show policyFuel = 255 + 1 from rfl, CommunitySetExpr.eval]
  simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil]
  rw [show (255 : Nat) = 254 + 1 from rfl, input_eval, literal_eval]
  rfl

theorem isAddLiteral_eq {e : CommunitySetExpr} {cs : Array Community}
    (h : isAddLiteral e = some cs) : e = .union #[.input, .literal cs] := by
  unfold isAddLiteral at h
  split at h
  · rename_i es
    split at h
    · rename_i hl
      cases h
      cases es; simp only [List.toArray] at hl ⊢; rw [hl]
    · cases h
  · cases h

theorem setComm_sound {c ν π} {ctx : Context} (hc : CtxOk c ν π ctx) (e : CommunitySetExpr)
    (n : Nat) :
    Agrees ctx (exec (n + 1) (.setCommunities e)) ((isAddLiteral e).map fun cs => ({}, [.comm cs])) := by
  intro r es hv s hs
  cases he : isAddLiteral e with
  | none => rw [he] at hv; cases hv
  | some cs =>
    rw [he] at hv
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    rw [isAddLiteral_eq he]
    have hk := hc.kind
    have hu := hc.useOut
    have hw := hs.2.2.1
    have hr := hs.2.2.2
    simp only [exec, communityContext, readCommunities, liftEval, writeBgp, write]
    simp [hk, hw, hu, hr, union_eval, OutputKind.hasBgpAttributes, after, applyEffs, applyEff, ReaderT.run, StateT.run, bind,
      ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, read, ReaderT.read,
      MonadReader.read, MonadReaderOf.read, modify, modifyGet, MonadState.modifyGet, StateT.modifyGet,
      MonadStateOf.modifyGet, monadLift, MonadLift.monadLift, readThe, StateT.modifyGet, get, getThe,
      MonadState.get, MonadStateOf.get, StateT.get, liftM, ReaderT.instMonadLift, StateT.lift, ExceptT.lift]

theorem mc_sound {c ν π} {ctx : Context} (hc : CtxOk c ν π ctx) (name : String) (n : Nat) :
    Agrees ctx (eval (n + 1) (.matchCommunities .input (.reference name)))
      (match c.communitySetMatchExprs.find? name with
        | some m => (csmAb ν m).map fun b => ({ value := b }, [])
        | none => none) := by
  intro r es hv s hs
  split at hv
  · rename_i m hm
    cases hb : csmAb ν m with
    | none => rw [hb] at hv; cases hv
    | some b =>
      rw [hb] at hv
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      have hcsm : CommunitySetMatchExpr.eval { config := c, input := ctx.original.communities }
          policyFuel (.reference name) ctx.original.communities = .ok b := by
        rw [show policyFuel = 255 + 1 from rfl, CommunitySetMatchExpr.eval]
        simp only [hm]
        unfold csmAb at hb
        split at hb
        · simp only [Option.some.injEq] at hb
          subst hb
          rw [show (255 : Nat) = 253 + 2 from rfl, csm_has_eval, hc.mem]
        · rw [show (255 : Nat) = 252 + 3 from rfl]
          exact csm_acl_eval _ _ _ _ ν hc.mem b (by unfold csmAb; exact hb)
        · cases hb
      have hk := hc.kind
      have hu := hc.useOut
      have hr := hs.2.2.2
      have hcfg := hc.config
      simp only [eval, communityContext, readCommunities, liftEval]
      simp [hk, hu, hr, hcfg, input_eval, hcsm, after, applyEffs, ReaderT.run, StateT.run, bind,
        ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, read,
        ReaderT.read, MonadReader.read, MonadReaderOf.read, readThe, get, getThe,
        MonadState.get, MonadStateOf.get, StateT.get, monadLift, MonadLift.monadLift, liftM,
        ReaderT.instMonadLift, StateT.lift, ExceptT.lift]
      have hi : CommunitySetExpr.eval { config := c, input := ctx.original.communities } policyFuel
          CommunitySetExpr.input = .ok ctx.original.communities := input_eval _ 255
      rw [hi]
      simp only [hcsm]
      cases s; simp_all
  · cases hv

theorem ab_zero {c ν π} : ab c ν π 0 = ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩ :=
  rfl

theorem ab_sound {c ν π} {ctx : Context} (hc : CtxOk c ν π ctx) : ∀ n,
    (∀ stmts, Agrees ctx (execAll n stmts) ((ab c ν π n).all stmts)) ∧
    (∀ p, Agrees ctx (callPolicy n p) ((ab c ν π n).call p)) ∧
    (∀ st, Agrees ctx (exec n st) ((ab c ν π n).exec st)) ∧
    (∀ e, Agrees ctx (eval n e) ((ab c ν π n).eval e))
  | 0 => by
    refine ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩ <;>
      simp [ab_zero] at h
  | n + 1 => by
    obtain ⟨hA, hC, hE, hV⟩ := ab_sound hc n
    refine ⟨fun stmts => ?_, fun p => ?_, fun st => ?_, fun e => ?_⟩
    · rw [execAll_eq]; exact seqAll_sound hE stmts.toList
    · rw [callPolicy_eq]; exact seqCall_sound hE p.statements.toList
    · cases st with
      | static t => exact static_sound ctx t n
      | ifThen g ts fs =>
        intro v es hv s hs
        change (do
          let (gr, e1) ← (ab c ν π n).eval g
          if gr.exit then some (gr, e1) else do
            let (o, e2) ← (ab c ν π n).all (if gr.value then ts else fs)
            some (o.getD { fallThrough := true }, e1 ++ e2)) = some (v, es) at hv
        simp only [bind, Option.bind] at hv
        cases hg : (ab c ν π n).eval g with
        | none => rw [hg] at hv; cases hv
        | some ge =>
          obtain ⟨gr, e1⟩ := ge
          rw [hg] at hv
          simp only at hv
          simp only [exec]
          rw [run_bind, hV g gr e1 hg s hs]
          split at hv
          · rename_i hx
            simp only [Option.some.injEq, Prod.mk.injEq] at hv
            obtain ⟨rfl, rfl⟩ := hv
            simp only [hx, ↓reduceIte]
            rfl
          · rename_i hx
            simp only [hx, Bool.false_eq_true, ↓reduceIte]
            cases ha : (ab c ν π n).all (if gr.value = true then ts else fs) with
            | none => rw [ha] at hv; cases hv
            | some oe =>
              obtain ⟨o, e2⟩ := oe
              rw [ha] at hv
              simp only [Option.some.injEq, Prod.mk.injEq] at hv
              obtain ⟨rfl, rfl⟩ := hv
              rw [run_bind, hA _ o e2 ha _ (stOk_after e1 hs), after_append]
              cases o <;> rfl
      | traceable inner =>
        intro v es hv s hs
        change (do
          let (o, e) ← (ab c ν π n).all inner
          some (o.getD { fallThrough := true }, e)) = some (v, es) at hv
        simp only [bind, Option.bind] at hv
        cases ha : (ab c ν π n).all inner with
        | none => rw [ha] at hv; cases hv
        | some oe =>
          obtain ⟨o, e⟩ := oe
          rw [ha] at hv
          simp only [Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          simp only [exec]
          rw [run_bind, hA _ o e ha s hs]
          cases o <;> rfl
      | setLocalPreference x =>
        cases x with
        | literal v => exact setLp_sound hc v n
        | _ => intro _ _ h; cases h
      | setMetric x =>
        cases x with
        | literal v => exact setMed_sound hc v n
        | _ => intro _ _ h; cases h
      | setCommunities e => exact setComm_sound hc e n
      | setWeight w =>
        intro r es hv s hs
        change some (({} : Result), [Eff.weight w]) = some (r, es) at hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        simp only [exec, writeBgp, write]
        have hk := hc.kind
        have hw := hs.2.2.1
        simp [hk, hw, OutputKind.hasBgpAttributes, after, applyEffs, applyEff, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, read, ReaderT.read, MonadReader.read, MonadReaderOf.read, modify, modifyGet, MonadState.modifyGet, StateT.modifyGet, MonadStateOf.modifyGet, monadLift, MonadLift.monadLift, readThe, StateT.modifyGet]
      | setOrigin og =>
        intro r es hv s hs
        change some (({} : Result), [Eff.origin og]) = some (r, es) at hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        simp only [exec, writeBgp, write]
        have hk := hc.kind
        have hw := hs.2.2.1
        simp [hk, hw, OutputKind.hasBgpAttributes, after, applyEffs, applyEff, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, read, ReaderT.read, MonadReader.read, MonadReaderOf.read, modify, modifyGet, MonadState.modifyGet, StateT.modifyGet, MonadStateOf.modifyGet, monadLift, MonadLift.monadLift, readThe, StateT.modifyGet]
      | _ => intro _ _ h; cases h
    · cases e with
      | static t =>
        intro v es hv s hs
        cases t <;> simp [ab] at hv <;> obtain ⟨rfl, rfl⟩ := hv <;> rfl
      | call name =>
        intro v es hv s hs
        change (match c.routingPolicies.find? name with
          | some pol => ((ab c ν π n).call pol).map fun (r, f) => ({ r with ret := false }, f)
          | none => none) = some (v, es) at hv
        split at hv
        · rename_i pol hpol
          cases hcall : (ab c ν π n).call pol with
          | none => rw [hcall] at hv; cases hv
          | some rf =>
            obtain ⟨r, f⟩ := rf
            rw [hcall] at hv
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv
            obtain ⟨rfl, rfl⟩ := hv
            have hcfg := hc.config
            have hs' : StOk { s with callExprContext := true } := hs
            have hrun := hC pol r f hcall _ hs'
            simp only [eval, lookupPolicy]
            simp only [ReaderT.run, StateT.run] at hrun
            simp [hcfg, hpol, hrun, after, ReaderT.run, StateT.run, bind,
              ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, read,
              ReaderT.read, MonadReader.read, MonadReaderOf.read, readThe, get, getThe,
              MonadState.get, MonadStateOf.get, StateT.get, modify, modifyGet, MonadState.modifyGet,
              StateT.modifyGet, MonadStateOf.modifyGet, monadLift, MonadLift.monadLift, liftM,
              ReaderT.instMonadLift, StateT.lift, ExceptT.lift]
        · cases hv
      | conjunction es =>
        rw [conj_eq]; exact seqConj_sound hV es.toList
      | matchCommunities se me =>
        cases se with
        | input =>
          cases me with
          | reference name => exact mc_sound hc name n
          | _ => intro _ _ h; cases h
        | _ => intro _ _ h; cases h
      | matchPrefixSet ps =>
        cases ps with
        | named name =>
          intro v es hv s hs
          change (match c.routeFilterLists.find? name with
            | some _ => some ({ value := π (.matchPrefixSet (.named name)) }, [])
            | none => none) = some (v, es) at hv
          split at hv
          · rename_i l hl
            simp only [Option.some.injEq, Prod.mk.injEq] at hv
            obtain ⟨rfl, rfl⟩ := hv
            have hcfg := hc.config
            have hp := hc.pfx name l hl
            simp only [eval]
            simp [hcfg, hl, hp, after, applyEffs, ReaderT.run, StateT.run, bind,
              ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, read,
              ReaderT.read, MonadReader.read, MonadReaderOf.read, readThe]
          · cases hv
        | explicit sp =>
          intro v es hv s hs
          change some (({ value := π (.matchPrefixSet (.explicit sp)) } : Result), ([] : List Eff)) = some (v, es) at hv
          simp only [Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          have hp := hc.pfxE sp
          simp only [eval]
          simp [hp, after, applyEffs, ReaderT.run, StateT.run, bind,
            ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, read,
            ReaderT.read, MonadReader.read, MonadReaderOf.read, readThe]
      | matchProtocol ps =>
        intro v es hv s hs
        change some (({ value := π (.matchProtocol ps) } : Result), ([] : List Eff)) = some (v, es) at hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        have hp := hc.proto ps
        simp only [eval]
        simp [hp, after, applyEffs, ReaderT.run, StateT.run, bind,
          ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, read,
          ReaderT.read, MonadReader.read, MonadReaderOf.read, readThe]
      | not e =>
        intro v es hv s hs
        change ((ab c ν π n).eval e).map (fun (r, f) => (if r.exit then r else { value := !r.value }, f)) = some (v, es) at hv
        cases he : (ab c ν π n).eval e with
        | none => rw [he] at hv; cases hv
        | some rf =>
          obtain ⟨r, f⟩ := rf
          rw [he] at hv
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          simp only [eval]
          rw [run_bind, hV e r f he s hs]
          rfl
      | _ => intro _ _ h; cases h
end FatTree.Exits.K40.Trial

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Policy

/-- **The interpreter agrees with the evaluation from what the policy reads.** -/
theorem process_ab {c ν π} {ctx : Context} (hc : CtxOk c ν π ctx) {pol : RoutingPolicy}
    {out : Route} {r : Result} {es : List Eff}
    (h : (ab c ν π policyFuel).call pol = some (r, es)) :
    process ctx pol out = .ok ⟨r.value, applyEffs ctx.original.communities out es⟩ := by
  have hrun := (ab_sound hc policyFuel).2.1 pol r es h { output := out }
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [ReaderT.run, StateT.run] at hrun
  simp only [process, ReaderT.run, StateT.run, bind, Except.bind, hrun, pure, Except.pure]
  simp [after]

end FatTree.Exits.K40.Trial

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Policy

/-! ## What the evaluation reads -/

/-- The communities a community-set match of the fragment reads. -/
def csmAtoms : CommunitySetMatchExpr → List Community
  | .hasCommunity (.is c) => [c]
  | .acl lines => lines.toList.filterMap fun l => match l.2 with
    | .hasCommunity (.is c) => some c
    | _ => none
  | _ => []

theorem csmAb_congr {ν ν' : Community → Bool} (m : CommunitySetMatchExpr)
    (h : ∀ c ∈ csmAtoms m, ν c = ν' c) : csmAb ν m = csmAb ν' m := by
  unfold csmAb
  split
  · rename_i c; simp [h c (by simp [csmAtoms])]
  · rename_i lines
    split
    · congr 1
      rw [← Array.any_toList, ← Array.any_toList]
      have any_congr : ∀ (L : List (LineAction × CommunitySetMatchExpr)) (f g : _ → Bool),
          (∀ l ∈ L, f l = g l) → L.any f = L.any g := by
        intro L f g hfg; induction L with
        | nil => rfl
        | cons a L ih => simp only [List.any_cons, hfg a (by simp), ih (fun l hl => hfg l (by simp [hl]))]
      apply any_congr
      intro l hl
      split
      · rename_i c hc
        exact h c (List.mem_filterMap.mpr ⟨l, Array.mem_toList_iff.mpr (by simpa using hl), by simp [hc]⟩)
      · rfl
    · rfl
  · rfl

theorem ab_congr {c : Configuration} {ν ν' : Community → Bool} {π : BooleanExpr → Bool}
    (h : ∀ name m, c.communitySetMatchExprs.find? name = some m → csmAb ν m = csmAb ν' m) :
    ∀ n, ab c ν π n = ab c ν' π n
  | 0 => rfl
  | n + 1 => by
    simp only [ab]
    rw [ab_congr h n]
    congr 1
    funext e
    split <;> try rfl
    rename_i name
    split
    · rename_i m hm; rw [h name m hm]
    · rfl

end FatTree.Exits.K40.Trial

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Policy

/-! ## Policies of the fragment never fail -/

/-- A community-set match `csmAb` evaluates, whatever the memberships. -/
def csmFrag : CommunitySetMatchExpr → Bool
  | .hasCommunity (.is _) => true
  | .acl lines => lines.all fun l => l.1 == .permit &&
      (match l.2 with | .hasCommunity (.is _) => true | _ => false)
  | _ => false

theorem csmAb_isSome {ν : Community → Bool} {m : CommunitySetMatchExpr} (h : csmFrag m = true) :
    (csmAb ν m).isSome = true := by
  unfold csmFrag at h
  unfold csmAb
  split at h
  · rfl
  · simp [h]
  · cases h

structure FrF where
  all : Array Statement → Bool
  call : RoutingPolicy → Bool
  exec : Statement → Bool
  eval : BooleanExpr → Bool

/-- The fragment, by fuel, like `ab`. -/
def fr (c : Configuration) : Nat → FrF
  | 0 => ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false⟩
  | n + 1 =>
    let p := fr c n
    { all := fun stmts => stmts.all p.exec
      call := fun pol => pol.statements.all p.exec
      exec := fun st => match st with
        | .static t => (staticAb t).isSome
        | .ifThen g ts fs => p.eval g && p.all ts && p.all fs
        | .traceable inner => p.all inner
        | .setLocalPreference (.literal _) => true
        | .setMetric (.literal _) => true
        | .setCommunities e => (isAddLiteral e).isSome
        | .setWeight _ => true
        | .setOrigin _ => true
        | _ => false
      eval := fun e => match e with
        | .static .true => true
        | .static .false => true
        | .call name => match c.routingPolicies.find? name with
          | some pol => p.call pol
          | none => false
        | .conjunction es => es.all p.eval
        | .matchCommunities .input (.reference n) =>
          match c.communitySetMatchExprs.find? n with
          | some m => csmFrag m
          | none => false
        | .matchPrefixSet (.named n) => (c.routeFilterLists.find? n).isSome
        | .matchPrefixSet (.explicit _) => true
        | .matchProtocol _ => true
        | .not e => p.eval e
        | _ => false }

theorem seqAll_isSome {ex : Statement → Option (Result × List Eff)} :
    ∀ l acc, (∀ st ∈ l, (ex st).isSome = true) → (seqAll ex l acc).isSome = true
  | [], _, _ => rfl
  | st :: sts, acc, h => by
    obtain ⟨⟨r, e⟩, he⟩ := Option.isSome_iff_exists.mp (h st (by simp))
    simp only [seqAll, he, bind, Option.bind]
    split
    · rfl
    · exact seqAll_isSome sts _ fun x hx => h x (by simp [hx])

theorem seqCall_isSome {ex : Statement → Option (Result × List Eff)} :
    ∀ l acc, (∀ st ∈ l, (ex st).isSome = true) → (seqCall ex l acc).isSome = true
  | [], _, _ => rfl
  | st :: sts, acc, h => by
    obtain ⟨⟨r, e⟩, he⟩ := Option.isSome_iff_exists.mp (h st (by simp))
    simp only [seqCall, he, bind, Option.bind]
    split
    · rfl
    · split
      · rfl
      · exact seqCall_isSome sts _ fun x hx => h x (by simp [hx])

theorem seqConj_isSome {ev : BooleanExpr → Option (Result × List Eff)} :
    ∀ l acc, (∀ e ∈ l, (ev e).isSome = true) → (seqConj ev l acc).isSome = true
  | [], _, _ => rfl
  | st :: sts, acc, h => by
    obtain ⟨⟨r, e⟩, he⟩ := Option.isSome_iff_exists.mp (h st (by simp))
    simp only [seqConj, he, bind, Option.bind]
    split
    · rfl
    · split
      · rfl
      · exact seqConj_isSome sts _ fun x hx => h x (by simp [hx])

theorem ab_isSome (c : Configuration) (ν : Community → Bool) (π : BooleanExpr → Bool) : ∀ n,
    (∀ stmts, (fr c n).all stmts = true → ((ab c ν π n).all stmts).isSome = true) ∧
    (∀ p, (fr c n).call p = true → ((ab c ν π n).call p).isSome = true) ∧
    (∀ st, (fr c n).exec st = true → ((ab c ν π n).exec st).isSome = true) ∧
    (∀ e, (fr c n).eval e = true → ((ab c ν π n).eval e).isSome = true)
  | 0 => by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ h <;> cases h
  | n + 1 => by
    obtain ⟨hA, hC, hE, hV⟩ := ab_isSome c ν π n
    refine ⟨fun stmts h => ?_, fun p h => ?_, fun st h => ?_, fun e h => ?_⟩
    · simp only [fr, Array.all_eq_true'] at h
      exact seqAll_isSome _ _ fun st hst => hE st (h st (Array.mem_toList_iff.mp hst))
    · simp only [fr, Array.all_eq_true'] at h
      exact seqCall_isSome _ _ fun st hst => hE st (h st (Array.mem_toList_iff.mp hst))
    · cases st with
      | static t =>
        simp only [fr] at h
        simp only [ab]
        cases ht : staticAb t <;> simp_all
      | ifThen g ts fs =>
        simp only [fr, Bool.and_eq_true] at h
        obtain ⟨⟨hg, hts⟩, hfs⟩ := h
        obtain ⟨⟨gr, e1⟩, hge⟩ := Option.isSome_iff_exists.mp (hV g hg)
        simp only [ab, hge, bind, Option.bind]
        split
        · rfl
        · have : ((ab c ν π n).all (if gr.value = true then ts else fs)).isSome = true := by
            split
            · exact hA ts hts
            · exact hA fs hfs
          obtain ⟨⟨o, e2⟩, hoe⟩ := Option.isSome_iff_exists.mp this
          simp [hoe]
      | traceable inner =>
        simp only [fr] at h
        obtain ⟨⟨o, e⟩, hoe⟩ := Option.isSome_iff_exists.mp (hA inner h)
        simp [ab, hoe, bind, Option.bind]
      | setLocalPreference x => cases x <;> simp_all [fr, ab]
      | setMetric x => cases x <;> simp_all [fr, ab]
      | setCommunities x =>
        simp only [fr] at h
        simp only [ab]
        cases hx : isAddLiteral x <;> simp_all
      | setWeight _ => simp [ab]
      | setOrigin _ => simp [ab]
      | _ => simp [fr] at h
    · cases e with
      | static t => cases t <;> simp_all [fr, ab]
      | call name =>
        simp only [fr] at h
        simp only [ab]
        split at h
        · rename_i pol hpol
          obtain ⟨⟨r, f⟩, hrf⟩ := Option.isSome_iff_exists.mp (hC pol h)
          simp [hpol, hrf]
        · cases h
      | conjunction es =>
        simp only [fr, Array.all_eq_true'] at h
        exact seqConj_isSome _ _ fun x hx => hV x (h x (Array.mem_toList_iff.mp hx))
      | matchCommunities se me =>
        cases se with
        | input =>
          cases me with
          | reference name =>
            simp only [fr] at h
            simp only [ab]
            split at h
            · rename_i m hm
              obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (csmAb_isSome (ν := ν) h)
              simp [hm, hb]
            · cases h
          | _ => simp [fr] at h
        | _ => simp [fr] at h
      | matchPrefixSet ps =>
        cases ps with
        | named name =>
          simp only [fr] at h
          simp only [ab]
          obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
          simp [hl]
        | explicit _ => simp [ab]
      | matchProtocol _ => simp [ab]
      | not e =>
        simp only [fr] at h
        obtain ⟨⟨r, f⟩, hrf⟩ := Option.isSome_iff_exists.mp (hV e h)
        simp [ab, hrf]
      | _ => simp [fr] at h

/-- **Policies of the fragment never fail** (for policies of a Cisco-style configuration on
BGP routes). -/
theorem process_ok_frag {c : Configuration} {ctx : Context} (hcfg : ctx.config = c)
    (hu : ctx.useOutputAttributes = false) (hk : ctx.outputKind = .bgp) {pol : RoutingPolicy}
    (hf : (fr c policyFuel).call pol = true) (out : Route) :
    ∃ o, process ctx pol out = .ok o := by
  let ν := fun x => ctx.original.communities.contains x
  let π : BooleanExpr → Bool := fun e => match e with
    | .matchPrefixSet (.named n) => match c.routeFilterLists.find? n with
      | some l => l.permits ctx.original.network
      | none => false
    | .matchPrefixSet (.explicit sp) => sp.containsPrefix ctx.original.network
    | .matchProtocol ps => ps.contains ctx.original.protocol
    | _ => false
  have hc : CtxOk c ν π ctx := ⟨hcfg, hu, hk, fun _ => rfl, fun n l hl => by simp [π, hl],
    fun _ => rfl, fun _ => rfl⟩
  obtain ⟨⟨r, es⟩, h⟩ := Option.isSome_iff_exists.mp ((ab_isSome c ν π policyFuel).2.1 pol hf)
  exact ⟨_, process_ab hc h⟩

end FatTree.Exits.K40.Trial

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Policy

/-! ## Policies that read only some prefix lists -/

/-- The fragment, where the only route-dependent guards besides communities are matches of the
named prefix lists `A`. -/
def frP (c : Configuration) (A : List String) : Nat → FrF
  | 0 => ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false⟩
  | n + 1 =>
    let p := frP c A n
    { all := fun stmts => stmts.all p.exec
      call := fun pol => pol.statements.all p.exec
      exec := fun st => match st with
        | .static t => (staticAb t).isSome
        | .ifThen g ts fs => p.eval g && p.all ts && p.all fs
        | .traceable inner => p.all inner
        | .setLocalPreference (.literal _) => true
        | .setMetric (.literal _) => true
        | .setCommunities e => (isAddLiteral e).isSome
        | .setWeight _ => true
        | .setOrigin _ => true
        | _ => false
      eval := fun e => match e with
        | .static .true => true
        | .static .false => true
        | .call name => match c.routingPolicies.find? name with
          | some pol => p.call pol
          | none => false
        | .conjunction es => es.all p.eval
        | .matchCommunities .input (.reference n) =>
          match c.communitySetMatchExprs.find? n with
          | some m => csmFrag m
          | none => false
        | .matchPrefixSet (.named n) => decide (n ∈ A) && (c.routeFilterLists.find? n).isSome
        | .not e => p.eval e
        | _ => false }

theorem seqAll_congr {ex ex' : Statement → Option (Result × List Eff)} :
    ∀ l acc, (∀ st ∈ l, ex st = ex' st) → seqAll ex l acc = seqAll ex' l acc
  | [], _, _ => rfl
  | st :: sts, acc, h => by
    simp only [seqAll, h st (by simp)]
    congr 1; funext re
    split
    · rfl
    · exact seqAll_congr sts _ fun x hx => h x (by simp [hx])

theorem seqCall_congr {ex ex' : Statement → Option (Result × List Eff)} :
    ∀ l acc, (∀ st ∈ l, ex st = ex' st) → seqCall ex l acc = seqCall ex' l acc
  | [], _, _ => rfl
  | st :: sts, acc, h => by
    simp only [seqCall, h st (by simp)]
    congr 1; funext re
    split
    · rfl
    · split
      · rfl
      · exact seqCall_congr sts _ fun x hx => h x (by simp [hx])

theorem seqConj_congr {ev ev' : BooleanExpr → Option (Result × List Eff)} :
    ∀ l acc, (∀ e ∈ l, ev e = ev' e) → seqConj ev l acc = seqConj ev' l acc
  | [], _, _ => rfl
  | st :: sts, acc, h => by
    simp only [seqConj, h st (by simp)]
    congr 1; funext re
    split
    · rfl
    · split
      · rfl
      · exact seqConj_congr sts _ fun x hx => h x (by simp [hx])

theorem ab_congr_pi (c : Configuration) (ν : Community → Bool) (A : List String)
    (π π' : BooleanExpr → Bool) (hπ : ∀ n ∈ A, π (.matchPrefixSet (.named n)) =
      π' (.matchPrefixSet (.named n))) : ∀ n,
    (∀ stmts, (frP c A n).all stmts = true → (ab c ν π n).all stmts = (ab c ν π' n).all stmts) ∧
    (∀ p, (frP c A n).call p = true → (ab c ν π n).call p = (ab c ν π' n).call p) ∧
    (∀ st, (frP c A n).exec st = true → (ab c ν π n).exec st = (ab c ν π' n).exec st) ∧
    (∀ e, (frP c A n).eval e = true → (ab c ν π n).eval e = (ab c ν π' n).eval e)
  | 0 => by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ h <;> cases h
  | n + 1 => by
    obtain ⟨hA, hC, hE, hV⟩ := ab_congr_pi c ν A π π' hπ n
    refine ⟨fun stmts h => ?_, fun p h => ?_, fun st h => ?_, fun e h => ?_⟩
    · simp only [frP, Array.all_eq_true'] at h
      exact seqAll_congr _ _ fun st hst => hE st (h st (Array.mem_toList_iff.mp hst))
    · simp only [frP, Array.all_eq_true'] at h
      exact seqCall_congr _ _ fun st hst => hE st (h st (Array.mem_toList_iff.mp hst))
    · cases st with
      | ifThen g ts fs =>
        simp only [frP, Bool.and_eq_true] at h
        obtain ⟨⟨hg, hts⟩, hfs⟩ := h
        simp only [ab]
        rw [hV g hg]
        congr 1; funext ge
        split
        · rfl
        · by_cases hv : ge.1.value = true
          · simp only [hv, if_true, hA ts hts]
          · simp only [hv, if_false, Bool.false_eq_true, hA fs hfs]
      | traceable inner =>
        simp only [frP] at h
        simp only [ab]
        rw [hA inner h]
      | setLocalPreference x => cases x <;> simp only [ab]
      | setMetric x => cases x <;> simp only [ab]
      | _ => simp only [ab]
    · cases e with
      | call name =>
        simp only [frP] at h
        simp only [ab]
        split at h
        · rename_i pol hpol
          simp only [hpol, hC pol h]
        · cases h
      | conjunction es =>
        simp only [frP, Array.all_eq_true'] at h
        exact seqConj_congr _ _ fun x hx => hV x (h x (Array.mem_toList_iff.mp hx))
      | matchPrefixSet ps =>
        cases ps with
        | named name =>
          simp only [frP, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [ab]
          rw [hπ name h.1]
        | explicit _ => simp [frP] at h
      | matchProtocol _ => simp [frP] at h
      | not e =>
        simp only [frP] at h
        simp only [ab]
        rw [hV e h]
      | static t => cases t <;> simp only [ab]
      | matchCommunities se me =>
        cases se <;> try simp only [ab]
        cases me <;> simp only [ab]
      | _ => simp only [ab]

end FatTree.Exits.K40.Trial

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Policy

/-! ## More fuel gives the same evaluation -/

theorem seqAll_mono {ex ex' : Statement → Option (Result × List Eff)}
    (h : ∀ st v, ex st = some v → ex' st = some v) :
    ∀ l acc v, seqAll ex l acc = some v → seqAll ex' l acc = some v
  | [], _, _, hv => hv
  | st :: sts, acc, v, hv => by
    simp only [seqAll, bind, Option.bind] at hv ⊢
    cases he : ex st with
    | none => rw [he] at hv; cases hv
    | some re =>
      rw [he] at hv
      rw [h st re he]
      simp only at hv ⊢
      split at hv
      · rename_i hx; simp only [hx, ↓reduceIte]; exact hv
      · rename_i hx; simp only [hx, Bool.false_eq_true, ↓reduceIte]; exact seqAll_mono h sts _ v hv

theorem seqCall_mono {ex ex' : Statement → Option (Result × List Eff)}
    (h : ∀ st v, ex st = some v → ex' st = some v) :
    ∀ l acc v, seqCall ex l acc = some v → seqCall ex' l acc = some v
  | [], _, _, hv => hv
  | st :: sts, acc, v, hv => by
    simp only [seqCall, bind, Option.bind] at hv ⊢
    cases he : ex st with
    | none => rw [he] at hv; cases hv
    | some re =>
      rw [he] at hv
      rw [h st re he]
      simp only at hv ⊢
      split at hv
      · rename_i hx; simp only [hx, ↓reduceIte]; exact hv
      · rename_i hx
        simp only [hx, Bool.false_eq_true, ↓reduceIte]
        split at hv
        · rename_i hy; simp only [hy, ↓reduceIte]; simpa [hx] using hv
        · rename_i hy; simp only [hy, Bool.false_eq_true, ↓reduceIte]; exact seqCall_mono h sts _ v hv

theorem seqConj_mono {ev ev' : BooleanExpr → Option (Result × List Eff)}
    (h : ∀ e v, ev e = some v → ev' e = some v) :
    ∀ l acc v, seqConj ev l acc = some v → seqConj ev' l acc = some v
  | [], _, _, hv => hv
  | st :: sts, acc, v, hv => by
    simp only [seqConj, bind, Option.bind] at hv ⊢
    cases he : ev st with
    | none => rw [he] at hv; cases hv
    | some re =>
      rw [he] at hv
      rw [h st re he]
      simp only at hv ⊢
      split at hv
      · rename_i hx; simp only [hx, ↓reduceIte]; exact hv
      · rename_i hx
        simp only [hx, Bool.false_eq_true, ↓reduceIte]
        split at hv
        · rename_i hy; simp only [hy, ↓reduceIte]; simpa [hx] using hv
        · rename_i hy; simp only [hy, Bool.false_eq_true, ↓reduceIte]; exact seqConj_mono h sts _ v hv

theorem ab_mono (c : Configuration) (ν : Community → Bool) (π : BooleanExpr → Bool) : ∀ n,
    (∀ stmts v, (ab c ν π n).all stmts = some v → (ab c ν π (n + 1)).all stmts = some v) ∧
    (∀ p v, (ab c ν π n).call p = some v → (ab c ν π (n + 1)).call p = some v) ∧
    (∀ st v, (ab c ν π n).exec st = some v → (ab c ν π (n + 1)).exec st = some v) ∧
    (∀ e v, (ab c ν π n).eval e = some v → (ab c ν π (n + 1)).eval e = some v)
  | 0 => by refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ h <;> simp [ab] at h
  | n + 1 => by
    obtain ⟨hA, hC, hE, hV⟩ := ab_mono c ν π n
    refine ⟨fun stmts v h => ?_, fun p v h => ?_, fun st v h => ?_, fun e v h => ?_⟩
    · exact seqAll_mono hE _ _ v h
    · exact seqCall_mono hE _ _ v h
    · cases st with
      | ifThen g ts fs =>
        change (do
          let (gr, e1) ← (ab c ν π n).eval g
          if gr.exit then some (gr, e1) else do
            let (o, e2) ← (ab c ν π n).all (if gr.value then ts else fs)
            some (o.getD { fallThrough := true }, e1 ++ e2)) = some v at h
        change (do
          let (gr, e1) ← (ab c ν π (n + 1)).eval g
          if gr.exit then some (gr, e1) else do
            let (o, e2) ← (ab c ν π (n + 1)).all (if gr.value then ts else fs)
            some (o.getD { fallThrough := true }, e1 ++ e2)) = some v
        simp only [bind, Option.bind] at h ⊢
        cases hg : (ab c ν π n).eval g with
        | none => rw [hg] at h; cases h
        | some ge =>
          rw [hg] at h
          rw [hV g ge hg]
          simp only at h ⊢
          by_cases hx : ge.1.exit = true
          · simp only [hx, ↓reduceIte] at h ⊢; exact h
          · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases ha : (ab c ν π n).all (if ge.1.value = true then ts else fs) with
            | none => rw [ha] at h; cases h
            | some oe => rw [ha] at h; rw [hA _ oe ha]; exact h
      | traceable inner =>
        change (do
          let (o, e) ← (ab c ν π n).all inner
          some (o.getD { fallThrough := true }, e)) = some v at h
        change (do
          let (o, e) ← (ab c ν π (n + 1)).all inner
          some (o.getD { fallThrough := true }, e)) = some v
        simp only [bind, Option.bind] at h ⊢
        cases ha : (ab c ν π n).all inner with
        | none => rw [ha] at h; cases h
        | some oe => rw [ha] at h; rw [hA _ oe ha]; exact h
      | setLocalPreference x => cases x <;> simp only [ab] at h ⊢ <;> exact h
      | setMetric x => cases x <;> simp only [ab] at h ⊢ <;> exact h
      | _ => simp only [ab] at h ⊢; exact h
    · cases e with
      | call name =>
        change (match c.routingPolicies.find? name with
          | some pol => ((ab c ν π n).call pol).map fun (r, f) => ({ r with ret := false }, f)
          | none => none) = some v at h
        change (match c.routingPolicies.find? name with
          | some pol => ((ab c ν π (n + 1)).call pol).map fun (r, f) => ({ r with ret := false }, f)
          | none => none) = some v
        split at h
        · rename_i pol hpol
          simp only [hpol]
          cases hc : (ab c ν π n).call pol with
          | none => rw [hc] at h; cases h
          | some rf => rw [hc] at h; rw [hC pol rf hc]; exact h
        · cases h
      | conjunction es => exact seqConj_mono hV _ _ v h
      | not e =>
        change ((ab c ν π n).eval e).map (fun (r, f) => (if r.exit then r else { value := !r.value }, f)) = some v at h
        change ((ab c ν π (n + 1)).eval e).map (fun (r, f) => (if r.exit then r else { value := !r.value }, f)) = some v
        cases he : (ab c ν π n).eval e with
        | none => rw [he] at h; cases h
        | some rf => rw [he] at h; rw [hV e rf he]; exact h
      | static t => cases t <;> simp only [ab] at h ⊢ <;> exact h
      | matchCommunities se me =>
        cases se <;> (try (simp only [ab] at h ⊢; exact h))
        cases me <;> simp only [ab] at h ⊢ <;> exact h
      | matchPrefixSet ps => cases ps <;> simp only [ab] at h ⊢ <;> exact h
      | _ => simp only [ab] at h ⊢; exact h

theorem ab_mono_le (c : Configuration) (ν : Community → Bool) (π : BooleanExpr → Bool)
    (p : RoutingPolicy) (v : Result × List Eff) (m : Nat) (h : (ab c ν π m).call p = some v) :
    ∀ k, m ≤ k → (ab c ν π k).call p = some v := by
  intro k hk
  induction k with
  | zero => have : m = 0 := by omega
            subst this; exact h
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · exact (ab_mono c ν π k).2.1 p v (ih (by omega))
    · have : m = k + 1 := by omega
      subst this; exact h

end FatTree.Exits.K40.Trial
