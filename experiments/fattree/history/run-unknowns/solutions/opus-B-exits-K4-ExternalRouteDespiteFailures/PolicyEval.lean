import LeanBatfishLib

/-!
# A pure evaluator for the routing policies of the fat tree

The policies of the fat tree use a small part of the policy language: route maps that test
communities and named prefix lists and set local preference, metric, weight, origin and
additive communities, wrapped by Batfish's peer export policies. `pExec`, `pAll`, `pCall` and
`pEval` evaluate that part from what the policies test of the route (`mem` for communities,
`pm` for named prefix lists), and return the result and the edits made to the output route.
`sound` proves that the interpreter computes the same, for any route.
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Policy

set_option linter.unusedSimpArgs false

/-- An edit a policy of the fragment makes to the output route. -/
inductive Edit
  | lp (v : Nat)
  | metric (v : Nat)
  | weight (v : Nat)
  | origin (o : OriginType)
  | comms (L : Array Community)

/-- The communities `setCommunities (union [input, literal L])` writes. -/
def addComms (orig : CommunitySet) (L : Array Community) : CommunitySet :=
  CommunitySet.ofArray ((#[] ++ orig.toArray) ++ (CommunitySet.ofArray L).toArray)

def Edit.apply (orig : Route) : Edit → Route → Route
  | .lp v, r => r.modifyBgp ({ · with localPreference := v })
  | .metric v, r => { r with metric := v }
  | .weight v, r => r.modifyBgp ({ · with weight := v })
  | .origin o, r => r.modifyBgp ({ · with originType := o })
  | .comms L, r => r.modifyBgp ({ · with communities := addComms orig.communities L })

def applyAll (orig : Route) (es : List Edit) (r : Route) : Route :=
  es.foldl (fun r e => e.apply orig r) r

theorem applyAll_append (orig : Route) (es es' : List Edit) (r : Route) :
    applyAll orig (es ++ es') r = applyAll orig es' (applyAll orig es r) := by
  simp [applyAll, List.foldl_append]

/-- The community a plain permit line tests. -/
def lineComm : LineAction × CommunitySetMatchExpr → Option Community
  | (.permit, .hasCommunity (.is c)) => some c
  | _ => none

/-- The communities an ACL of plain permit lines tests. -/
def aclList : List (LineAction × CommunitySetMatchExpr) → Option (List Community)
  | [] => some []
  | l :: rest => match lineComm l, aclList rest with
    | some c, some cs => some (c :: cs)
    | _, _ => none

/-- The communities a community-set match tests, when it is a plain list. -/
def simpleMatch : CommunitySetMatchExpr → Option (List Community)
  | .hasCommunity (.is c) => some [c]
  | .acl lines => aclList lines.toList
  | _ => none

section
variable (cfg : Configuration) (mem : Community → Option Bool) (pm : String → Bool) (ld da : Bool)

def pStatic : StaticStatementType → Option Result
  | .exitAccept => some { exit := true, value := true }
  | .exitReject => some { exit := true, value := false }
  | .returnTrue => some { ret := true, value := true }
  | .returnFalse => some { ret := true, value := false }
  | .returnLocalDefaultAction => some { ret := true, value := ld }
  | _ => none

/-- Statements in order, stopping at the first that exits or returns. -/
def pSeq (g : Statement → Option (Result × List Edit)) : List Statement →
    Option (Option Result × List Edit)
  | [] => some (none, [])
  | st :: rest => match g st with
    | some (r, es) => if r.exit || r.ret then some (some r, es) else
      (pSeq g rest).map fun (o, es') => (o, es ++ es')
    | none => none

/-- A policy's statements, as `callPolicy` runs them. -/
def pSeqC (g : Statement → Option (Result × List Edit)) : List Statement →
    Option (Result × List Edit)
  | [] => some ({ fallThrough := true, value := da }, [])
  | st :: rest => match g st with
    | some (r, es) => if r.exit then some (r, es) else if r.ret then some ({ r with ret := false }, es)
      else (pSeqC g rest).map fun (o, es') => (o, es ++ es')
    | none => none

/-- A conjunction. -/
def pConj (g : BooleanExpr → Option (Result × List Edit)) : List BooleanExpr →
    Option (Result × List Edit)
  | [] => some ({ value := true }, [])
  | e :: rest => match g e with
    | some (r, es) => if r.exit then some (r, es) else if !r.value then some ({ r with ret := false }, es)
      else (pConj g rest).map fun (o, es') => (o, es ++ es')
    | none => none

mutual

def pAll : Nat → List Statement → Option (Option Result × List Edit)
  | 0, _ => none
  | f + 1, l => pSeq (fun st => pExec f st) l

def pCall : Nat → RoutingPolicy → Option (Result × List Edit)
  | 0, _ => none
  | f + 1, p => pSeqC da (fun st => pExec f st) p.statements.toList

def pExec : Nat → Statement → Option (Result × List Edit)
  | 0, _ => none
  | f + 1, st => match st with
    | .static t => (pStatic ld t).map fun r => (r, [])
    | .ifThen g ts fs => match pEval f g with
      | some (gr, es) => if gr.exit then some (gr, es) else
        match pAll f (if gr.value then ts else fs).toList with
        | some (o, es') => some (o.getD { fallThrough := true }, es ++ es')
        | none => none
      | none => none
    | .traceable inner => match pAll f inner.toList with
      | some (o, es) => some (o.getD { fallThrough := true }, es)
      | none => none
    | .setLocalPreference (.literal v) => some ({}, [.lp (toU32 v)])
    | .setMetric (.literal v) => some ({}, [.metric v.toNat])
    | .setWeight w => some ({}, [.weight (toU32 w)])
    | .setOrigin o => some ({}, [.origin o])
    | .setCommunities (.union es) => match es.toList with
      | [.input, .literal L] => some ({}, [.comms L])
      | _ => none
    | _ => none

def pEval : Nat → BooleanExpr → Option (Result × List Edit)
  | 0, _ => none
  | f + 1, e => match e with
    | .call name => match cfg.routingPolicies.find? name with
      | some p => (pCall f p).map fun (r, es) => ({ r with ret := false }, es)
      | none => none
    | .conjunction es => pConj (fun e => pEval f e) es.toList
    | .not e => (pEval f e).map fun (r, es) => (if r.exit then r else { value := !r.value }, es)
    | .matchCommunities .input (.reference name) => match cfg.communitySetMatchExprs.find? name with
      | some m => (simpleMatch m).bind fun cs =>
        if cs.all (fun c => (mem c).isSome) then some ({ value := cs.any (fun c => (mem c).getD false) }, []) else none
      | none => none
    | .matchPrefixSet (.named name) => match cfg.routeFilterLists.find? name with
      | some _ => some ({ value := pm name }, [])
      | none => none
    | _ => none

end

end

end FatTree.Sol

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Policy

/-! ## The interpreter's loops -/

theorem execAll_nil (fuel : Nat) (ctx : Context) (s : State) :
    execAll (fuel+1) ⟨[]⟩ ctx s = .ok (none, s) := by
  simp only [execAll]
  rw [← Array.forIn_toList]
  simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]

theorem callPolicy_cons (fuel : Nat) (nm : String) (st : Statement) (rest : List Statement) (ctx : Context) (s : State) :
    callPolicy (fuel+1) ⟨nm, ⟨st :: rest⟩⟩ ctx s = (do
      let (r, s1) ← exec fuel st ctx s
      if r.exit then pure (r, s1) else if r.ret then pure ({ r with ret := false }, s1)
      else callPolicy (fuel+1) ⟨nm, ⟨rest⟩⟩ ctx s1) := by
  simp only [callPolicy]
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  simp only [List.forIn_cons]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  cases h : exec fuel st ctx s with
  | error e => simp
  | ok rs =>
    obtain ⟨r, s1⟩ := rs
    simp only []
    by_cases hr : r.exit = true <;> by_cases hr' : r.ret = true <;> simp [hr, hr', ReaderT.pure, StateT.pure, Except.pure, ReaderT.bind, StateT.bind, Except.bind] <;> rfl

theorem callPolicy_nil (fuel : Nat) (nm : String) (ctx : Context) (s : State) :
    callPolicy (fuel+1) ⟨nm, ⟨[]⟩⟩ ctx s = .ok ({ fallThrough := true, value := s.defaultAction }, s) := by
  simp only [callPolicy]
  rw [← Array.forIn_toList]
  simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, ReaderT.read]

theorem conj_cons (fuel : Nat) (e : BooleanExpr) (rest : List BooleanExpr) (ctx : Context) (s : State) :
    eval (fuel+1) (.conjunction ⟨e :: rest⟩) ctx s = (do
      let (r, s1) ← eval fuel e ctx s
      if r.exit then pure (r, s1) else if !r.value then pure ({ r with ret := false }, s1)
      else eval (fuel+1) (.conjunction ⟨rest⟩) ctx s1) := by
  simp only [eval]
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  simp only [List.forIn_cons]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  cases h : eval fuel e ctx s with
  | error e => simp
  | ok rs =>
    obtain ⟨r, s1⟩ := rs
    simp only []
    by_cases hr : r.exit = true <;> by_cases hr' : r.value = true <;> simp [hr, hr', ReaderT.pure, StateT.pure, Except.pure, ReaderT.bind, StateT.bind, Except.bind] <;> rfl

theorem conj_nil (fuel : Nat) (ctx : Context) (s : State) :
    eval (fuel+1) (.conjunction ⟨[]⟩) ctx s = .ok ({ value := true }, s) := by
  simp only [eval]
  rw [← Array.forIn_toList]
  simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
theorem execAll_cons (fuel : Nat) (st : Statement) (rest : List Statement) (ctx : Context) (s : State) :
    execAll (fuel+1) ⟨st :: rest⟩ ctx s = (do
      let (r, s1) ← exec fuel st ctx s
      if r.exit || r.ret then pure (some r, s1) else execAll (fuel+1) ⟨rest⟩ ctx s1) := by
  simp only [execAll]
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  simp only [List.forIn_cons]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  cases h : exec fuel st ctx s with
  | error e => simp
  | ok rs =>
    obtain ⟨r, s1⟩ := rs
    simp only []
    by_cases hr : (r.exit || r.ret) = true <;> simp [hr, ReaderT.pure, StateT.pure, Except.pure, ReaderT.bind, StateT.bind, Except.bind] <;> rfl


theorem hasComm_eval (cctx : CommunityContext) (k : Nat) (c : Community) (set : CommunitySet) :
    CommunitySetMatchExpr.eval cctx (k+2) (.hasCommunity (.is c)) set = .ok (set.contains c) := by
  rw [CommunitySetMatchExpr.eval]
  have : (fun c' => CommunityMatchExpr.eval cctx (k+1) (.is c) c') = fun c' => pure (c' == c) := by
    funext c'; rw [CommunityMatchExpr.eval]
  simp only [this, Array.anyM_pure, CommunitySet.contains]
  simp only [pure, Except.pure, Except.ok.injEq]
  rw [Array.contains_eq_any_beq]
  congr 1; funext x
  exact Bool.eq_iff_iff.mpr ⟨fun h => by simp only [beq_iff_eq] at h ⊢; exact h.symm, fun h => by simp only [beq_iff_eq] at h ⊢; exact h.symm⟩

theorem acl_eval (cctx : CommunityContext) (k : Nat) (set : CommunitySet) :
    ∀ (lines : List (LineAction × CommunitySetMatchExpr)) (cs : List Community),
      aclList lines = some cs →
      (do
        for (action, e) in lines do
          if ← e.eval cctx (k+2) set then return action == .permit
        return false : EvalM Bool) = .ok (cs.any set.contains)
  | [], cs, h => by
    simp only [aclList, Option.some.injEq] at h; subst h
    rfl
  | l :: rest, cs, h => by
    obtain ⟨a, e⟩ := l
    simp only [aclList] at h
    cases hl : lineComm (a, e) with
    | none => simp [hl] at h
    | some c =>
      cases hr : aclList rest with
      | none => simp [hl, hr] at h
      | some cs' =>
        simp only [hl, hr, Option.some.injEq] at h
        subst h
        have hae : a = .permit ∧ e = .hasCommunity (.is c) := by
          unfold lineComm at hl; split at hl <;> simp_all
        obtain ⟨rfl, rfl⟩ := hae
        have ih := acl_eval cctx k set rest cs' hr
        simp only [List.forIn_cons, hasComm_eval]
        by_cases hc : set.contains c = true
        · simp [hc, bind, Except.bind, pure, Except.pure]
        · simp only [Bool.not_eq_true] at hc
          simp only [hc, List.any_cons, Bool.false_or]
          rw [← ih]
          simp [bind, Except.bind, pure, Except.pure]

theorem setMatch_eval (cctx : CommunityContext) (k : Nat) (m : CommunitySetMatchExpr)
    (cs : List Community) (hs : simpleMatch m = some cs) (set : CommunitySet) :
    CommunitySetMatchExpr.eval cctx (k+3) m set = .ok (cs.any set.contains) := by
  unfold simpleMatch at hs
  split at hs
  · simp only [Option.some.injEq] at hs; subst hs
    rw [hasComm_eval]; simp
  · rw [CommunitySetMatchExpr.eval]
    rw [← Array.forIn_toList]
    exact acl_eval cctx k set _ cs hs
  · cases hs

theorem cmatch (fuel : Nat) (name : String) (ctx : Context) (s : State) (m : CommunitySetMatchExpr)
    (cs : List Community) (hm : ctx.config.communitySetMatchExprs.find? name = some m)
    (hs : simpleMatch m = some cs) (huo : ctx.useOutputAttributes = false)
    (hr : s.readFromIntermediate = false) :
    eval (fuel+1) (.matchCommunities .input (.reference name)) ctx s =
      .ok ({ value := cs.any (ctx.original.communities.contains ·) }, s) := by
  simp only [eval]
  have hf : policyFuel = 255 + 1 := rfl
  have h1 : ∀ cctx : CommunityContext, CommunitySetExpr.eval cctx policyFuel .input = .ok cctx.input := by
    intro cctx; rw [hf, CommunitySetExpr.eval]; rfl
  have h2 : ∀ inp set, CommunitySetMatchExpr.eval ⟨ctx.config, inp⟩ policyFuel (.reference name) set =
      .ok (cs.any set.contains) := by
    intro inp set; rw [hf, CommunitySetMatchExpr.eval]; simp only [hm]
    exact setMatch_eval _ 252 m cs hs set
  simp only [communityContext, readCommunities, huo, hr, h1, h2, liftEval, bind, ReaderT.bind, StateT.bind,
    pure, ReaderT.pure, StateT.pure, read, readThe, MonadReaderOf.read, ReaderT.read, get, getThe,
    MonadStateOf.get, StateT.get, monadLift, MonadLift.monadLift, liftM, StateT.lift, Except.bind,
    Except.pure, Bool.false_eq_true, if_false, Bool.and_false, Bool.false_and]


/-! ## Soundness -/

/-- What holds of the context and state while a policy of the fragment runs. -/
structure PGood (cfg : Configuration) (mem : Community → Option Bool) (pm : String → Bool) (ld da : Bool)
    (ctx : Context) (s : State) : Prop where
  hcfg : ctx.config = cfg
  huo : ctx.useOutputAttributes = false
  hkind : ctx.outputKind = .bgp
  hrfi : s.readFromIntermediate = false
  hwti : s.writeToIntermediate = false
  hld : s.localDefaultAction = ld
  hda : s.defaultAction = da
  hmem : ∀ c b, mem c = some b → b = ctx.original.communities.contains c
  hpm : ∀ name l, cfg.routeFilterLists.find? name = some l → pm name = l.permits ctx.original.network

theorem PGood.out {cfg mem pm ld da ctx s} (h : PGood cfg mem pm ld da ctx s) (o : Route) :
    PGood cfg mem pm ld da ctx { s with output := o } :=
  ⟨h.hcfg, h.huo, h.hkind, h.hrfi, h.hwti, h.hld, h.hda, h.hmem, h.hpm⟩

theorem PGood.cec {cfg mem pm ld da ctx s} (h : PGood cfg mem pm ld da ctx s) (b : Bool) :
    PGood cfg mem pm ld da ctx { s with callExprContext := b } :=
  ⟨h.hcfg, h.huo, h.hkind, h.hrfi, h.hwti, h.hld, h.hda, h.hmem, h.hpm⟩

/-- The state after edits. -/
abbrev edited (ctx : Context) (es : List Edit) (s : State) : State :=
  { s with output := applyAll ctx.original es s.output }

theorem edited_append (ctx : Context) (es es' : List Edit) (s : State) :
    edited ctx es' (edited ctx es s) = edited ctx (es ++ es') s := by
  simp [edited, applyAll_append]

theorem writeBgp_good {cfg mem pm ld da ctx s} (hg : PGood cfg mem pm ld da ctx s)
    (g : BgpAttrs → BgpAttrs) :
    writeBgp g ctx s = .ok ((), { s with output := s.output.modifyBgp g }) := by
  simp only [writeBgp, write, hg.hkind, OutputKind.hasBgpAttributes, hg.hwti]
  simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure,
    read, readThe, MonadReaderOf.read, ReaderT.read, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, monadLift, MonadLift.monadLift, liftM, hg.hkind, hg.hwti]

theorem write_good {cfg mem pm ld da ctx s} (hg : PGood cfg mem pm ld da ctx s)
    (g : Route → Route) :
    write g ctx s = .ok ((), { s with output := g s.output }) := by
  simp [write, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, monadLift, MonadLift.monadLift, liftM, hg.hwti]

theorem cse_input (cctx : CommunityContext) (k : Nat) :
    CommunitySetExpr.eval cctx (k+1) .input = .ok cctx.input := by
  rw [CommunitySetExpr.eval]; rfl

theorem cse_literal (cctx : CommunityContext) (k : Nat) (L : Array Community) :
    CommunitySetExpr.eval cctx (k+1) (.literal L) = .ok (.ofArray L) := by
  rw [CommunitySetExpr.eval]; rfl

theorem cse_union (cctx : CommunityContext) (L : Array Community) :
    CommunitySetExpr.eval cctx policyFuel (.union ⟨[.input, .literal L]⟩) =
      .ok (addComms cctx.input L) := by
  have hf : policyFuel = 254 + 1 + 1 := rfl
  rw [hf, CommunitySetExpr.eval]
  simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, cse_input, cse_literal]
  rfl

theorem any_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l <;> simp_all

theorem sound (cfg : Configuration) (mem : Community → Option Bool) (pm : String → Bool) (ld da : Bool) :
    ∀ f,
    (∀ l o es, pAll cfg mem pm ld da f l = some (o, es) → ∀ ctx s, PGood cfg mem pm ld da ctx s →
      execAll f ⟨l⟩ ctx s = .ok (o, edited ctx es s)) ∧
    (∀ p r es, pCall cfg mem pm ld da f p = some (r, es) → ∀ ctx s, PGood cfg mem pm ld da ctx s →
      callPolicy f p ctx s = .ok (r, edited ctx es s)) ∧
    (∀ st r es, pExec cfg mem pm ld da f st = some (r, es) → ∀ ctx s, PGood cfg mem pm ld da ctx s →
      exec f st ctx s = .ok (r, edited ctx es s)) ∧
    (∀ e r es, pEval cfg mem pm ld da f e = some (r, es) → ∀ ctx s, PGood cfg mem pm ld da ctx s →
      eval f e ctx s = .ok (r, edited ctx es s)) := by
  intro f
  induction f with
  | zero =>
    refine ⟨fun _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ _ h => ?_, fun _ _ _ h => ?_⟩ <;>
      simp [pAll, pCall, pExec, pEval] at h
  | succ f ih =>
    obtain ⟨hAll, hCall, hExec, hEval⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- statements in order
      intro l
      induction l with
      | nil =>
        intro o es h ctx s _
        simp [pAll, pSeq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [execAll_nil]; simp [edited, applyAll]
      | cons st rest ihl =>
        intro o es h ctx s hg
        simp only [pAll, pSeq] at h
        cases he : pExec cfg mem pm ld da f st with
        | none => simp [he] at h
        | some res =>
          obtain ⟨r, es1⟩ := res
          rw [he] at h
          rw [execAll_cons, hExec st r es1 he ctx s hg]
          by_cases hr : (r.exit || r.ret) = true
          · simp only [hr, if_true, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [hr, bind, Except.bind, pure, Except.pure]
          · simp only [hr, Bool.false_eq_true, if_false] at h
            obtain ⟨⟨o', es2⟩, h2, heq⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            have := ihl o' es2 (by simpa [pAll] using h2) ctx (edited ctx es1 s) (hg.out _)
            simp [hr, bind, Except.bind, this, edited_append]
    · -- a policy call
      intro p
      obtain ⟨nm, ⟨l⟩⟩ := p
      simp only [pCall, List.toList_toArray]
      induction l with
      | nil =>
        intro r es h ctx s hg
        simp [pSeqC] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [callPolicy_nil, hg.hda]; simp [edited, applyAll]
      | cons st rest ihl =>
        intro r es h ctx s hg
        simp only [pSeqC] at h
        cases he : pExec cfg mem pm ld da f st with
        | none => simp [he] at h
        | some res =>
          obtain ⟨r1, es1⟩ := res
          rw [he] at h
          rw [callPolicy_cons, hExec st r1 es1 he ctx s hg]
          by_cases hx : r1.exit = true
          · simp only [hx, if_true, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp [hx, bind, Except.bind, pure, Except.pure]
          · by_cases hr : r1.ret = true
            · simp only [hx, hr, Bool.false_eq_true, if_false, if_true, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp [hx, hr, bind, Except.bind, pure, Except.pure]
            · simp only [hx, hr, Bool.false_eq_true, if_false] at h
              obtain ⟨⟨r', es2⟩, h2, heq⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              have := ihl r' es2 h2 ctx (edited ctx es1 s) (hg.out _)
              simp [hx, hr, bind, Except.bind, this, edited_append]
    · -- a statement
      intro st r es h ctx s hg
      cases st with
      | static t =>
        simp only [pExec] at h
        obtain ⟨r', hr', heq⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        rw [exec]
        cases t <;> simp [pStatic] at hr' <;> subst hr' <;>
          simp [staticStatement, edited, applyAll, pure, ReaderT.pure, StateT.pure, Except.pure, bind,
            ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get,
            monadLift, MonadLift.monadLift, liftM] <;> exact hg.hld
      | setLocalPreference e =>
        cases e with
        | literal v =>
          simp only [pExec, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          rw [exec]
          simp [evalLong, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
            Except.pure, writeBgp_good hg, edited, applyAll, Edit.apply]
        | _ => simp [pExec] at h
      | setMetric e =>
        cases e with
        | literal v =>
          simp only [pExec, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          rw [exec]
          simp [evalLong, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
            Except.pure, write_good hg, edited, applyAll, Edit.apply]
        | _ => simp [pExec] at h
      | setWeight w =>
        simp only [pExec, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [exec]
        simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
          Except.pure, writeBgp_good hg, edited, applyAll, Edit.apply]
      | setOrigin o =>
        simp only [pExec, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [exec]
        simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
          Except.pure, writeBgp_good hg, edited, applyAll, Edit.apply]
      | traceable inner =>
        simp only [pExec] at h
        cases ha : pAll cfg mem pm ld da f inner.toList with
        | none => simp [ha] at h
        | some res =>
          obtain ⟨o, es1⟩ := res
          simp only [ha, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have := hAll _ _ _ ha ctx s hg
          rw [show ({ toList := inner.toList } : Array Statement) = inner from rfl] at this
          rw [exec]
          cases o <;> simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
            StateT.pure, Except.pure, this]
      | ifThen g ts fs =>
        simp only [pExec] at h
        cases hge : pEval cfg mem pm ld da f g with
        | none => simp [hge] at h
        | some res =>
          obtain ⟨gr, es1⟩ := res
          have hgv := hEval g gr es1 hge ctx s hg
          rw [hge] at h
          rw [exec]
          by_cases hx : gr.exit = true
          · simp only [hx, if_true, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
              Except.pure, hgv, hx]
          · simp only [hx, Bool.false_eq_true, if_false] at h
            cases ha : pAll cfg mem pm ld da f (if gr.value then ts else fs).toList with
            | none => simp [ha] at h
            | some res =>
              obtain ⟨o, es2⟩ := res
              simp only [ha, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              have := hAll _ _ _ ha ctx _ (hg.out (applyAll ctx.original es1 s.output))
              rw [show ({ toList := (if gr.value = true then ts else fs).toList } : Array Statement) = (if gr.value = true then ts else fs) from rfl] at this
              cases o <;> simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
                StateT.pure, Except.pure, this, hgv, hx, edited_append]
      | setCommunities e =>
        cases e with
        | union es =>
          obtain ⟨esl⟩ := es
          simp only [pExec] at h
          split at h
          · rename_i _ L
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            rw [exec]
            simp [cse_union, communityContext, readCommunities, hg.huo, hg.hrfi,
              hg.hkind, OutputKind.hasBgpAttributes, liftEval, bind, ReaderT.bind, StateT.bind,
              Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, writeBgp_good hg, edited,
              applyAll, Edit.apply, addComms, read, readThe, MonadReaderOf.read, ReaderT.read,
              monadLift, MonadLift.monadLift, liftM, StateT.lift, Array.mapM, get, getThe,
              MonadStateOf.get, StateT.get]
          · cases h
        | _ => simp [pExec] at h
      | _ => simp [pExec] at h
    · -- a boolean expression
      intro e r es h ctx s hg
      cases e with
      | call name =>
        simp only [pEval] at h
        split at h
        · rename_i p hp
          obtain ⟨⟨r1, es1⟩, h1, heq⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          have hc := hCall p r1 es1 h1 ctx { s with callExprContext := true } (hg.cec true)
          rw [eval]
          simp [lookupPolicy, hg.hcfg, hp, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
            ReaderT.pure, StateT.pure, Except.pure, read, readThe, MonadReaderOf.read, ReaderT.read,
            get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
            StateT.modifyGet, monadLift, MonadLift.monadLift, liftM, hc, edited]
        · cases h
      | conjunction es =>
        obtain ⟨l⟩ := es
        simp only [pEval, List.toList_toArray] at h
        induction l generalizing r es s with
        | nil =>
          simp [pConj] at h; obtain ⟨rfl, rfl⟩ := h
          rw [conj_nil]; simp [edited, applyAll]
        | cons e rest ihl =>
          simp only [pConj] at h
          cases he : pEval cfg mem pm ld da f e with
          | none => simp [he] at h
          | some res =>
            obtain ⟨r1, es1⟩ := res
            rw [he] at h
            rw [conj_cons, hEval e r1 es1 he ctx s hg]
            by_cases hx : r1.exit = true
            · simp only [hx, if_true, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp [hx, bind, Except.bind, pure, Except.pure]
            · by_cases hr : r1.value = true
              · simp only [hx, hr, Bool.false_eq_true, if_false, Bool.not_true] at h
                obtain ⟨⟨r', es2⟩, h2, heq⟩ := Option.map_eq_some_iff.mp h
                simp only [Prod.mk.injEq] at heq
                obtain ⟨rfl, rfl⟩ := heq
                have := ihl r' es2 (edited ctx es1 s) (hg.out _) h2
                simp [hx, hr, bind, Except.bind, this, edited_append]
              · simp only [hx, hr, Bool.false_eq_true, if_false, Bool.not_false, if_true,
                  Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simp [hx, hr, bind, Except.bind, pure, Except.pure]
      | not e =>
        simp only [pEval] at h
        obtain ⟨⟨r1, es1⟩, h1, heq⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        rw [eval]
        simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
          Except.pure, hEval e r1 es1 h1 ctx s hg]
      | matchCommunities se me =>
        cases se <;> cases me <;> simp only [pEval] at h <;> try cases h
        rename_i name
        split at h
        · rename_i m hm
          obtain ⟨cs, hcs, h⟩ := Option.bind_eq_some_iff.mp h
          split at h
          · rename_i hall
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            rw [cmatch f name ctx s m cs (hg.hcfg ▸ hm) hcs hg.huo hg.hrfi]
            have : cs.any (fun c => ctx.original.communities.contains c) =
                cs.any (fun c => (mem c).getD false) := by
              apply any_congr'
              intro c hc
              have := List.all_eq_true.mp hall c hc
              obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
              rw [hb, hg.hmem c b hb]; rfl
            simp [this, edited, applyAll]
          · cases h
        · cases h
      | matchPrefixSet ps =>
        cases ps with
        | named name =>
          simp only [pEval] at h
          split at h
          · rename_i l hl
            simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            rw [eval]
            simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
              Except.pure, read, readThe, MonadReaderOf.read, ReaderT.read, hg.hcfg, hl,
              hg.hpm name l hl, edited, applyAll]
          · cases h
        | _ => simp [pEval] at h
      | _ => simp [pEval] at h

/-! ## Totality -/

section
variable (cfg : Configuration)

mutual

def tAll : Nat → List Statement → Bool
  | 0, _ => false
  | f + 1, l => l.all fun st => tExec f st

def tCall : Nat → RoutingPolicy → Bool
  | 0, _ => false
  | f + 1, p => p.statements.toList.all fun st => tExec f st

def tExec : Nat → Statement → Bool
  | 0, _ => false
  | f + 1, st => match st with
    | .static t => (pStatic false t).isSome
    | .ifThen g ts fs => tEval f g && tAll f ts.toList && tAll f fs.toList
    | .traceable inner => tAll f inner.toList
    | .setLocalPreference (.literal _) => true
    | .setMetric (.literal _) => true
    | .setWeight _ => true
    | .setOrigin _ => true
    | .setCommunities (.union es) => match es.toList with
      | [.input, .literal _] => true
      | _ => false
    | _ => false

def tEval : Nat → BooleanExpr → Bool
  | 0, _ => false
  | f + 1, e => match e with
    | .call name => match cfg.routingPolicies.find? name with
      | some p => tCall f p
      | none => false
    | .conjunction es => es.toList.all fun e => tEval f e
    | .not e => tEval f e
    | .matchCommunities .input (.reference name) => match cfg.communitySetMatchExprs.find? name with
      | some m => (simpleMatch m).isSome
      | none => false
    | .matchPrefixSet (.named name) => (cfg.routeFilterLists.find? name).isSome
    | _ => false

end

end

theorem pStatic_isSome (ld : Bool) (t : StaticStatementType) :
    (pStatic ld t).isSome = (pStatic false t).isSome := by
  cases t <;> rfl

theorem total (cfg : Configuration) (mem : Community → Option Bool) (hmem : ∀ c, (mem c).isSome)
    (pm : String → Bool) (ld da : Bool) : ∀ f,
    (∀ l, tAll cfg f l = true → (pAll cfg mem pm ld da f l).isSome) ∧
    (∀ p, tCall cfg f p = true → (pCall cfg mem pm ld da f p).isSome) ∧
    (∀ st, tExec cfg f st = true → (pExec cfg mem pm ld da f st).isSome) ∧
    (∀ e, tEval cfg f e = true → (pEval cfg mem pm ld da f e).isSome) := by
  intro f
  induction f with
  | zero => refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;>
      simp [tAll, tCall, tExec, tEval] at h
  | succ f ih =>
    obtain ⟨hAll, hCall, hExec, hEval⟩ := ih
    have seq : ∀ l : List Statement, (∀ st ∈ l, tExec cfg f st = true) →
        (pSeq (fun st => pExec cfg mem pm ld da f st) l).isSome := by
      intro l hl
      induction l with
      | nil => rfl
      | cons st rest ihl =>
        simp only [pSeq]
        obtain ⟨⟨r, es⟩, he⟩ := Option.isSome_iff_exists.mp (hExec st (hl st (by simp)))
        simp only [he]
        split
        · rfl
        · obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp
            (ihl fun st' hst' => hl st' (List.mem_cons_of_mem _ hst'))
          simp [hres]
    have seqC : ∀ l : List Statement, (∀ st ∈ l, tExec cfg f st = true) →
        (pSeqC da (fun st => pExec cfg mem pm ld da f st) l).isSome := by
      intro l hl
      induction l with
      | nil => rfl
      | cons st rest ihl =>
        simp only [pSeqC]
        obtain ⟨⟨r, es⟩, he⟩ := Option.isSome_iff_exists.mp (hExec st (hl st (by simp)))
        simp only [he]
        split
        · rfl
        · split
          · rfl
          · obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp
              (ihl fun st' hst' => hl st' (List.mem_cons_of_mem _ hst'))
            simp [hres]
    refine ⟨fun l h => ?_, fun p h => ?_, fun st h => ?_, fun e h => ?_⟩
    · simp only [tAll, List.all_eq_true] at h
      simp only [pAll]
      exact seq l h
    · simp only [tCall, List.all_eq_true] at h
      simp only [pCall]
      exact seqC _ h
    · cases st with
      | static t =>
        simp only [tExec] at h
        simp only [pExec, Option.isSome_map]
        rw [pStatic_isSome]; exact h
      | ifThen g ts fs =>
        simp only [tExec, Bool.and_eq_true] at h
        obtain ⟨⟨hg, hts⟩, hfs⟩ := h
        simp only [pExec]
        obtain ⟨⟨gr, es⟩, hge⟩ := Option.isSome_iff_exists.mp (hEval g hg)
        simp only [hge]
        split
        · rfl
        · obtain ⟨⟨o, es'⟩, ha⟩ := Option.isSome_iff_exists.mp
            (hAll (if gr.value = true then ts else fs).toList (by by_cases hv : gr.value = true <;> simp [hv, hts, hfs]))
          simp [ha]
      | traceable inner =>
        simp only [tExec] at h
        simp only [pExec]
        obtain ⟨⟨o, es⟩, ha⟩ := Option.isSome_iff_exists.mp (hAll _ h)
        simp [ha]
      | setLocalPreference e => cases e <;> simp_all [tExec, pExec]
      | setMetric e => cases e <;> simp_all [tExec, pExec]
      | setWeight w => simp [pExec]
      | setOrigin o => simp [pExec]
      | setCommunities e =>
        cases e with
        | union es =>
          simp only [tExec] at h
          simp only [pExec]
          split at h <;> simp_all
        | _ => simp [tExec] at h
      | _ => simp [tExec] at h
    · cases e with
      | call name =>
        simp only [tEval] at h
        simp only [pEval]
        split at h
        · rename_i p hp
          simp only [Option.isSome_map]; exact hCall p h
        · cases h
      | conjunction es =>
        simp only [tEval, List.all_eq_true] at h
        simp only [pEval]
        generalize es.toList = l at h ⊢
        induction l with
        | nil => rfl
        | cons e rest ihl =>
          simp only [pConj]
          obtain ⟨⟨r, es1⟩, he⟩ := Option.isSome_iff_exists.mp (hEval e (h e (by simp)))
          simp only [he]
          split
          · rfl
          · split
            · rfl
            · obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp
                (ihl fun e' he' => h e' (List.mem_cons_of_mem _ he'))
              simp [hres]
      | not e =>
        simp only [tEval] at h
        simp only [pEval, Option.isSome_map]
        exact hEval e h
      | matchCommunities se me =>
        cases se <;> cases me <;> simp only [tEval] at h <;> try cases h
        rename_i name
        simp only [pEval]
        split at h
        · rename_i m hm

          obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp h
          simp only [hcs, Option.bind_some]
          have : cs.all (fun c => (mem c).isSome) = true := List.all_eq_true.mpr fun c _ => hmem c
          simp [this]
        · cases h
      | matchPrefixSet ps =>
        cases ps with
        | named name =>
          simp only [tEval] at h
          simp only [pEval]
          obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
          rw [hl]; rfl
        | _ => simp [tEval] at h
      | _ => simp [tEval] at h

end FatTree.Sol
