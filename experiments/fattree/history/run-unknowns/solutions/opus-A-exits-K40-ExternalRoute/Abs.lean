import LeanBatfish
import experiments.fattree.runs.trial.Qsort

/-!
# An abstract evaluator for Cisco route maps

The route maps of the fat trees only match communities (and, at the cores, the `FABRIC` prefix
list), set the local preference and the metric to literals, and add literal communities. For such
policies `absExec` computes the outcome from the memberships of a few communities in the route's
communities (`mem`) and the values of the prefix lists (`pfx`). `exec_abs` proves it sound.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Policy

/-- A write a policy of the fragment makes to the output route. -/
inductive Wr
  | lp (v : Nat)
  | metric (v : Nat)
  | comms (L : Array Community)

/-- What the oracles of the abstract evaluator say. -/
structure Oracle where
  mem : Community → Option Bool
  pfx : String → Option Bool

def csmVal (c : Configuration) (o : Oracle) : Nat → CommunitySetMatchExpr → Option Bool
  | 0, _ => none
  | _ + 2, .hasCommunity (.is x) => o.mem x
  | f + 1, .reference name =>
    match c.communitySetMatchExprs.find? name with
    | some e => csmVal c o f e
    | none => none
  | f + 1, .acl lines => aclVal f lines.toList
  | _, _ => none
where
  aclVal (f : Nat) : List (LineAction × CommunitySetMatchExpr) → Option Bool
    | [] => some false
    | (a, e) :: rest => do
      let v ← csmVal c o f e
      if v then some (a == .permit) else aclVal f rest

def guardVal (c : Configuration) (o : Oracle) : BooleanExpr → Option Bool
  | .matchCommunities .input me => csmVal c o policyFuel me
  | .matchPrefixSet (.named n) => o.pfx n
  | _ => none

def staticVal : StaticStatementType → Option Result
  | .exitAccept => some { exit := true, value := true }
  | .exitReject => some { exit := true, value := false }
  | .returnFalse => some { ret := true, value := false }
  | .returnTrue => some { ret := true, value := true }
  | _ => none

/-- The expression of `set community ... additive`: the input communities and a literal. -/
def unionLit? : CommunitySetExpr → Option (Array Community)
  | .union es => match es.toList with
    | [.input, .literal L] => some L
    | _ => none
  | _ => none

mutual
def absExec (c : Configuration) (o : Oracle) : Nat → Statement → Option (Result × List Wr)
  | 0, _ => none
  | f + 1, .static t => (staticVal t).map (·, [])
  | f + 1, .ifThen g ts fs => do
    let (gr, ws) ← absEval c o f g
    if gr.exit then some (gr, ws) else do
    let (r, ws') ← absAll c o f (if gr.value then ts else fs).toList
    some (r.getD { fallThrough := true }, ws ++ ws')
  | f + 1, .traceable inner => do
    let (r, ws) ← absAll c o f inner.toList
    some (r.getD { fallThrough := true }, ws)
  | _ + 1, .comment => some ({}, [])
  | _ + 1, .setLocalPreference (.literal v) => some ({}, [.lp (toU32 v)])
  | _ + 1, .setMetric (.literal v) => some ({}, [.metric v.toNat])
  | _ + 1, .setCommunities e => (unionLit? e).map fun L => ({}, [.comms L])
  | _ + 1, _ => none
termination_by f _ => (f, 0)

/-- `execAll`, on the list of statements. -/
def absAll (c : Configuration) (o : Oracle) : Nat → List Statement → Option (Option Result × List Wr)
  | 0, _ => none
  | f + 1, sts => absSeq c o f sts
termination_by f _ => (f, 0)

def absSeq (c : Configuration) (o : Oracle) (f : Nat) : List Statement → Option (Option Result × List Wr)
  | [] => some (none, [])
  | st :: rest => do
    let (r, ws) ← absExec c o f st
    if r.exit || r.ret then some (some r, ws) else do
      let (r', ws') ← absSeq c o f rest
      some (r', ws ++ ws')
termination_by l => (f, l.length + 1)

def absEval (c : Configuration) (o : Oracle) : Nat → BooleanExpr → Option (Result × List Wr)
  | 0, _ => none
  | _ + 1, .matchCommunities .input me => (csmVal c o policyFuel me).map ({ value := · }, [])
  | _ + 1, .matchPrefixSet (.named n) => (o.pfx n).map ({ value := · }, [])
  | f + 1, .call name =>
    match c.routingPolicies.find? name, f with
    | some p, g + 1 => do
      let (r, ws) ← absCall c o g p.statements.toList
      let r := r.getD { fallThrough := true, value := false }
      some ({ r with ret := false }, ws)
    | _, _ => none
  | f + 1, .conjunction es =>
    (absConj c o f es.toList).map fun (r, ws) => (r.getD { value := true }, ws)
  | _ + 1, _ => none
termination_by f _ => (f, 0)

def absConj (c : Configuration) (o : Oracle) (f : Nat) :
    List BooleanExpr → Option (Option Result × List Wr)
  | [] => some (none, [])
  | e :: rest => do
    let (r, ws) ← absEval c o f e
    if r.exit then some (some r, ws)
    else if !r.value then some (some { r with ret := false }, ws)
    else do
      let (r', ws') ← absConj c o f rest
      some (r', ws ++ ws')
termination_by l => (f, l.length + 1)

/-- `callPolicy`'s loop: exits and returns stop it (`some`); `none` if it falls off the end. -/
def absCall (c : Configuration) (o : Oracle) (f : Nat) : List Statement → Option (Option Result × List Wr)
  | [] => some (none, [])
  | st :: rest => do
    let (r, ws) ← absExec c o f st
    if r.exit then some (some r, ws)
    else if r.ret then some (some { r with ret := false }, ws)
    else do
      let (r', ws') ← absCall c o f rest
      some (r', ws ++ ws')
termination_by l => (f, l.length + 1)
end


/-- The communities a `setCommunities` of the fragment writes. -/
def unionVal (orig : CommunitySet) (L : Array Community) : CommunitySet :=
  CommunitySet.ofArray (orig.toArray ++ (CommunitySet.ofArray L).toArray)

def applyW (orig : CommunitySet) (r : Route) : Wr → Route
  | .lp v => r.modifyBgp ({ · with localPreference := v })
  | .metric v => { r with metric := v }
  | .comms L => r.modifyBgp ({ · with communities := unionVal orig L })

def applyWs (orig : CommunitySet) (r : Route) (ws : List Wr) : Route :=
  ws.foldl (applyW orig) r

/-- The conditions under which the abstract evaluator is sound. -/
structure Good (c : Configuration) (o : Oracle) (ctx : Context) : Prop where
  config : ctx.config = c
  useOut : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp
  mem : ∀ x b, o.mem x = some b → ctx.original.communities.contains x = b
  pfx : ∀ n b, o.pfx n = some b → ∃ l, c.routeFilterLists.find? n = some l ∧ l.permits ctx.original.network = b

abbrev Plain (s : State) : Prop :=
  s.readFromIntermediate = false ∧ s.writeToIntermediate = false ∧ s.defaultAction = false

example (c : Configuration) (o : Oracle) (ctx : Context) (hg : Good c o ctx) (t : StaticStatementType) (r : Result)
    (h : staticVal t = some r) (s : State) (r' : Result) (s' : State)
    (he : staticStatement t ctx s = .ok (r', s')) : r' = r ∧ s' = s := by
  cases t <;> simp [staticVal] at h <;> subst h <;>
    simp [staticStatement, pure, ReaderT.pure, StateT.pure, Except.pure] at he <;> simp_all


theorem anyM_is (xs : Array Community) (f : Community → EvalM Bool) (x : Community)
    (hf : ∀ y, f y = .ok (y == x)) : xs.anyM f = .ok (xs.contains x) := by
  have : f = fun y => pure (y == x) := funext fun y => hf y
  subst this
  rw [Array.anyM_pure]
  simp [pure, Except.pure, Array.any_eq, beq_iff_eq, Array.mem_iff_getElem]

theorem csm_sound (c : Configuration) (o : Oracle) (s : CommunitySet)
    (hm : ∀ x b, o.mem x = some b → s.contains x = b) (cc : CommunityContext) (hc : cc.config = c) :
    ∀ f e b, csmVal c o f e = some b → e.eval cc f s = .ok b := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
  intro e b h
  match f, e with
  | 0, _ => simp [csmVal] at h
  | f + 1, .reference name =>
    simp only [csmVal] at h
    unfold CommunitySetMatchExpr.eval
    simp only [hc]
    split at h
    · rename_i e' he'; simp only [he']; exact ih f (by omega) e' b h
    · cases h
  | f + 2, .hasCommunity m =>
    cases m with
    | is x =>
      simp only [csmVal] at h
      unfold CommunitySetMatchExpr.eval
      dsimp only
      rw [anyM_is _ _ x (fun y => by simp [CommunityMatchExpr.eval, pure, Except.pure])]
      rw [← hm x b h]; rfl
    | _ => simp [csmVal] at h
  | f + 1, .acl lines =>
    simp only [csmVal] at h
    unfold CommunitySetMatchExpr.eval
    dsimp only
    rw [← Array.forIn_toList]
    generalize lines.toList = l at h ⊢
    induction l with
    | nil => simp [csmVal.aclVal] at h; subst h; rfl
    | cons a rest ihl =>
      obtain ⟨act, e⟩ := a
      simp only [csmVal.aclVal] at h
      cases hv : csmVal c o f e with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
        have he := ih f (by omega) e v hv
        rw [List.forIn_cons]
        simp only [he, bind, Except.bind]
        cases v
        · simp only [Bool.false_eq_true, ite_false] at h ⊢
          exact ihl h
        · simp only [ite_true] at h ⊢
          cases h; rfl
  | 1, .hasCommunity _ => simp [csmVal] at h
  | f + 1, .hasSize _ => simp [csmVal] at h
  | f + 1, .matchAll _ => simp [csmVal] at h
  | f + 1, .matchAny _ => simp [csmVal] at h
  | f + 1, .not _ => simp [csmVal] at h
  | f + 1, .regex _ _ => simp [csmVal] at h


theorem guard_sound {c : Configuration} {o : Oracle} {ctx : Context} (hg : Good c o ctx)
    (g : BooleanExpr) (v : Bool) (hv : guardVal c o g = some v) (f : Nat) (s : State)
    (hs : Plain s) : eval (f + 1) g ctx s = .ok ({ value := v }, s) := by
  match g with
  | .matchCommunities .input me =>
    simp only [guardVal] at hv
    have hme := csm_sound c o ctx.original.communities hg.mem
      { config := ctx.config, input := ctx.original.communities } hg.config _ _ _ hv
    simp only [policyFuel] at hme
    simp only [eval, communityContext, readCommunities, liftEval]
    simp [read, readThe, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind, StateT.bind,
      StateT.lift, MonadLift.monadLift, monadLift, pure, ReaderT.pure, StateT.pure, Except.pure,
      Except.bind, hg.useOut, hs.1, get, getThe, MonadStateOf.get, StateT.get,
      CommunitySetExpr.eval, policyFuel, hme, liftM, ReaderT.instMonadLift, StateT.get, hs.1]
  | .matchPrefixSet (.named n) =>
    simp only [guardVal] at hv
    obtain ⟨l, hl, hp⟩ := hg.pfx n v hv
    rw [← hg.config] at hl
    simp only [eval]
    simp [read, readThe, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind, StateT.bind,
      pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, hl, hp]
  | .static _ | .call _ | .conjunction _ | .disjunction _ | .conjunctionChain _
  | .firstMatchChain _ | .not _ | .withEnvironment .. | .matchPrefixSet (.explicit _)
  | .matchProtocol _ | .matchSourceProtocol _ | .matchTag .. | .matchMetric .. | .matchLocalPreference ..
  | .matchBgpSessionType _ | .matchAsPath .. | .legacyMatchAsPath _ | .matchInterface _
  | .matchPeerAddress _ | .matchProcessAsn _ | .matchClusterListLength .. | .matchIpv4
  | .routeIsClassful => simp [guardVal] at hv
  | .matchCommunities (.literal _) _ | .matchCommunities (.union _) _
  | .matchCommunities (.difference ..) _ | .matchCommunities (.exprReference _) _
  | .matchCommunities (.setReference _) _ | .matchCommunities (.ofExprs _) _ => simp [guardVal] at hv


theorem applyWs_append (orig : CommunitySet) (r : Route) (a b : List Wr) :
    applyWs orig r (a ++ b) = applyWs orig (applyWs orig r a) b := by
  simp [applyWs, List.foldl_append]


theorem loop_sound {c : Configuration} {o : Oracle} {ctx : Context} (f : Nat)
    (g : Statement → PolicyM Result)
    (hg : ∀ st r ws, absExec c o f st = some (r, ws) → ∀ s, Plain s →
      g st ctx s = .ok (r, { s with output := applyWs ctx.original.communities s.output ws })) :
    ∀ l res ws, absSeq c o f l = some (res, ws) → ∀ s, Plain s →
      (forIn l (none, ()) fun (st : Statement) (_ : Option (Option Result) × Unit) => do
          let r ← g st
          if (r.exit || r.ret) = true then pure (ForInStep.done (some (some r), ()))
            else pure (ForInStep.yield (none, ()))) ctx s =
      .ok ((res.map some, ()), { s with output := applyWs ctx.original.communities s.output ws }) := by
  intro l
  induction l with
  | nil =>
    intro res ws h s _
    simp [absSeq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [applyWs]; rfl
  | cons st rest ih =>
    intro res ws h s hs
    simp only [absSeq] at h
    cases he : absExec c o f st with
    | none => simp [he] at h
    | some p =>
      obtain ⟨r, ws1⟩ := p
      simp only [he, Option.bind_eq_bind, Option.bind_some] at h
      have hgs := hg st r ws1 he s hs
      rw [List.forIn_cons]
      by_cases hx : (r.exit || r.ret) = true
      · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [bind, ReaderT.bind, StateT.bind, Except.bind, hgs, hx, pure, ReaderT.pure,
          StateT.pure, Except.pure]
      · simp only [hx, Bool.false_eq_true, ite_false] at h
        cases hr : absSeq c o f rest with
        | none => simp [hr] at h
        | some q =>
          obtain ⟨r2, ws2⟩ := q
          simp only [hr, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hs' : Plain { s with output := applyWs ctx.original.communities s.output ws1 } := hs
          have := ih _ _ hr _ hs'
          simp only [applyWs_append]
          simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hgs, pure, ReaderT.pure,
            StateT.pure, Except.pure] at this ⊢
          simp only [hx, Bool.false_eq_true, ite_false]
          exact (Eq.trans (by rfl) this)


theorem unionLit_eq {e : CommunitySetExpr} {L : Array Community} (h : unionLit? e = some L) :
    e = .union #[.input, .literal L] := by
  unfold unionLit? at h
  split at h
  · rename_i es
    split at h
    · rename_i L' heq
      cases h
      cases es with
      | mk l => simp at heq; subst heq; rfl
    · cases h
  · cases h

theorem union_eval (cc : CommunityContext) (L : Array Community) (f : Nat) :
    (CommunitySetExpr.union #[.input, .literal L]).eval cc (f + 2) =
      .ok (CommunitySet.ofArray (cc.input.toArray ++ (CommunitySet.ofArray L).toArray)) := by
  simp [CommunitySetExpr.eval, Array.mapM_eq_mapM_toList, pure, Except.pure, bind, Except.bind]
  simp [Functor.map, Except.map]
  congr 1
  apply Array.toList_inj.mp
  simp

theorem rbind_eq {α β : Type} (x : PolicyM α) (k : α → PolicyM β) (ctx : Context) (s : State) :
    ReaderT.bind x k ctx s = (match x ctx s with
      | .ok (a, s1) => k a ctx s1
      | .error e => .error e) := by
  simp only [ReaderT.bind, bind, StateT.bind, Except.bind]
  split <;> rename_i heq <;> simp [heq]


theorem pbind_eq {α β : Type} (x : PolicyM α) (k : α → PolicyM β) (ctx : Context) (s : State) :
    (x >>= k) ctx s = (match x ctx s with
      | .ok (a, s1) => k a ctx s1
      | .error e => .error e) := rbind_eq x k ctx s

theorem call_loop {c : Configuration} {o : Oracle} {ctx : Context} (f : Nat)
    (g : Statement → PolicyM Result)
    (hg : ∀ st r ws, absExec c o f st = some (r, ws) → ∀ s, Plain s →
      g st ctx s = .ok (r, { s with output := applyWs ctx.original.communities s.output ws })) :
    ∀ l res ws, absCall c o f l = some (res, ws) → ∀ s, Plain s →
      (forIn l (none, ()) fun (st : Statement) (_ : Option Result × Unit) => do
          let r ← g st
          if r.exit = true then pure (ForInStep.done (some r, ()))
            else
              if r.ret = true then
                pure (ForInStep.done (some { value := r.value, exit := r.exit, fallThrough := r.fallThrough }, ()))
              else pure (ForInStep.yield (none, ()))) ctx s =
      .ok ((res, ()), { s with output := applyWs ctx.original.communities s.output ws }) := by
  intro l
  induction l with
  | nil =>
    intro res ws h s _
    simp [absCall] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [applyWs]; rfl
  | cons st rest ih =>
    intro res ws h s hs
    simp only [absCall] at h
    cases he : absExec c o f st with
    | none => simp [he] at h
    | some p =>
      obtain ⟨r, ws1⟩ := p
      simp only [he, Option.bind_eq_bind, Option.bind_some] at h
      have hgs := hg st r ws1 he s hs
      rw [List.forIn_cons]
      by_cases hx : r.exit = true
      · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [bind, ReaderT.bind, StateT.bind, Except.bind, hgs, hx, pure, ReaderT.pure,
          StateT.pure, Except.pure]
      · by_cases hr : r.ret = true
        · simp only [hx, hr, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [bind, ReaderT.bind, StateT.bind, Except.bind, hgs, hx, hr, pure, ReaderT.pure,
            StateT.pure, Except.pure]
        · simp only [hx, hr, Bool.false_eq_true, ite_false] at h
          cases hr2 : absCall c o f rest with
          | none => simp [hr2] at h
          | some q =>
            obtain ⟨r2, ws2⟩ := q
            simp only [hr2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hs' : Plain { s with output := applyWs ctx.original.communities s.output ws1 } := hs
            have := ih _ _ hr2 _ hs'
            simp only [applyWs_append]
            simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hgs, pure,
              StateT.pure, Except.pure] at this ⊢
            simp only [hx, hr, Bool.false_eq_true, ite_false]
            exact (Eq.trans (by rfl) this)

theorem conj_loop {c : Configuration} {o : Oracle} {ctx : Context} (f : Nat)
    (g : BooleanExpr → PolicyM Result)
    (hg : ∀ e r ws, absEval c o f e = some (r, ws) → ∀ s, Plain s →
      g e ctx s = .ok (r, { s with output := applyWs ctx.original.communities s.output ws })) :
    ∀ l res ws, absConj c o f l = some (res, ws) → ∀ s, Plain s →
      ((forIn l (none, ()) fun (c : BooleanExpr) (_ : Option Result × Unit) => do
          let r ← g c
          if r.exit = true then pure (ForInStep.done (some r, ()))
            else
              if (!r.value) = true then
                pure (ForInStep.done (some { value := r.value, exit := r.exit, fallThrough := r.fallThrough }, ()))
              else pure (ForInStep.yield (none, ())))) ctx s =
      .ok ((res, ()), { s with output := applyWs ctx.original.communities s.output ws }) := by
  intro l
  induction l with
  | nil =>
    intro res ws h s _
    simp [absConj] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [applyWs]; rfl
  | cons e rest ih =>
    intro res ws h s hs
    simp only [absConj] at h
    cases he : absEval c o f e with
    | none => simp [he] at h
    | some p =>
      obtain ⟨r, ws1⟩ := p
      simp only [he, Option.bind_eq_bind, Option.bind_some] at h
      have hgs := hg e r ws1 he s hs
      rw [List.forIn_cons]
      by_cases hx : r.exit = true
      · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [bind, ReaderT.bind, StateT.bind, Except.bind, hgs, hx, pure, ReaderT.pure,
          StateT.pure, Except.pure]
      · by_cases hr : (!r.value) = true
        · simp only [hx, hr, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [bind, ReaderT.bind, StateT.bind, Except.bind, hgs, hx, hr, pure, ReaderT.pure,
            StateT.pure, Except.pure]
        · simp only [hx, hr, Bool.false_eq_true, ite_false] at h
          cases hr2 : absConj c o f rest with
          | none => simp [hr2] at h
          | some q =>
            obtain ⟨r2, ws2⟩ := q
            simp only [hr2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hs' : Plain { s with output := applyWs ctx.original.communities s.output ws1 } := hs
            have := ih _ _ hr2 _ hs'
            simp only [applyWs_append]
            simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hgs, pure,
              StateT.pure, Except.pure] at this ⊢
            simp only [hx, hr, Bool.false_eq_true, ite_false]
            exact (Eq.trans (by rfl) this)

theorem sound {c : Configuration} {o : Oracle} {ctx : Context} (hg : Good c o ctx) :
    ∀ f, (∀ st r ws, absExec c o f st = some (r, ws) → ∀ s, Plain s →
      exec f st ctx s = .ok (r, { s with output := applyWs ctx.original.communities s.output ws })) ∧
    (∀ e r ws, absEval c o f e = some (r, ws) → ∀ s, Plain s →
      eval f e ctx s = .ok (r, { s with output := applyWs ctx.original.communities s.output ws })) := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
  refine ⟨?_, ?_⟩
  · intro st r ws h s hs
    match f, st with
    | 0, _ => simp [absExec] at h
    | f + 1, .static t =>
      simp only [absExec] at h
      cases ht : staticVal t with
      | none => simp [ht] at h
      | some r0 =>
        simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases t <;> simp [staticVal] at ht <;> subst ht <;>
          simp [exec, staticStatement, pure, ReaderT.pure, StateT.pure, Except.pure, applyWs]
    | f + 1, .comment =>
      simp only [absExec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [exec, pure, ReaderT.pure, StateT.pure, Except.pure, applyWs]
    | f + 1, .setLocalPreference e =>
      cases e with
      | literal v => ?_
      | _ => simp [absExec] at h
      simp only [absExec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [exec, evalLong, writeBgp, write, hg.kind, OutputKind.hasBgpAttributes, hs.2.1, applyWs,
        applyW, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
        Except.pure, read, readThe, MonadReaderOf.read, ReaderT.read, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet, ReaderT.instMonadLift, liftM, monadLift,
        MonadLift.monadLift]
    | f + 1, .setMetric e =>
      cases e with
      | literal v => ?_
      | _ => simp [absExec] at h
      simp only [absExec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [exec, evalLong, write, hs.2.1, applyWs,
        applyW, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
        Except.pure, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet, ReaderT.instMonadLift, liftM, monadLift,
        MonadLift.monadLift]
    | f + 1, .setCommunities e =>
      simp only [absExec] at h
      cases hu : unionLit? e with
      | none => simp [hu] at h
      | some L =>
        simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [unionLit_eq hu]
        simp [exec, writeBgp, write, hg.kind, OutputKind.hasBgpAttributes, hs.2.1, applyWs,
          applyW, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
          Except.pure, read, readThe, MonadReaderOf.read, ReaderT.read, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, ReaderT.instMonadLift, liftM, monadLift,
          MonadLift.monadLift, communityContext, readCommunities, hg.useOut, hs.1, liftEval,
          get, getThe, MonadStateOf.get, StateT.get, unionVal]
        simp only [policyFuel, union_eval]
        simp [StateT.lift, hs.2.1, bind, Except.bind, pure, Except.pure]
        obtain ⟨h1, h2, h3⟩ := hs; cases s; simp_all
    | f + 1, .ifThen g ts fs =>
      simp only [absExec] at h
      cases hv : absEval c o f g with
      | none => simp [hv] at h
      | some gp =>
      obtain ⟨gr, gws⟩ := gp
      have hguard := (ih f (by omega)).2 g gr gws hv s hs
      simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
      have hs' : Plain { s with output := applyWs ctx.original.communities s.output gws } := hs
      by_cases hx : gr.exit = true
      · simp only [hx, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold exec
        simp only []
        rw [pbind_eq, hguard]
        simp [hx, pure, ReaderT.pure, StateT.pure, Except.pure]
      · simp only [hx, Bool.false_eq_true, ite_false] at h
        cases ha : absAll c o f (if gr.value then ts else fs).toList with
        | none => simp [ha] at h
        | some p =>
        obtain ⟨r0, ws0⟩ := p
        simp only [ha, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        match f with
        | 0 => simp [absAll] at ha
        | f + 1 =>
          simp only [absAll] at ha
          have hloop := loop_sound f (exec f)
            (fun st r ws h s hs => (ih f (by omega)).1 st r ws h s hs) _ _ _ ha _ hs'
          unfold exec
          simp only []
          rw [pbind_eq, hguard]
          simp only [hx, Bool.false_eq_true, ite_false]
          unfold execAll
          rw [← Array.forIn_toList]
          rw [pbind_eq, pbind_eq, hloop]
          simp only [applyWs_append]
          cases r0 <;> rfl
    | f + 1, .traceable inner =>
      simp only [absExec] at h
      cases ha : absAll c o f inner.toList with
      | none => simp [ha] at h
      | some p =>
        obtain ⟨r0, ws0⟩ := p
        simp only [ha, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        match f with
        | 0 => simp [absAll] at ha
        | f + 1 =>
          simp only [absAll] at ha
          have hloop := loop_sound f (exec f)
            (fun st r ws h s hs => (ih f (by omega)).1 st r ws h s hs) _ _ _ ha s hs
          unfold exec
          simp only []
          unfold execAll
          rw [← Array.forIn_toList]
          try simp only [Bool.false_eq_true, ite_false]
          rw [pbind_eq, pbind_eq, hloop]
          cases r0 <;> rfl
    | f + 1, .call _ | f + 1, .setDefaultPolicy _ | f + 1, .setTag _ | f + 1, .setDefaultTag _
    | f + 1, .setWeight _ | f + 1, .setOrigin _ | f + 1, .setNextHop _
    | f + 1, .setAdministrativeCost _ | f + 1, .setOspfMetricType _ | f + 1, .prependAsPath _
    | f + 1, .excludeAsPath _ => simp [absExec] at h



  · intro e r ws h s hs
    match f, e with
    | 0, _ => simp [absEval] at h
    | f + 1, .matchCommunities .input me =>
      simp only [absEval] at h
      cases hv : csmVal c o policyFuel me with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [guard_sound hg _ v (by simp [guardVal, hv]) f s hs]
        simp [applyWs]
    | f + 1, .matchPrefixSet (.named n) =>
      simp only [absEval] at h
      cases hv : o.pfx n with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [guard_sound hg _ v (by simp [guardVal, hv]) f s hs]
        simp [applyWs]
    | f + 1, .conjunction es =>
      simp only [absEval] at h
      cases hc : absConj c o f es.toList with
      | none => simp [hc] at h
      | some q =>
      obtain ⟨r0, ws0⟩ := q
      simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := conj_loop f (eval f) (fun e r ws h s hs => (ih f (by omega)).2 e r ws h s hs) _ _ _ hc s hs
      unfold eval
      simp only []
      rw [← Array.forIn_toList, pbind_eq, this]
      cases r0 <;> rfl
    | f + 1, .call name =>
      unfold absEval at h
      split at h
      · rename_i p g hp
        cases hc : absCall c o g p.statements.toList with
        | none => simp [hc] at h
        | some q =>
        obtain ⟨r0, ws0⟩ := q
        simp only [hc, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hs1 : Plain { s with callExprContext := true } := hs
        have hl := call_loop g (exec g) (fun st r ws h s hs => (ih g (by omega)).1 st r ws h s hs)
          _ _ _ hc _ hs1
        have hcall : callPolicy (g + 1) p ctx { s with callExprContext := true } =
            .ok (r0.getD { fallThrough := true, value := false },
              { s with callExprContext := true,
                       output := applyWs ctx.original.communities s.output ws0 }) := by
          unfold callPolicy
          rw [← Array.forIn_toList, pbind_eq, hl]
          cases r0
          · simp [hs.2.2, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
              MonadLift.monadLift, StateT.lift, ReaderT.instMonadLift, bind, ReaderT.bind,
              StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
          · rfl
        unfold eval
        simp only [lookupPolicy, hg.config, hp, bind, ReaderT.bind, StateT.bind, Except.bind,
          read, readThe, MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure,
          Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
          MonadLift.monadLift, StateT.lift, ReaderT.instMonadLift, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet]
        erw [hcall]
      · cases h
    | f + 1, .static _ | f + 1, .disjunction _ | f + 1, .conjunctionChain _
    | f + 1, .firstMatchChain _ | f + 1, .not _ | f + 1, .withEnvironment ..
    | f + 1, .matchPrefixSet (.explicit _) | f + 1, .matchProtocol _ | f + 1, .matchSourceProtocol _
    | f + 1, .matchTag .. | f + 1, .matchMetric .. | f + 1, .matchLocalPreference ..
    | f + 1, .matchBgpSessionType _ | f + 1, .matchAsPath .. | f + 1, .legacyMatchAsPath _
    | f + 1, .matchInterface _ | f + 1, .matchPeerAddress _ | f + 1, .matchProcessAsn _
    | f + 1, .matchClusterListLength .. | f + 1, .matchIpv4 | f + 1, .routeIsClassful =>
      simp [absEval] at h
    | f + 1, .matchCommunities (.literal _) _ | f + 1, .matchCommunities (.union _) _
    | f + 1, .matchCommunities (.difference ..) _ | f + 1, .matchCommunities (.exprReference _) _
    | f + 1, .matchCommunities (.setReference _) _ | f + 1, .matchCommunities (.ofExprs _) _ =>
      simp [absEval] at h

/-- What a policy run from `process` decides: `none` if the abstract evaluator cannot tell. -/
def absPolicy (c : Configuration) (o : Oracle) (policy : RoutingPolicy) : Option (Bool × List Wr) :=
  (absCall c o (policyFuel - 1) policy.statements.toList).map fun (r, ws) =>
    ((r.map (·.value)).getD false, ws)

/-- **The abstract evaluator is sound** for a policy run from `process`. -/
theorem process_abs {c : Configuration} {o : Oracle} {ctx : Context} (hg : Good c o ctx)
    (policy : RoutingPolicy) (out : Route) (acc : Bool) (ws : List Wr)
    (h : absPolicy c o policy = some (acc, ws)) :
    process ctx policy out =
      .ok { accepted := acc, output := applyWs ctx.original.communities out ws } := by
  unfold absPolicy at h
  cases hc : absCall c o (policyFuel - 1) policy.statements.toList with
  | none => simp [hc] at h
  | some p =>
  obtain ⟨r, ws0⟩ := p
  simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hl := call_loop (policyFuel - 1) (exec (policyFuel - 1)) ((sound hg (policyFuel - 1)).1)
    _ _ _ hc { output := out } ⟨rfl, rfl, rfl⟩
  have hcall : callPolicy policyFuel policy ctx { output := out } =
      .ok ({ value := (r.map (·.value)).getD false, exit := (r.map (·.exit)).getD false,
             fallThrough := (r.map (·.fallThrough)).getD true, ret := (r.map (·.ret)).getD false },
           { output := applyWs ctx.original.communities out ws0 }) := by
    show callPolicy (policyFuel - 1 + 1) policy ctx { output := out } = _
    unfold callPolicy
    rw [← Array.forIn_toList, pbind_eq, hl]
    cases r <;> rfl
  simp only [process, ReaderT.run, StateT.run, hcall, bind, Except.bind, pure, Except.pure]
  simp


/-! ## Community sets -/

theorem mem_dedupFold (l : List Community) :
    ∀ (acc : Array Community) (x : Community),
      x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔
        x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil => intro acc x; simp
  | cons c rest ih =>
    intro acc x
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i h
      have hc : c ∈ acc := by
        simp only [beq_iff_eq] at h
        exact Array.mem_of_back? h
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl hc
          · exact Or.inr h
    · simp only [Array.mem_push, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem contains_ofArray (cs : Array Community) (x : Community) :
    (CommunitySet.ofArray cs).contains x = cs.contains x := by
  unfold CommunitySet.ofArray CommunitySet.contains
  simp only []
  rw [← Array.foldl_toList]
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem]
  rw [mem_dedupFold]
  simp only [Array.mem_toList_iff, mem_qsort]
  simp

theorem contains_unionVal (orig : CommunitySet) (L : Array Community) (x : Community) :
    (unionVal orig L).contains x = (orig.contains x || L.contains x) := by
  unfold unionVal
  rw [contains_ofArray]
  simp only [Array.contains_append]
  rw [show (CommunitySet.ofArray L).toArray.contains x = (CommunitySet.ofArray L).contains x from rfl,
    contains_ofArray]
  rfl

end FatTreeProof
