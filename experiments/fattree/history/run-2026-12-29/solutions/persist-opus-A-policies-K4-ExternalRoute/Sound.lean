import experiments.fattree.runs.trial.Abs

/-!
# Soundness of the abstract evaluator

`sound`: when what `AEnv` says of the original route is true (`Snd`), every result of the real
interpreter is among the outcomes `ai` computes, and the output route is the original output
with the outcome's edits applied.
-/

namespace Company.Abs

open LeanBatfish LeanBatfish.Policy

/-! ## The loops of the interpreter, as recursions on lists -/

def execAllL (f : Nat) : List Statement → PolicyM (Option Result)
  | [] => pure none
  | st :: sts => do
    let r ← exec f st
    if r.exit || r.ret then return some r
    execAllL f sts

theorem execAll_eq (f : Nat) (sts : List Statement) : execAll (f + 1) ⟨sts⟩ = execAllL f sts := by
  simp only [execAll]
  rw [← Array.forIn_toList]
  induction sts with
  | nil => simp [execAllL]
  | cons st sts ih =>
    simp only [List.forIn_cons, execAllL, bind_assoc]
    congr 1
    funext r
    split
    · simp
    · simp only [pure_bind]
      exact ih

def callL (f : Nat) : List Statement → PolicyM Result
  | [] => do return { fallThrough := true, value := (← get).defaultAction }
  | st :: sts => do
    let r ← exec f st
    if r.exit then return r
    if r.ret then return { r with ret := false }
    callL f sts

theorem callPolicy_eq (f : Nat) (p : RoutingPolicy) : callPolicy (f + 1) p = callL f p.statements.toList := by
  simp only [callPolicy]
  rw [← Array.forIn_toList]
  generalize p.statements.toList = sts
  induction sts with
  | nil => simp [callL]
  | cons st sts ih =>
    simp only [List.forIn_cons, callL, bind_assoc]
    congr 1
    funext r
    split
    · simp
    · split
      · simp
      · simp only [pure_bind]
        exact ih

def conjL (f : Nat) : List BooleanExpr → PolicyM Result
  | [] => pure { value := true }
  | e :: es => do
    let r ← eval f e
    if r.exit then return r
    if !r.value then return { r with ret := false }
    conjL f es

theorem eval_conj_eq (f : Nat) (es : Array BooleanExpr) :
    eval (f + 1) (.conjunction es) = conjL f es.toList := by
  simp only [eval]
  rw [← Array.forIn_toList]
  generalize es.toList = l
  induction l with
  | nil => simp [conjL]
  | cons e l ih =>
    simp only [List.forIn_cons, conjL, bind_assoc]
    congr 1
    funext r
    split
    · simp
    · split
      · simp
      · simp only [pure_bind]
        exact ih

/-! ## Running monadic code -/

theorem pbind_ok {α β : Type} {x : PolicyM α} {g : α → PolicyM β} {ctx : Context} {s s'' : State} {b : β}
    (h : (x >>= g) ctx s = .ok (b, s'')) : ∃ a s', x ctx s = .ok (a, s') ∧ g a ctx s' = .ok (b, s'') := by
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    exact ⟨v.1, v.2, hv, h⟩

theorem ppure_ok {α : Type} {a b : α} {ctx : Context} {s s' : State}
    (h : (pure a : PolicyM α) ctx s = .ok (b, s')) : a = b ∧ s = s' := by
  simp only [pure, ReaderT.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h

/-- What the abstract environment says of the original route is true. -/
structure Snd (c : Configuration) (E : AEnv) (ctx : Context) : Prop where
  cfg : ctx.config = c
  useOut : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp
  comm : ∀ x b, E.comm x = some b → ctx.original.communities.contains x = b
  asl : ∀ l b, E.aslist l = some b → l.permits ctx.original.asPath = .ok b
  rfl' : ∀ l b, E.rfl l = some b → l.permits ctx.original.network = b
  proto : ctx.original.protocol = E.proto

/-- A state of the interpreter that the edits `es` describe. -/
structure Corr (orig : Route) (out0 : Route) (es : List Edit) (s : State) : Prop where
  out : s.output = applyEdits orig es out0
  dA : s.defaultAction = false
  rd : s.readFromIntermediate = false
  wr : s.writeToIntermediate = false
  sup : s.suppressed = none
  lda : s.localDefaultAction = false

theorem mem_bindO {α β : Type} {xs : Outs α} {f : α → List Edit → Option (Outs β)} {outs : Outs β}
    (h : bindO xs f = some outs) {a : α} {es : List Edit} (ha : (a, es) ∈ xs) :
    ∃ ys, f a es = some ys ∧ ∀ y ∈ ys, y ∈ outs := by
  induction xs generalizing outs with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨a', es'⟩ := x
    simp only [bindO] at h
    split at h
    · rename_i x y hx hr
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp ha with he | ha
      · cases he; exact ⟨x, hx, fun z hz => List.mem_append_left _ hz⟩
      · obtain ⟨ys, hys, hsub⟩ := ih hr ha
        exact ⟨ys, hys, fun z hz => List.mem_append_right _ (hsub z hz)⟩
    · cases h

theorem run_bind {α β : Type} (x : PolicyM α) (g : α → PolicyM β) (ctx : Context) (s : State) :
    (x >>= g) ctx s = (match x ctx s with | .error e => .error e | .ok v => g v.1 ctx v.2) := by
  cases h : x ctx s <;> simp [bind, ReaderT.bind, StateT.bind, Except.bind, h]
theorem run_pure {α : Type} (a : α) (ctx : Context) (s : State) : (pure a : PolicyM α) ctx s = .ok (a, s) := rfl
theorem run_read (ctx : Context) (s : State) : (read : PolicyM Context) ctx s = .ok (ctx, s) := rfl
theorem run_get (ctx : Context) (s : State) : (get : PolicyM State) ctx s = .ok (s, s) := rfl
theorem run_modify (f : State → State) (ctx : Context) (s : State) :
    (modify f : PolicyM Unit) ctx s = .ok ((), f s) := rfl
theorem run_ite {α : Type} (c : Prop) [Decidable c] (x y : PolicyM α) (ctx : Context) (s : State) :
    (if c then x else y) ctx s = if c then x ctx s else y ctx s := by split <;> rfl
theorem run_liftEval {α : Type} (x : EvalM α) (ctx : Context) (s : State) :
    (liftEval x : PolicyM α) ctx s = (match x with | .ok a => .ok (a, s) | .error e => .error e) := by
  cases x <;> rfl

theorem hasComm_eval (cctx : CommunityContext) (x : Community) (s : CommunitySet) (n : Nat) :
    CommunitySetMatchExpr.eval cctx (n + 2) (.hasCommunity (.is x)) s = .ok (s.contains x) := by
  simp only [CommunitySetMatchExpr.eval, CommunityMatchExpr.eval, Array.anyM_pure, CommunitySet.contains,
    Array.contains_eq_any_beq]
  congr 2; funext c; exact Bool.beq_comm

theorem aSetMatchBase_sound (E : AEnv) (cctx : CommunityContext) (s : CommunitySet)
    (hcomm : ∀ x b, E.comm x = some b → s.contains x = b) (n : Nat) (e : CommunitySetMatchExpr) (v : Bool)
    (h : aSetMatchBase E e = some v) : CommunitySetMatchExpr.eval cctx (n + 2) e s = .ok v := by
  unfold aSetMatchBase at h
  split at h
  · rename_i x; rw [hasComm_eval, hcomm x v h]
  · cases h

theorem aAcl_sound (E : AEnv) (cctx : CommunityContext) (s : CommunitySet)
    (hcomm : ∀ x b, E.comm x = some b → s.contains x = b) (n : Nat) (lines : Array (LineAction × CommunitySetMatchExpr))
    (v : Bool) (h : aAcl E lines.toList = some v) :
    CommunitySetMatchExpr.eval cctx (n + 3) (.acl lines) s = .ok v := by
  rw [CommunitySetMatchExpr.eval]
  rw [← Array.forIn_toList]
  generalize lines.toList = l at h
  induction l with
  | nil => simp [aAcl] at h; subst h; rfl
  | cons p l ih =>
    obtain ⟨a, e⟩ := p
    simp only [aAcl] at h
    cases he : aSetMatchBase E e with
    | none => simp [he] at h
    | some w =>
      simp only [he, Option.bind_eq_bind, Option.bind_some] at h
      have hev := aSetMatchBase_sound E cctx s hcomm (n + 0) e w he
      simp only [List.forIn_cons]
      simp only [Nat.add_zero] at hev
      cases w with
      | true =>
        simp only [↓reduceIte, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [hev, bind, Except.bind, pure, Except.pure]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        simp only [hev, bind, Except.bind, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
        exact ih h

theorem aSetMatch_sound (c : Configuration) (E : AEnv) (cctx : CommunityContext) (hc : cctx.config = c)
    (s : CommunitySet) (hcomm : ∀ x b, E.comm x = some b → s.contains x = b)
    (me : CommunitySetMatchExpr) (v : Bool) (h : aSetMatch c E me = some v) :
    CommunitySetMatchExpr.eval cctx policyFuel me s = .ok v := by
  unfold aSetMatch at h
  split at h
  · rename_i name
    show CommunitySetMatchExpr.eval cctx (255 + 1) (.reference name) s = .ok v
    rw [CommunitySetMatchExpr.eval, hc]
    split at h
    · rename_i x hx
      rw [hx]
      show CommunitySetMatchExpr.eval cctx (253 + 2) _ s = _
      rw [hasComm_eval, hcomm x v h]
    · rename_i lines hx
      rw [hx]
      exact aAcl_sound E cctx s hcomm 252 lines v h
    · cases h
  · cases h


theorem mapM_two {α β : Type} (f : α → EvalM β) (a b : α) :
    #[a, b].mapM f = (do let x ← f a; let y ← f b; pure #[x, y]) := by
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, map_bind, map_pure]

theorem union_eval (cctx : CommunityContext) (L : Array Community) :
    CommunitySetExpr.eval cctx policyFuel (.union #[.input, .literal L]) = .ok (unionComms cctx.input L) := by
  show CommunitySetExpr.eval cctx 256 _ = _
  rw [CommunitySetExpr.eval, mapM_two]
  rfl

/-- The real result, with the state it ends in, is among the abstract outcomes. -/
def Among (orig out0 : Route) {α : Type} (outs : Outs α) (r : α) (s' : State) : Prop :=
  ∃ es', (r, es') ∈ outs ∧ Corr orig out0 es' s'

theorem sound (c : Configuration) (E : AEnv) (ctx : Context) (hS : Snd c E ctx) (out0 : Route) : ∀ f,
    (∀ sts es outs, (ai c E false f).execAll sts es = some outs → ∀ s r s', Corr ctx.original out0 es s →
      execAll f ⟨sts⟩ ctx s = .ok (r, s') → Among ctx.original out0 outs r s') ∧
    (∀ p es outs, (ai c E false f).call p es = some outs → ∀ s r s', Corr ctx.original out0 es s →
      callPolicy f p ctx s = .ok (r, s') → Among ctx.original out0 outs r s') ∧
    (∀ st es outs, (ai c E false f).exec st es = some outs → ∀ s r s', Corr ctx.original out0 es s →
      exec f st ctx s = .ok (r, s') → Among ctx.original out0 outs r s') ∧
    (∀ e es outs, (ai c E false f).eval e es = some outs → ∀ s r s', Corr ctx.original out0 es s →
      eval f e ctx s = .ok (r, s') → Among ctx.original out0 outs r s') := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [ai] at h
  | succ f ih =>
    obtain ⟨ihA, ihC, ihX, ihE⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- execAll
      intro sts es outs h s r s' hc hr
      rw [execAll_eq] at hr
      simp only [ai] at h
      induction sts generalizing es outs s with
      | nil =>
        simp only [loopExecAll, Option.some.injEq] at h; subst h
        simp only [execAllL, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨es, by simp, hc⟩
      | cons st sts ihl =>
        simp only [loopExecAll] at h
        cases hx : (ai c E false f).exec st es with
        | none => simp [hx] at h
        | some rs =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
          simp only [execAllL, run_bind] at hr
          cases hr1 : exec f st ctx s with
          | error e => simp [hr1] at hr
          | ok v =>
            obtain ⟨r1, s1⟩ := v
            simp only [hr1] at hr
            obtain ⟨es1, hmem1, hc1⟩ := ihX st es rs hx s r1 s1 hc hr1
            obtain ⟨ys, hys, hsub⟩ := mem_bindO h hmem1
            split at hys
            · rename_i hcond
              simp only [hcond, ↓reduceIte, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              simp only [Option.some.injEq] at hys; subst hys
              exact ⟨es1, hsub _ (by simp), hc1⟩
            · rename_i hcond
              simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hr
              obtain ⟨es2, hm2, hc2⟩ := ihl es1 ys s1 hc1 hr hys
              exact ⟨es2, hsub _ hm2, hc2⟩
    · -- call
      intro p es outs h s r s' hc hr
      rw [callPolicy_eq] at hr
      simp only [ai] at h
      generalize p.statements.toList = sts at h hr
      induction sts generalizing es outs s with
      | nil =>
        simp only [loopCall, Option.some.injEq] at h; subst h
        simp only [callL, run_bind, run_get, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨es, by simp [hc.dA], hc⟩
      | cons st sts ihl =>
        simp only [loopCall] at h
        cases hx : (ai c E false f).exec st es with
        | none => simp [hx] at h
        | some rs =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
          simp only [callL, run_bind] at hr
          cases hr1 : exec f st ctx s with
          | error e => simp [hr1] at hr
          | ok v =>
            obtain ⟨r1, s1⟩ := v
            simp only [hr1] at hr
            obtain ⟨es1, hmem1, hc1⟩ := ihX st es rs hx s r1 s1 hc hr1
            obtain ⟨ys, hys, hsub⟩ := mem_bindO h hmem1
            by_cases hex : r1.exit = true
            · simp only [hex, ↓reduceIte, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr hys
              obtain ⟨rfl, rfl⟩ := hr
              simp only [Option.some.injEq] at hys; subst hys
              exact ⟨es1, hsub _ (by simp), hc1⟩
            · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hr hys
              by_cases hret : r1.ret = true
              · simp only [hret, ↓reduceIte, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr hys
                obtain ⟨rfl, rfl⟩ := hr
                simp only [Option.some.injEq] at hys; subst hys
                exact ⟨es1, hsub _ (by simp), hc1⟩
              · simp only [hret, Bool.false_eq_true, ↓reduceIte] at hr hys
                obtain ⟨es2, hm2, hc2⟩ := ihl es1 ys s1 hc1 hys hr
                exact ⟨es2, hsub _ hm2, hc2⟩
    · -- exec
      intro st es outs h s r s' hc hr
      cases st with
      | static t =>
        simp only [ai] at h
        cases ht : staticA false t with
        | none => simp [ht] at h
        | some r0 =>
          simp only [ht, Option.map_some, Option.some.injEq] at h; subst h
          simp only [exec] at hr
          cases t <;> simp only [staticA, reduceCtorEq, Option.some.injEq] at ht <;> subst ht <;>
            simp only [staticStatement, run_pure, run_bind, run_get, Except.ok.injEq, Prod.mk.injEq] at hr <;>
            obtain ⟨rfl, rfl⟩ := hr <;> exact ⟨es, by simp [hc.dA, hc.lda], hc⟩
      | ifThen g ts fs =>
        simp only [ai] at h
        cases hg : (ai c E false f).eval g es with
        | none => simp [hg] at h
        | some gs =>
          simp only [hg, Option.bind_eq_bind, Option.bind_some] at h
          simp only [exec, run_bind] at hr
          cases hr1 : eval f g ctx s with
          | error e => simp [hr1] at hr
          | ok v =>
            obtain ⟨g1, s1⟩ := v
            simp only [hr1] at hr
            obtain ⟨es1, hm1, hc1⟩ := ihE g es gs hg s g1 s1 hc hr1
            obtain ⟨ys, hys, hsub⟩ := mem_bindO h hm1
            by_cases hex : g1.exit = true
            · simp only [hex, ↓reduceIte, run_pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hr hys
              obtain ⟨rfl, rfl⟩ := hr; subst hys
              exact ⟨es1, hsub _ (by simp), hc1⟩
            · simp only [hex, Bool.false_eq_true, ↓reduceIte, run_bind] at hr hys
              cases hb : (ai c E false f).execAll (if g1.value = true then ts else fs).toList es1 with
              | none => simp [hb] at hys
              | some rs =>
                simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hys
                subst hys
                cases hr2 : execAll f (if g1.value = true then ts else fs) ctx s1 with
                | error e => simp [hr2] at hr
                | ok w =>
                  obtain ⟨o, s2⟩ := w
                  simp only [hr2] at hr
                  have hr2' : execAll f ⟨(if g1.value = true then ts else fs).toList⟩ ctx s1 = .ok (o, s2) := by
                    simpa using hr2
                  obtain ⟨es2, hm2, hc2⟩ := ihA _ es1 rs hb s1 o s2 hc1 hr2'
                  have hrr : r = unwrap o ∧ s' = s2 := by
                    cases o <;> simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hr <;>
                      exact ⟨hr.1.symm, hr.2.symm⟩
                  obtain ⟨rfl, rfl⟩ := hrr
                  exact ⟨es2, hsub _ (List.mem_map.mpr ⟨(o, es2), hm2, rfl⟩), hc2⟩
      | comment =>
        simp only [ai, Option.some.injEq] at h; subst h
        simp only [exec, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨es, by simp, hc⟩
      | setLocalPreference e =>
        cases e <;> simp only [ai, reduceCtorEq] at h
        rename_i v
        simp only [Option.some.injEq] at h; subst h
        simp only [exec, evalLong, writeBgp, write, run_bind, run_pure, run_read, run_modify, hS.kind,
          OutputKind.hasBgpAttributes, ↓reduceIte, hc.wr, Bool.false_eq_true, Except.ok.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨.lp v :: es, by simp, ⟨by simp [applyEdits, applyEdit, hc.out], by simp [hc.dA], by simp [hc.rd], by simp [hc.wr], by simp [hc.sup], by simp [hc.lda]⟩⟩
      | setMetric e =>
        cases e <;> simp only [ai, reduceCtorEq] at h
        rename_i v
        simp only [Option.some.injEq] at h; subst h
        simp only [exec, evalLong, write, run_bind, run_pure, run_modify, ↓reduceIte, hc.wr,
          Bool.false_eq_true, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨.metric v :: es, by simp, ⟨by simp [applyEdits, applyEdit, hc.out], by simp [hc.dA], by simp [hc.rd], by simp [hc.wr], by simp [hc.sup], by simp [hc.lda]⟩⟩
      | setCommunities e =>
        simp only [ai] at h
        cases hu : unionLit e with
        | none => simp [hu] at h
        | some L =>
          simp only [hu, Option.map_some, Option.some.injEq] at h; subst h
          have he : e = .union #[.input, .literal L] := by
            unfold unionLit at hu
            split at hu
            · rename_i es'
              split at hu
              · rename_i L' hl
                simp only [Option.some.injEq] at hu; subst hu
                cases es'; simp only [Array.toList] at hl; subst hl; rfl
              · cases hu
            · cases hu
          subst he
          simp only [exec, communityContext, readCommunities, writeBgp, write, run_bind, run_pure,
            run_read, run_get, run_modify, run_liftEval, hS.kind, hS.useOut, hc.rd, hc.wr,
            OutputKind.hasBgpAttributes, ↓reduceIte, Bool.false_and, Bool.false_eq_true] at hr
          simp only [union_eval, Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact ⟨.comms L :: es, by simp, ⟨by simp [applyEdits, applyEdit, hc.out, unionComms], by simp [hc.dA], by simp [hc.rd], by simp [hc.wr], by simp [hc.sup], by simp [hc.lda]⟩⟩
      | traceable inner =>
        simp only [ai] at h
        cases hb : (ai c E false f).execAll inner.toList es with
        | none => simp [hb] at h
        | some rs =>
          simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          simp only [exec, run_bind] at hr
          cases hr2 : execAll f inner ctx s with
          | error e => simp [hr2] at hr
          | ok w =>
            obtain ⟨o, s2⟩ := w
            simp only [hr2] at hr
            have hr2' : execAll f ⟨inner.toList⟩ ctx s = .ok (o, s2) := by simpa using hr2
            obtain ⟨es2, hm2, hc2⟩ := ihA _ es rs hb s o s2 hc hr2'
            have hrr : r = unwrap o ∧ s' = s2 := by
              cases o <;> simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hr <;>
                exact ⟨hr.1.symm, hr.2.symm⟩
            obtain ⟨rfl, rfl⟩ := hrr
            exact ⟨es2, List.mem_map.mpr ⟨(o, es2), hm2, rfl⟩, hc2⟩
      | _ => simp [ai] at h
    · -- eval
      intro e es outs h s r s' hc hr
      cases e with
      | static t =>
        cases t <;> simp only [ai, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
          simp only [eval, run_bind, run_get, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr <;>
          obtain ⟨rfl, rfl⟩ := hr <;> exact ⟨es, by simp, hc⟩
      | call name =>
        simp only [ai] at h
        cases hp : c.routingPolicies.find? name with
        | none => simp [hp] at h
        | some p =>
          simp only [hp] at h
          cases hcl : (ai c E false f).call p es with
          | none => simp [hcl] at h
          | some rs =>
            simp only [hcl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
            subst h
            simp only [eval, lookupPolicy, run_bind, run_read, run_get, run_modify, run_pure, hS.cfg, hp] at hr
            cases hr2 : callPolicy f p ctx { s with callExprContext := true } with
            | error e => simp [hr2] at hr
            | ok w =>
              obtain ⟨r2, s2⟩ := w
              simp only [hr2, run_modify, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              have hc' : Corr ctx.original out0 es { s with callExprContext := true } :=
                ⟨hc.out, hc.dA, hc.rd, hc.wr, hc.sup, hc.lda⟩
              obtain ⟨es2, hm2, hc2⟩ := ihC p es rs hcl _ r2 s2 hc' hr2
              exact ⟨es2, List.mem_map.mpr ⟨(r2, es2), hm2, rfl⟩, ⟨hc2.out, hc2.dA, hc2.rd, hc2.wr, hc2.sup, hc.lda⟩⟩
      | conjunction cs =>
        simp only [ai] at h
        rw [eval_conj_eq] at hr
        generalize cs.toList = l at h hr
        induction l generalizing es outs s with
        | nil =>
          simp only [loopConj, Option.some.injEq] at h; subst h
          simp only [conjL, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact ⟨es, by simp, hc⟩
        | cons e l ihl =>
          simp only [loopConj] at h
          cases hx : (ai c E false f).eval e es with
          | none => simp [hx] at h
          | some rs =>
            simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
            simp only [conjL, run_bind] at hr
            cases hr1 : eval f e ctx s with
            | error e => simp [hr1] at hr
            | ok v =>
              obtain ⟨r1, s1⟩ := v
              simp only [hr1] at hr
              obtain ⟨es1, hmem1, hc1⟩ := ihE e es rs hx s r1 s1 hc hr1
              obtain ⟨ys, hys, hsub⟩ := mem_bindO h hmem1
              by_cases hex : r1.exit = true
              · simp only [hex, ↓reduceIte, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr hys
                obtain ⟨rfl, rfl⟩ := hr
                simp only [Option.some.injEq] at hys; subst hys
                exact ⟨es1, hsub _ (by simp), hc1⟩
              · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hr hys
                by_cases hv : r1.value = false
                · simp only [hv, Bool.not_false, ↓reduceIte, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr hys
                  obtain ⟨rfl, rfl⟩ := hr
                  simp only [Option.some.injEq] at hys; subst hys
                  exact ⟨es1, hsub _ (by simp), hc1⟩
                · have hv' : r1.value = true := by simpa using hv
                  simp only [hv', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr hys
                  obtain ⟨es2, hm2, hc2⟩ := ihl es1 ys s1 hc1 hys hr
                  exact ⟨es2, hsub _ hm2, hc2⟩
      | not e =>
        simp only [ai] at h
        cases hx : (ai c E false f).eval e es with
        | none => simp [hx] at h
        | some rs =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          simp only [eval, run_bind] at hr
          cases hr1 : eval f e ctx s with
          | error e => simp [hr1] at hr
          | ok v =>
            obtain ⟨r1, s1⟩ := v
            simp only [hr1, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            obtain ⟨es1, hm1, hc1⟩ := ihE e es rs hx s r1 s1 hc hr1
            exact ⟨es1, List.mem_map.mpr ⟨(r1, es1), hm1, rfl⟩, hc1⟩
      | matchCommunities se me =>
        cases se <;> simp only [ai, reduceCtorEq] at h
        cases hv : aSetMatch c E me with
        | none => simp [hv] at h
        | some v =>
          simp only [hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          have hcomm := hS.comm
          have hm := aSetMatch_sound c E { config := ctx.config, input := ctx.original.communities } hS.cfg
            ctx.original.communities hcomm me v hv
          simp only [eval, communityContext, readCommunities, run_bind, run_read, run_get, run_pure,
            run_liftEval, hS.useOut, hc.rd, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
          have hin : CommunitySetExpr.eval { config := ctx.config, input := ctx.original.communities } policyFuel .input = .ok ctx.original.communities := rfl
          simp only [hin, hm, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact ⟨es, by simp, hc⟩
      | legacyMatchAsPath name =>
        simp only [ai] at h
        cases hl : c.asPathAccessLists.find? name with
        | none => simp [hl] at h
        | some l =>
          simp only [hl, Option.some.injEq] at h; subst h
          simp only [eval, run_bind, run_read, run_get, hS.cfg, hl, hS.useOut, hc.rd, Bool.false_eq_true,
            ↓reduceIte, run_pure, run_liftEval] at hr
          cases hpm : l.permits ctx.original.asPath with
          | error e => simp [hpm] at hr
          | ok b =>
            simp only [hpm, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            refine ⟨es, ?_, hc⟩
            simp only [List.mem_map]
            refine ⟨b, ?_, rfl⟩
            cases ha : E.aslist l with
            | none => cases b <;> simp [aBool]
            | some b' =>
              have := hS.asl l b' ha
              rw [hpm] at this; cases this; simp [aBool]
      | matchPrefixSet ps =>
        cases ps with
        | explicit sp => simp [ai] at h
        | named name =>
          simp only [ai] at h
          cases hl : c.routeFilterLists.find? name with
          | none => simp [hl] at h
          | some l =>
            simp only [hl, Option.some.injEq] at h; subst h
            simp only [eval, run_bind, run_read, hS.cfg, hl, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            refine ⟨es, ?_, hc⟩
            simp only [List.mem_map]
            refine ⟨l.permits ctx.original.network, ?_, rfl⟩
            cases ha : E.rfl l with
            | none => cases l.permits ctx.original.network <;> simp [aBool]
            | some b' => rw [hS.rfl' l b' ha]; simp [aBool]
      | matchProtocol ps =>
        simp only [ai, Option.some.injEq] at h; subst h
        simp only [eval, run_bind, run_read, run_pure, Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨es, by simp [hS.proto], hc⟩
      | _ => simp [ai] at h

/-- **Soundness for a whole policy**: the outcome of `Policy.process` is among `outcomes`, and the
output is the initial output route with the outcome's edits. -/
theorem process_sound (c : Configuration) (E : AEnv) (ctx : Context) (hS : Snd c E ctx) (p : RoutingPolicy)
    (out0 : Route) (outs : List (Bool × List Edit)) (h : outcomes c E p = some outs) (o : Outcome)
    (hp : Policy.process ctx p out0 = .ok o) :
    ∃ es, (o.accepted, es) ∈ outs ∧ o.output = applyEdits ctx.original es out0 := by
  unfold outcomes at h
  cases hc : (ai c E false policyFuel).call p [] with
  | none => simp [hc] at h
  | some rs =>
    simp only [hc, Option.map_some, Option.some.injEq] at h
    subst h
    unfold Policy.process at hp
    simp only [StateT.run, ReaderT.run, bind, Except.bind] at hp
    cases hr : callPolicy policyFuel p ctx { output := out0 } with
    | error e => simp [hr] at hp
    | ok v =>
      obtain ⟨r, s'⟩ := v
      simp only [hr, pure, Except.pure, Except.ok.injEq] at hp
      subst hp
      have h0 : Corr ctx.original out0 [] { output := out0 } := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨es, hm, hcs⟩ := (sound c E ctx hS out0 policyFuel).2.1 p [] rs hc _ r s' h0 hr
      refine ⟨es, List.mem_map.mpr ⟨(r, es), hm, ?_⟩, hcs.out⟩
      simp [hcs.sup]

end Company.Abs
