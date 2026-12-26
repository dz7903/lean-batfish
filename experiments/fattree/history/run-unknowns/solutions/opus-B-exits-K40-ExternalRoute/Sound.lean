import experiments.fattree.runs.trial.Abs

/-!
# `absExec` is sound

When `absExec` decides a statement from what is known of the route, the interpreter gives the
same result, and the route it writes keeps the frame of the route it started from and carries
the route's own communities and the ones `absExec` reports.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Policy

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Running a policy computation. -/
abbrev runP {α : Type} (x : PolicyM α) (ctx : Context) (s : State) : EvalM (α × State) :=
  (x.run ctx).run s

/-- What the abstract run assumes of the context. -/
structure CtxOk (E : AEnv) (ctx : Context) : Prop where
  cfg : ctx.config = E.cfg
  use : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp
  kn : ∀ c b, E.kn c = some b → ctx.original.communities.contains c = b
  pfxExplicit : ∀ sp b, E.pfx (.explicit sp) = some b → sp.containsPrefix ctx.original.network = b
  pfxNamed : ∀ name b, E.pfx (.named name) = some b →
    ∃ l, ctx.config.routeFilterLists.find? name = some l ∧ l.permits ctx.original.network = b

/-- The output route keeps the frame of `o0`. -/
structure Frame (o0 o : Route) : Prop where
  network : o.network = o0.network
  nextHop : o.nextHop = o0.nextHop
  protocol : o.protocol = o0.protocol
  asPath : o.asPath = o0.asPath
  bgp : o.bgp.isSome = true
  nonRouting : o.nonRouting = o0.nonRouting
  admin : o.admin = o0.admin
  generated : o.generated = o0.generated

/-- The state of a run in the fragment: the output keeps the frame of `o0` and carries the
original's communities and `A`. -/
structure SInv (ctx : Context) (o0 : Route) (A : List Community) (s : State) : Prop where
  rfi : s.readFromIntermediate = false
  sup : s.suppressed = none
  lda : s.localDefaultAction = false
  da : s.defaultAction = false
  frame : Frame o0 s.output
  comms : ∀ c, s.output.communities.contains c = true ↔
    (ctx.original.communities.contains c = true ∨ c ∈ A)

theorem runP_bind {α β : Type} {x : PolicyM α} {f : α → PolicyM β} {ctx : Context} {s s1 : State}
    {a : α} (h : runP x ctx s = .ok (a, s1)) : runP (x >>= f) ctx s = runP (f a) ctx s1 := by
  simp only [runP, ReaderT.run_bind, StateT.run_bind] at *
  rw [h]; rfl

theorem runP_pure {α : Type} (a : α) (ctx : Context) (s : State) :
    runP (pure a : PolicyM α) ctx s = .ok (a, s) := rfl

theorem runP_get (ctx : Context) (s : State) : runP (get : PolicyM State) ctx s = .ok (s, s) := rfl

theorem runP_read (ctx : Context) (s : State) : runP (read : PolicyM Context) ctx s = .ok (ctx, s) :=
  rfl

theorem runP_modify (f : State → State) (ctx : Context) (s : State) :
    runP (modify f : PolicyM Unit) ctx s = .ok ((), f s) := rfl


/-! ## Tests on communities -/

theorem anyM_is (l : List Community) (c : Community) :
    (l.anyM (fun x => (pure (x == c) : EvalM Bool))) = .ok (l.any (· == c)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.anyM_cons, List.any_cons]
    by_cases h : (a == c) = true
    · simp [h, pure, Except.pure, bind, Except.bind]
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_or]
      simpa [pure, Except.pure, bind, Except.bind] using ih

theorem acl_sound (cctx : CommunityContext) (cs : CommunitySet) (f : Nat)
    (g : CommunitySetMatchExpr → Option Bool)
    (hg : ∀ e b, g e = some b → CommunitySetMatchExpr.eval cctx f e cs = .ok b)
    (lines : Array (LineAction × CommunitySetMatchExpr)) (b : Bool)
    (h : absAcl g lines.toList = some b) :
    CommunitySetMatchExpr.eval cctx (f + 1) (.acl lines) cs = .ok b := by
  simp only [CommunitySetMatchExpr.eval]
  rw [← Array.forIn_toList]
  generalize lines.toList = L at h ⊢
  induction L generalizing b with
  | nil => simp only [absAcl, Option.some.injEq] at h; subst h; rfl
  | cons x rest ih =>
    obtain ⟨a, e⟩ := x
    simp only [absAcl] at h
    split at h
    · rename_i hge
      simp only [Option.some.injEq] at h; subst h
      simp [List.forIn_cons, hg e true hge, bind, Except.bind, pure, Except.pure]
    · rename_i hge
      have := ih b h
      simp only [List.forIn_cons, hg e false hge]
      simpa [bind, Except.bind, pure, Except.pure] using this
    · cases h
theorem absCSM_sound (E : AEnv) (cs : CommunitySet)
    (hkn : ∀ c b, E.kn c = some b → cs.contains c = b) :
    ∀ f me b, absCSM E f me = some b →
      CommunitySetMatchExpr.eval ⟨E.cfg, cs⟩ f me cs = .ok b := by
  intro f
  induction f with
  | zero => intro me b h; simp [absCSM] at h
  | succ f ih =>
    intro me b h
    cases me with
    | hasCommunity m =>
      cases m with
      | is c =>
        cases f with
        | zero => simp [absCSM] at h
        | succ g =>
          simp only [absCSM] at h
          simp only [CommunitySetMatchExpr.eval, CommunityMatchExpr.eval]
          rw [← Array.anyM_toList, anyM_is, ← hkn c b h]
          simp only [CommunitySet.contains, Array.any_toList, Array.contains_eq_any_beq]
          congr 1
          congr 1
          funext x
          exact Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (beq_iff_eq.mp h).symm, fun h => beq_iff_eq.mpr (beq_iff_eq.mp h).symm⟩
      | _ => simp [absCSM] at h
    | reference name =>
      simp only [absCSM] at h
      simp only [CommunitySetMatchExpr.eval]
      split at h
      · rename_i e he
        simp only [he]; exact ih e b h
      · cases h
    | acl lines =>
      exact acl_sound _ cs f (absCSM E f) ih lines b h
    | _ => simp [absCSM] at h


/-! ## Statements -/

theorem ok_bind {α β : Type} (x : α) (g : α → EvalM β) : (Except.ok x >>= g : EvalM β) = g x := rfl

theorem runP_readCommunities {E : AEnv} {ctx : Context} (hc : CtxOk E ctx) {s : State}
    (hs : s.readFromIntermediate = false) :
    runP readCommunities ctx s = .ok (ctx.original.communities, s) := by
  simp only [runP, readCommunities, ReaderT.run_bind, StateT.run_bind, hc.use, Bool.false_and]
  simp [ReaderT.run, StateT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, get,
    MonadState.get, MonadStateOf.get, StateT.get, getThe, readThe, hs, hc.use, pure, StateT.pure, ReaderT.pure, bind,
    StateT.bind, ReaderT.bind, Except.pure, Except.bind, liftM, monadLift, MonadLift.monadLift,
    ReaderT.instMonadLift, StateT.lift]


/-- Unfolds the monad of policies, with extra facts. -/
syntax "psimp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| psimp $[[$xs,*]]? $[$loc]?) => do
    let xs := (xs.map (·.getElems)).getD #[]
    `(tactic| simp only [ReaderT.run, StateT.run, read, MonadReader.read,
      MonadReaderOf.read, ReaderT.read, get, MonadState.get, MonadStateOf.get, StateT.get, getThe,
      readThe, pure, StateT.pure, ReaderT.pure, bind, StateT.bind, ReaderT.bind, Except.pure,
      Except.bind, liftM, monadLift, MonadLift.monadLift, modify, modifyGet, MonadState.modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, set, MonadStateOf.set, StateT.set, liftEval,
      ExceptT.lift, StateT.lift, ReaderT.instMonadLift, MonadExcept.throw, throw, throwThe,
      MonadExceptOf.throw, write, writeBgp, evalLong, staticStatement, Functor.map, StateT.map,
      Except.map, ite_true, ite_false, Bool.false_and, Bool.and_false, ↓reduceIte, reduceCtorEq,
      $xs,*] $[$loc]?)


theorem sinv_of {ctx : Context} {o0 : Route} {A A' : List Community} {s s' : State}
    (h : SInv ctx o0 A s) (h1 : s'.readFromIntermediate = s.readFromIntermediate)
    (h2 : s'.suppressed = s.suppressed) (h3 : s'.localDefaultAction = s.localDefaultAction)
    (h4 : s'.defaultAction = s.defaultAction) (hf : Frame o0 s'.output)
    (hc : ∀ c, s'.output.communities.contains c = true ↔
      (ctx.original.communities.contains c = true ∨ c ∈ A')) : SInv ctx o0 A' s' :=
  ⟨h1.trans h.rfi, h2.trans h.sup, h3.trans h.lda, h4.trans h.da, hf, hc⟩

theorem frame_metric {o0 o : Route} (h : Frame o0 o) (v : Nat) :
    Frame o0 { o with metric := v } :=
  ⟨h.network, h.nextHop, h.protocol, h.asPath, h.bgp, h.nonRouting, h.admin, h.generated⟩

theorem frame_bgp {o0 o : Route} (h : Frame o0 o) (g : BgpAttrs → BgpAttrs)
    (hg : ∀ b, (g b).asPath = b.asPath) : Frame o0 (o.modifyBgp g) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := h
  refine ⟨f1, f2, f3, ?_, ?_, f6, f7, f8⟩
  · simp only [Route.modifyBgp, Route.asPath] at f4 ⊢
    rw [← f4]; cases o.bgp <;> simp [hg]
  · simpa [Route.modifyBgp] using f5

theorem comms_bgp {o : Route} {b : BgpAttrs} (h : o.bgp = some b) (g : BgpAttrs → BgpAttrs) :
    (o.modifyBgp g).communities = (g b).communities := by
  simp [Route.modifyBgp, Route.communities, h]


theorem eval_union (cctx : CommunityContext) (L : Array Community) :
    CommunitySetExpr.eval cctx policyFuel (.union #[.input, .literal L]) =
      .ok (.ofArray (#[] ++ cctx.input.toArray ++ (CommunitySet.ofArray L).toArray)) := by
  show CommunitySetExpr.eval cctx (255 + 1) _ = _
  unfold CommunitySetExpr.eval
  simp only []
  rw [Array.mapM_eq_mapM_toList]
  have h1 : CommunitySetExpr.eval cctx 255 .input = .ok cctx.input := by unfold CommunitySetExpr.eval; rfl
  have h2 : CommunitySetExpr.eval cctx 255 (.literal L) = .ok (.ofArray L) := by
    unfold CommunitySetExpr.eval; rfl
  simp only [List.mapM_cons, List.mapM_nil, h1, h2]
  rfl

theorem contains_union (cs : CommunitySet) (L : Array Community) (c : Community) :
    (CommunitySet.ofArray (#[] ++ cs.toArray ++ (CommunitySet.ofArray L).toArray)).contains c = true ↔
      cs.contains c = true ∨ c ∈ L.toList := by
  rw [contains_ofArray]
  simp only [Array.empty_append, Array.mem_append, Array.mem_toList_iff]
  rw [← contains_ofArray L c]
  simp [CommunitySet.contains]

theorem sound (E : AEnv) (ctx : Context) (hc : CtxOk E ctx) (o0 : Route) : ∀ f : Nat,
    (∀ st A s r A', SInv ctx o0 A s → absExec E f st A = some (r, A') →
      ∃ s', runP (exec f st) ctx s = .ok (r, s') ∧ SInv ctx o0 A' s') ∧
    (∀ sts A s r A', SInv ctx o0 A s → absExecAll E f sts A = some (r, A') →
      ∃ s', runP (execAll f sts) ctx s = .ok (r, s') ∧ SInv ctx o0 A' s') ∧
    (∀ p A s r A', SInv ctx o0 A s → absCall E f p A = some (r, A') →
      ∃ s', runP (callPolicy f p) ctx s = .ok (r, s') ∧ SInv ctx o0 A' s') ∧
    (∀ e A s r A', SInv ctx o0 A s → absEval E f e A = some (r, A') →
      ∃ s', runP (eval f e) ctx s = .ok (r, s') ∧ SInv ctx o0 A' s') := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ _ _ _ h <;>
      simp [absExec, absExecAll, absCall, absEval] at h
  | succ f ih =>
    obtain ⟨ihS, ihA, ihC, ihE⟩ := ih
    have hfin : ∀ sts A s r A', SInv ctx o0 A s → finishAll (absExecAll E f sts A) = some (r, A') →
        ∃ s', runP (do match ← execAll f sts with
          | some r => pure r
          | none => pure { fallThrough := true }) ctx s = .ok (r, s') ∧ SInv ctx o0 A' s' := by
      intro sts A s r A' hs h
      unfold finishAll at h
      split at h
      · rename_i r0 A0 heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨s', h1, h2⟩ := ihA sts A s (some r0) A0 hs heq
        exact ⟨s', by rw [runP_bind h1]; rfl, h2⟩
      · rename_i A0 heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨s', h1, h2⟩ := ihA sts A s none A0 hs heq
        exact ⟨s', by rw [runP_bind h1]; rfl, h2⟩
      · cases h
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- statements
      intro st A s r A' hs h
      cases st with
      | static t =>
        cases t <;> simp only [absExec, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> refine ⟨s, ?_, hs⟩ <;>
          simp only [exec, runP] <;> psimp <;> simp [hs.lda]
      | ifThen g ts fs =>
        simp only [absExec] at h
        split at h
        · rename_i gr A1 hg
          obtain ⟨s1, h1, hs1⟩ := ihE g A s gr A1 hs hg
          simp only [exec]
          rw [runP_bind h1]
          by_cases hx : gr.exit = true
          · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨s1, by simp [hx]; rfl, hs1⟩
          · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact hfin _ A1 s1 r A' hs1 h
        · cases h
      | traceable inner =>
        simp only [absExec] at h
        simp only [exec]
        exact hfin _ A s r A' hs h
      | setCommunities e =>
        simp only [absExec] at h
        split at h
        · rename_i es
          split at h
          · rename_i L hes
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hes' : es = #[.input, .literal L] := by
              cases es; simp_all
            subst hes'
            refine ⟨?w5, ?h5, ?h6⟩
            case h5 =>
              simp only [exec, runP, communityContext, readCommunities]
              psimp [hc.kind, hc.use, hs.rfi, OutputKind.hasBgpAttributes]
              rw [eval_union]
            case h6 =>
              refine sinv_of hs rfl rfl rfl rfl (frame_bgp hs.frame _ fun _ => rfl) fun c => ?_
              obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs.frame.bgp
              rw [comms_bgp hb]
              exact contains_union _ L c
          · cases h
        · cases h
      | setLocalPreference e =>
        cases e <;> simp only [absExec, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?w, ?h1, ?h2⟩
        case h1 => simp only [exec, runP]; psimp; simp only [hc.kind, OutputKind.hasBgpAttributes]; rfl
        case h2 =>
          exact sinv_of hs rfl rfl rfl rfl (frame_bgp hs.frame _ fun _ => rfl)
            (fun c => by
              obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs.frame.bgp
              rw [comms_bgp hb, ← hs.comms c]
              simp [Route.communities, hb])
      | setMetric e =>
        cases e <;> simp only [absExec, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?w2, ?h3, ?h4⟩
        case h3 => simp only [exec, runP]; psimp; rfl
        case h4 => exact sinv_of hs rfl rfl rfl rfl (frame_metric hs.frame _) (fun c => hs.comms c)
      | comment =>
        simp only [absExec, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨s, rfl, hs⟩
      | _ => simp [absExec] at h
    · -- execAll
      intro sts A s r A' hs h
      simp only [absExecAll] at h
      simp only [execAll]
      rw [← Array.forIn_toList]
      generalize sts.toList = L at h ⊢
      induction L generalizing A s with
      | nil =>
        simp only [seqStmts, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨s, rfl, hs⟩
      | cons st rest ihL =>
        simp only [seqStmts] at h
        split at h
        · rename_i r0 A0 h0
          obtain ⟨s0, hr0, hs0⟩ := ihS st A s r0 A0 hs h0
          simp only [List.forIn_cons, bind_assoc]
          rw [runP_bind hr0]
          by_cases hx : (r0.exit || r0.ret) = true
          · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨s0, by simp only [hx, ↓reduceIte, pure_bind]; rfl, hs0⟩
          · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
            simp only [hx, Bool.false_eq_true, ↓reduceIte, pure_bind]
            exact ihL A0 s0 hs0 h
        · cases h
    · -- callPolicy
      intro p A s r A' hs h
      simp only [absCall] at h
      simp only [callPolicy]
      rw [← Array.forIn_toList]
      generalize p.statements.toList = L at h ⊢
      induction L generalizing A s with
      | nil =>
        simp only [callStmts, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨s, ?_, hs⟩
        simp only [List.forIn_nil, pure_bind]
        psimp
        simp [hs.da]
      | cons st rest ihL =>
        simp only [callStmts] at h
        split at h
        · rename_i r0 A0 h0
          obtain ⟨s0, hr0, hs0⟩ := ihS st A s r0 A0 hs h0
          simp only [List.forIn_cons, bind_assoc]
          rw [runP_bind hr0]
          by_cases hx : r0.exit = true
          · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨s0, by simp only [hx, ↓reduceIte, pure_bind]; rfl, hs0⟩
          · by_cases hy : r0.ret = true
            · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨s0, by simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl, hs0⟩
            · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte] at h
              simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, pure_bind]
              exact ihL A0 s0 hs0 h
        · cases h
    · -- eval
      intro e A s r A' hs h
      cases e with
      | static t =>
        cases t <;> simp only [absEval, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
        all_goals obtain ⟨rfl, rfl⟩ := h; exact ⟨s, rfl, hs⟩
      | call name =>
        simp only [absEval] at h
        split at h
        · rename_i p hp
          split at h
          · rename_i r0 A0 h0
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hs1 : SInv ctx o0 A { s with callExprContext := true } :=
              sinv_of hs rfl rfl rfl rfl hs.frame hs.comms
            obtain ⟨s0, hr0, hs0⟩ := ihC p A _ r0 A0 hs1 h0
            refine ⟨{ s0 with callExprContext := s.callExprContext, localDefaultAction := s.localDefaultAction }, ?_, ?_⟩
            · simp only [eval, lookupPolicy, ← hc.cfg] at hp ⊢
              have hr0' := hr0
              simp only [runP] at hr0'
              psimp at hr0'
              psimp [hp, hr0']
            · exact sinv_of hs0 rfl rfl (by simp [hs.lda, hs0.lda]) rfl hs0.frame hs0.comms
          · cases h
        · cases h
      | conjunction es =>
        simp only [absEval] at h
        simp only [eval]
        rw [← Array.forIn_toList]
        generalize es.toList = L at h ⊢
        induction L generalizing A s with
        | nil =>
          simp only [conjLoop, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨s, rfl, hs⟩
        | cons c rest ihL =>
          simp only [conjLoop] at h
          split at h
          · rename_i r0 A0 h0
            obtain ⟨s0, hr0, hs0⟩ := ihE c A s r0 A0 hs h0
            simp only [List.forIn_cons, bind_assoc]
            rw [runP_bind hr0]
            by_cases hx : r0.exit = true
            · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨s0, by simp only [hx, ↓reduceIte, pure_bind]; rfl, hs0⟩
            · by_cases hy : r0.value = false
              · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨s0, by simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  pure_bind]; rfl, hs0⟩
              · simp only [Bool.not_eq_false] at hy
                simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at h
                simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, Bool.not_true, pure_bind]
                exact ihL A0 s0 hs0 h
          · cases h
      | not e =>
        simp only [absEval] at h
        split at h
        · rename_i r0 A0 h0
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨s0, hr0, hs0⟩ := ihE e A s r0 A0 hs h0
          refine ⟨s0, ?_, hs0⟩
          simp only [eval]
          rw [runP_bind hr0]
          rfl
        · cases h
      | matchPrefixSet ps =>
        simp only [absEval] at h
        split at h
        · rename_i b hb
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨s, ?_, hs⟩
          cases ps with
          | explicit sp =>
            simp only [eval]; psimp [hc.pfxExplicit sp b hb]
          | named name =>
            obtain ⟨l, hl, hp⟩ := hc.pfxNamed name b hb
            simp only [eval]; psimp [hl, hp]
        · cases h
      | matchCommunities se me =>
        simp only [absEval] at h
        cases se <;> simp only [reduceCtorEq] at h
        split at h
        · rename_i b hb
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨s, ?_, hs⟩
          have hin : CommunitySetExpr.eval ⟨ctx.config, ctx.original.communities⟩ policyFuel .input =
              .ok ctx.original.communities := by
            show CommunitySetExpr.eval _ (255 + 1) _ = _
            unfold CommunitySetExpr.eval; rfl
          have hm := absCSM_sound E ctx.original.communities hc.kn policyFuel me b hb
          rw [← hc.cfg] at hm
          simp only [eval, communityContext, readCommunities]
          psimp [hc.use, hs.rfi, hin, hm]
        · cases h
      | _ => simp [absEval] at h

end FatTree.Exits.K40.Sol
