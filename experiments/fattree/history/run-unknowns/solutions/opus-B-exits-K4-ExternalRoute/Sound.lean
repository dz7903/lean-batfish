import experiments.fattree.runs.trial.Abs

namespace FatTree.Abs

open LeanBatfish LeanBatfish.Policy Std.Do

/-- The communities of the output when the abstract state says `comms`. -/
def commsOf (orig out0 : Route) : Option (Array Community) → CommunitySet
  | none => out0.communities
  | some L => .ofArray ((#[orig.communities, CommunitySet.ofArray L]).foldl (· ++ ·.toArray) #[])

/-- The context agrees with the abstract input. -/
structure CtxOk (A : AIn) (ctx : Context) : Prop where
  config : ctx.config = A.config
  useOut : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp
  comms : ∀ c ∈ A.tracked, ctx.original.communities.contains c = A.present.contains c
  proto : ∀ pr, A.proto = some pr → ctx.original.protocol = pr
  named : ∀ nm b l, A.named.lookup nm = some b → A.config.routeFilterLists.find? nm = some l →
    l.permits ctx.original.network = b

/-- The concrete state agrees with the abstract one. -/
structure Rel (out0 : Route) (ctx : Context) (s : State) (a : AS) : Prop where
  da : s.defaultAction = a.da
  lda : s.localDefaultAction = a.lda
  cec : s.callExprContext = a.cec
  csc : s.callStatementContext = a.csc
  supp : s.suppressed = a.supp
  rfi : s.readFromIntermediate = false
  asPath : s.output.asPath = out0.asPath
  bgp : s.output.bgp.isSome = true
  comms : s.output.communities = commsOf ctx.original out0 a.comms
  nextHop : s.output.nextHop = out0.nextHop
  generated : s.output.generated = out0.generated

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

macro "rel_close" : tactic => `(tactic| first
  | done
  | exact ⟨_, (‹_ ∧ _ ∧ Rel _ _ _ _›).2.2, ‹_›⟩
  | exact ⟨_, (‹CtxOk _ _ ∧ Rel _ _ _ _›).2, ‹_›⟩
  | (obtain ⟨_, a1, h1, h2⟩ := ‹CtxOk _ _ ∧ ∃ _, _›
     simp only [seqAll, seqCall, seqConj, Option.some.injEq, Prod.mk.injEq] at h2
     obtain ⟨h3, h4⟩ := h2
     subst h4; subst h3
     exact ⟨by simp [h1.da], h1⟩))

theorem execAll_sound (A : AIn) (out0 : Route) (fuel : Nat)
    (hExec : ∀ st a res a', absExec A fuel st a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ exec fuel st
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄) :
    ∀ stmts a res a', absExecAll A (fuel + 1) stmts a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ execAll (fuel + 1) stmts
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄ := by
  intro stmts a res a' habs
  simp only [absExecAll] at habs
  mvcgen [execAll]
  invariants
  · ⇓? ⟨cur, b⟩ ctx s => ⌜CtxOk A ctx ∧
      ((b.1 = none ∧ ∃ a1, Rel out0 ctx s a1 ∧ seqAll (absExec A fuel) cur.suffix a1 = some (res, a')) ∨
       (b.1 = some res ∧ Rel out0 ctx s a' ∧ cur.suffix = []))⌝
  case vc1.step pref cur suff hl b ctx s h =>
    obtain ⟨hctx, ⟨hb, a1, hrel, hseq⟩ | ⟨_, _, hsuf⟩⟩ := h
    · simp only [seqAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at hseq
      obtain ⟨⟨r1, a2⟩, hex, hk⟩ := hseq
      mspec (hExec cur a1 r1 a2 hex)
      mvcgen
      all_goals clear hExec
      all_goals simp_all
      all_goals rel_close
    · simp at hsuf
  all_goals clear hExec
  all_goals simp_all
  all_goals rel_close

theorem rel_iff {out0 : Route} {ctx : Context} {s : State} {a : AS} :
    Rel out0 ctx s a ↔ (s.defaultAction = a.da ∧ s.localDefaultAction = a.lda ∧
      s.callExprContext = a.cec ∧ s.callStatementContext = a.csc ∧ s.suppressed = a.supp ∧
      s.readFromIntermediate = false ∧ s.output.asPath = out0.asPath ∧ s.output.bgp.isSome = true ∧
      s.output.communities = commsOf ctx.original out0 a.comms ∧ s.output.nextHop = out0.nextHop ∧
      s.output.generated = out0.generated) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

theorem ctxOk_iff {A : AIn} {ctx : Context} :
    CtxOk A ctx ↔ (ctx.config = A.config ∧ ctx.useOutputAttributes = false ∧ ctx.outputKind = .bgp ∧
      (∀ c ∈ A.tracked, ctx.original.communities.contains c = A.present.contains c) ∧
      (∀ pr, A.proto = some pr → ctx.original.protocol = pr) ∧
      (∀ nm b l, A.named.lookup nm = some b → A.config.routeFilterLists.find? nm = some l →
        l.permits ctx.original.network = b)) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

theorem call_sound (A : AIn) (out0 : Route) (fuel : Nat)
    (hExec : ∀ st a res a', absExec A fuel st a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ exec fuel st
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄) :
    ∀ p a res a', absCall A (fuel + 1) p a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ callPolicy (fuel + 1) p
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄ := by
  intro p a res a' habs
  simp only [absCall] at habs
  mvcgen [callPolicy]
  invariants
  · ⇓? ⟨cur, b⟩ ctx s => ⌜CtxOk A ctx ∧
      ((b.1 = none ∧ ∃ a1, Rel out0 ctx s a1 ∧ seqCall (absExec A fuel) cur.suffix a1 = some (res, a')) ∨
       (b.1 = some res ∧ Rel out0 ctx s a' ∧ cur.suffix = []))⌝
  case vc1.step pref cur suff hl b ctx s h =>
    obtain ⟨hctx, ⟨hb, a1, hrel, hseq⟩ | ⟨_, _, hsuf⟩⟩ := h
    · simp only [seqCall, Option.bind_eq_bind, Option.bind_eq_some_iff] at hseq
      obtain ⟨⟨r1, a2⟩, hex, hk⟩ := hseq
      mspec (hExec cur a1 r1 a2 hex)
      mvcgen
      all_goals clear hExec
      all_goals simp_all
      all_goals rel_close
    · simp at hsuf
  all_goals clear hExec
  all_goals simp_all
  all_goals rel_close

theorem unionLit?_eq {es : Array CommunitySetExpr} {L : Array Community}
    (h : unionLit? es = some L) : es = #[.input, .literal L] := by
  unfold unionLit? at h
  split at h
  · rename_i h1; simp at h; subst h; cases es; simp_all
  · simp at h

theorem union_eval (c : CommunityContext) (L : Array Community) :
    CommunitySetExpr.eval c policyFuel (.union #[.input, .literal L]) =
      pure (.ofArray ((#[c.input, CommunitySet.ofArray L]).foldl (· ++ ·.toArray) #[])) := by
  have h1 : CommunitySetExpr.eval c 255 .input = pure c.input := by
    rw [CommunitySetExpr.eval.eq_def]
  have h2 : CommunitySetExpr.eval c 255 (.literal L) = pure (.ofArray L) := by
    rw [CommunitySetExpr.eval.eq_def]
  show CommunitySetExpr.eval c 256 _ = _
  rw [CommunitySetExpr.eval.eq_def]
  simp only
  rw [Array.mapM_eq_mapM_toList]
  simp [h1, h2, List.mapM_cons, List.mapM_nil]
  simp only [← Array.toList_append, Array.toArray_toList]

@[simp] theorem getD_map_const {α β : Type} {o : Option α} {v d : β} (h : o.isSome = true) :
    (o.map (fun _ => v)).getD d = v := by
  cases o <;> simp_all

theorem exec_sound (A : AIn) (out0 : Route) (fuel : Nat)
    (hAll : ∀ stmts a res a', absExecAll A fuel stmts a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ execAll fuel stmts
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄)
    (hCall : ∀ p a res a', absCall A fuel p a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ callPolicy fuel p
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄)
    (hEval : ∀ e a res a', absEval A fuel e a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ eval fuel e
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄) :
    ∀ st a res a', absExec A (fuel + 1) st a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ exec (fuel + 1) st
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄ := by
  intro st a res a' habs
  cases st with
  | static t =>
    simp only [absExec] at habs
    cases t <;> simp [absStatic] at habs <;> (try obtain ⟨rfl, rfl⟩ := habs) <;>
      mvcgen [exec, staticStatement] <;> (clear hAll hCall hEval; simp_all +zetaDelta [rel_iff])
  | ifThen g ts fs =>
    simp only [absExec, Option.bind_eq_bind, Option.bind_eq_some_iff] at habs
    obtain ⟨⟨gr, a1⟩, hg, hrest⟩ := habs
    mvcgen [exec]
    mspec (hEval g a gr a1 hg)
    mvcgen
    · clear hAll hCall hEval
      rename_i r hx ctx s h
      obtain ⟨h1, _, _⟩ := h
      subst h1
      simp_all
    · rename_i r hx ctx s h
      obtain ⟨h1, hc, hr⟩ := h
      subst h1
      simp only [hx, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hrest
      obtain ⟨⟨ro, a2⟩, h2, h3⟩ := hrest
      mspec (hAll _ a1 ro a2 h2)
      mvcgen
      all_goals clear hAll hCall hEval
      all_goals simp_all
      all_goals (rename_i h; obtain ⟨h4, _, _⟩ := h; subst h4; simp_all)
  | call name =>
    simp only [absExec] at habs
    split at habs
    · rename_i hnone
      simp only [Option.some.injEq, Prod.mk.injEq] at habs
      obtain ⟨rfl, rfl⟩ := habs
      mvcgen [exec, lookupPolicy]
      all_goals clear hAll hCall hEval
      all_goals (obtain ⟨hc, hr⟩ := ‹CtxOk _ _ ∧ Rel _ _ _ _›; have hcfg := hc.config; simp_all +zetaDelta [rel_iff])
    · rename_i p hp
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at habs
      obtain ⟨⟨r1, a2⟩, h1, h2⟩ := habs
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      mvcgen [exec, lookupPolicy]
      all_goals first
        | (obtain ⟨hc, hr⟩ := ‹CtxOk _ _ ∧ Rel _ _ _ _›; have hcfg := hc.config; clear hAll hCall hEval; simp_all +zetaDelta [rel_iff]; done)
        | skip
      rename_i ctx s h p2 hp2 old t
      have hpp : p2 = p := by rw [h.1.config, hp] at hp2; exact (Option.some.inj hp2).symm
      subst hpp
      mspec (hCall p2 { a with csc := true } r1 a2 h1)
      all_goals (try mvcgen)
      all_goals clear hAll hCall hEval
      all_goals simp_all +zetaDelta [rel_iff]
  | comment =>
    simp only [absExec, Option.some.injEq, Prod.mk.injEq] at habs
    obtain ⟨rfl, rfl⟩ := habs
    mvcgen [exec]
    all_goals clear hAll hCall hEval
    all_goals simp_all +zetaDelta [rel_iff]
  | setLocalPreference e =>
    cases e <;> simp only [absExec, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at habs
    obtain ⟨rfl, rfl⟩ := habs
    mvcgen [exec, evalLong, writeBgp, write]
    all_goals clear hAll hCall hEval
    all_goals simp_all +zetaDelta [rel_iff, Route.modifyBgp, Route.asPath, Route.communities, Function.comp_def]
  | setMetric e =>
    cases e <;> simp only [absExec, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at habs
    obtain ⟨rfl, rfl⟩ := habs
    mvcgen [exec, evalLong, writeBgp, write]
    all_goals clear hAll hCall hEval
    all_goals simp_all +zetaDelta [rel_iff, Route.modifyBgp, Route.asPath, Route.communities, Function.comp_def]
  | setWeight e =>
    simp only [absExec, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at habs
    obtain ⟨rfl, rfl⟩ := habs
    mvcgen [exec, writeBgp, write]
    all_goals clear hAll hCall hEval
    all_goals simp_all +zetaDelta [rel_iff, Route.modifyBgp, Route.asPath, Route.communities, Function.comp_def]
  | setOrigin e =>
    simp only [absExec, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at habs
    obtain ⟨rfl, rfl⟩ := habs
    mvcgen [exec, writeBgp, write]
    all_goals clear hAll hCall hEval
    all_goals simp_all +zetaDelta [rel_iff, Route.modifyBgp, Route.asPath, Route.communities, Function.comp_def]
  | traceable inner =>
    simp only [absExec, Option.bind_eq_bind, Option.bind_eq_some_iff] at habs
    obtain ⟨⟨ro, a2⟩, h2, h3⟩ := habs
    mvcgen [exec]
    mspec (hAll _ a ro a2 h2)
    mvcgen
    all_goals clear hAll hCall hEval
    all_goals simp_all
    all_goals (rename_i h; obtain ⟨h4, _, _⟩ := h; subst h4; simp_all)
  | setCommunities e =>
    cases e <;> simp only [absExec, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq] at habs
    obtain ⟨L, hL, h2⟩ := habs
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rename_i es
    have hes := unionLit?_eq hL
    subst hes
    mvcgen [exec, communityContext, readCommunities, liftEval, union_eval, writeBgp, write]
    all_goals clear hAll hCall hEval
    all_goals (obtain ⟨hc, hr⟩ := ‹CtxOk _ _ ∧ Rel _ _ _ _›; have hu := hc.useOut; have hk := hc.kind)
    all_goals simp_all +zetaDelta [rel_iff, Route.modifyBgp, Route.asPath, Route.communities, Function.comp_def, commsOf, OutputKind.hasBgpAttributes]
  | _ => simp [absExec] at habs

theorem anyM_is (s : CommunitySet) (cc : CommunityContext) (g : Nat) (c : Community) :
    s.toArray.anyM (fun c' => CommunityMatchExpr.eval cc (g + 1) (.is c) c') = .ok (s.contains c) := by
  have : (fun c' => CommunityMatchExpr.eval cc (g + 1) (.is c) c') = fun c' => (pure (c' == c) : EvalM Bool) := by
    funext c'; rw [CommunityMatchExpr.eval.eq_def]
  rw [this, Array.anyM_pure]
  simp [CommunitySet.contains, Array.contains, pure, Except.pure]
  congr 1; funext x; cases h : (x == c) <;> cases h2 : (c == x) <;> simp_all [beq_iff_eq]

theorem acl_sound (cc : CommunityContext) (fuel : Nat) (s : CommunitySet)
    (m : CommunitySetMatchExpr → Option Bool)
    (hm : ∀ e b, m e = some b → CommunitySetMatchExpr.eval cc fuel e s = .ok b) :
    ∀ (lines : Array (LineAction × CommunitySetMatchExpr)) b, absAcl m lines.toList = some b →
      (do
        for (action, e) in lines do
          if ← e.eval cc fuel s then return action == .permit
        return false : EvalM Bool) = .ok b := by
  intro lines b h
  rw [← Array.forIn_toList]
  revert h
  generalize lines.toList = l
  induction l generalizing b with
  | nil => intro h; simp [absAcl] at h; subst h; rfl
  | cons x xs ih =>
    intro h
    obtain ⟨action, e⟩ := x
    simp only [absAcl, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    have := hm e v hv
    cases v
    · simp at h
      have := ih b h
      simp_all [List.forIn_cons, bind, Except.bind, pure, Except.pure]
    · simp at h
      subst h
      simp_all [List.forIn_cons, bind, Except.bind, pure, Except.pure]

theorem setMatch_sound (A : AIn) (cc : CommunityContext) (hc : cc.config = A.config)
    (s : CommunitySet) (hs : ∀ c ∈ A.tracked, s.contains c = A.present.contains c) :
    ∀ fuel e b, absSetMatch A fuel e = some b → CommunitySetMatchExpr.eval cc fuel e s = .ok b := by
  intro fuel
  induction fuel with
  | zero => intro e b h; simp [absSetMatch] at h
  | succ f ih =>
    intro e b h
    cases e with
    | hasCommunity m =>
      cases m <;> simp only [absSetMatch, reduceCtorEq] at h
      rename_i c
      split at h
      · simp at h
      · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        rw [CommunitySetMatchExpr.eval.eq_def]
        simp only
        rw [anyM_is]
        simp only [absHas] at h
        split at h
        · rename_i ht
          simp only [Option.some.injEq] at h
          subst h
          rw [hs c (by simpa using ht)]
        · simp at h
    | reference name =>
      simp only [absSetMatch] at h
      rw [CommunitySetMatchExpr.eval.eq_def]
      simp only [hc]
      split at h
      · rename_i e he
        rw [he]; exact ih e b h
      · simp at h
    | acl lines =>
      simp only [absSetMatch] at h
      rw [CommunitySetMatchExpr.eval.eq_def]
      exact acl_sound cc f s _ ih lines b h
    | _ => simp [absSetMatch] at h

theorem input_eval (c : CommunityContext) :
    CommunitySetExpr.eval c policyFuel .input = pure c.input := by
  show CommunitySetExpr.eval c 256 _ = _
  rw [CommunitySetExpr.eval.eq_def]

theorem eval_sound (A : AIn) (out0 : Route) (fuel : Nat)
    (hCall : ∀ p a res a', absCall A fuel p a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ callPolicy fuel p
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄)
    (hEval : ∀ e a res a', absEval A fuel e a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ eval fuel e
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄) :
    ∀ e a res a', absEval A (fuel + 1) e a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ eval (fuel + 1) e
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄ := by
  intro e a res a' habs
  cases e with
  | static t =>
    simp only [absEval, Option.some.injEq, Prod.mk.injEq] at habs
    obtain ⟨rfl, rfl⟩ := habs
    cases t <;> mvcgen [eval] <;> (clear hCall hEval; simp_all +zetaDelta [rel_iff])
  | call name =>
    simp only [absEval] at habs
    split at habs
    · rename_i hnone
      simp only [Option.some.injEq, Prod.mk.injEq] at habs
      obtain ⟨rfl, rfl⟩ := habs
      mvcgen [eval, lookupPolicy]
      all_goals clear hCall hEval
      all_goals (obtain ⟨hc, hr⟩ := ‹CtxOk _ _ ∧ Rel _ _ _ _›; have hcfg := hc.config; simp_all +zetaDelta [rel_iff])
    · rename_i p hp
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at habs
      obtain ⟨⟨r1, a2⟩, h1, h2⟩ := habs
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      mvcgen [eval, lookupPolicy]
      all_goals first
        | (obtain ⟨hc, hr⟩ := ‹CtxOk _ _ ∧ Rel _ _ _ _›; have hcfg := hc.config; clear hCall hEval; simp_all +zetaDelta [rel_iff]; done)
        | skip
      rename_i ctx s h p2 hp2 t
      have hpp : p2 = p := by rw [h.1.config, hp] at hp2; exact (Option.some.inj hp2).symm
      subst hpp
      mspec (hCall p2 { a with cec := true } r1 a2 h1)
      all_goals (try mvcgen)
      all_goals clear hCall hEval
      all_goals simp_all +zetaDelta [rel_iff]
  | not e =>
    simp only [absEval, Option.bind_eq_bind, Option.bind_eq_some_iff] at habs
    obtain ⟨⟨r1, a2⟩, h1, h2⟩ := habs
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    mvcgen [eval]
    mspec (hEval e a r1 a2 h1)
    mvcgen
    all_goals clear hCall hEval
    all_goals (rename_i h; obtain ⟨h4, _, _⟩ := h; subst h4; simp_all)
  | matchPrefixSet ps =>
    cases ps with
    | named nm =>
      simp only [absEval] at habs
      split at habs
      · rename_i hnone
        simp only [Option.some.injEq, Prod.mk.injEq] at habs
        obtain ⟨rfl, rfl⟩ := habs
        mvcgen [eval]
        all_goals (obtain ⟨hc, hr⟩ := ‹CtxOk _ _ ∧ Rel _ _ _ _›; have hcfg := hc.config; simp_all +zetaDelta [rel_iff])
      · rename_i l hl
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at habs
        obtain ⟨b, hb, h2⟩ := habs
        simp only [Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        mvcgen [eval]
        all_goals (obtain ⟨hc, hr⟩ := ‹CtxOk _ _ ∧ Rel _ _ _ _›; have hcfg := hc.config; have hn := hc.named nm b l hb hl; simp_all +zetaDelta [rel_iff])
    | _ => simp [absEval] at habs
  | matchProtocol ps =>
    simp only [absEval, Option.bind_eq_bind, Option.bind_eq_some_iff] at habs
    obtain ⟨pr, hpr, h2⟩ := habs
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    mvcgen [eval]
    all_goals (obtain ⟨hc, hr⟩ := ‹CtxOk _ _ ∧ Rel _ _ _ _›; have hp := hc.proto pr hpr; simp_all +zetaDelta [rel_iff])
  | matchCommunities se me =>
    cases se <;> simp only [absEval, Option.bind_eq_bind, Option.bind_eq_some_iff, reduceCtorEq] at habs
    obtain ⟨b, hb, h2⟩ := habs
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    mvcgen [eval, communityContext, readCommunities, liftEval, input_eval]
    all_goals first
      | (obtain ⟨hc, hr⟩ := ‹CtxOk _ _ ∧ Rel _ _ _ _›; have hu := hc.useOut; have hk := hc.kind; have hrf := hr.rfi; clear hCall hEval; simp_all +zetaDelta [rel_iff]; done)
      | skip
    rename_i ctx s h hu hrf
    have hm : CommunitySetMatchExpr.eval { config := ctx.config, input := ctx.original.communities }
        policyFuel me ctx.original.communities = pure b :=
      setMatch_sound A _ h.1.config _ h.1.comms _ me b hb
    rw [hm]
    mvcgen
  | conjunction es =>
    simp only [absEval] at habs
    mvcgen [eval]
    invariants
    · ⇓? ⟨cur, b⟩ ctx s => ⌜CtxOk A ctx ∧
        ((b.1 = none ∧ ∃ a1, Rel out0 ctx s a1 ∧ seqConj (absEval A fuel) cur.suffix a1 = some (res, a')) ∨
         (b.1 = some res ∧ Rel out0 ctx s a' ∧ cur.suffix = []))⌝
    case vc1.step pref cur suff hl b ctx s h =>
      obtain ⟨hctx, ⟨hb, a1, hrel, hseq⟩ | ⟨_, _, hsuf⟩⟩ := h
      · simp only [seqConj, Option.bind_eq_bind, Option.bind_eq_some_iff] at hseq
        obtain ⟨⟨r1, a2⟩, hex, hk⟩ := hseq
        mspec (hEval cur a1 r1 a2 hex)
        mvcgen
        all_goals clear hEval hCall
        all_goals simp_all
        all_goals rel_close
      · simp at hsuf
    all_goals clear hEval hCall
    all_goals simp_all
    all_goals rel_close
  | _ => simp [absEval] at habs

/-- **The abstract evaluator is exact**, at every fuel. -/
theorem sound (A : AIn) (out0 : Route) : ∀ fuel,
    (∀ stmts a res a', absExecAll A fuel stmts a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ execAll fuel stmts
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄) ∧
    (∀ p a res a', absCall A fuel p a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ callPolicy fuel p
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄) ∧
    (∀ st a res a', absExec A fuel st a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ exec fuel st
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄) ∧
    (∀ e a res a', absEval A fuel e a = some (res, a') →
      ⦃fun ctx s => ⌜CtxOk A ctx ∧ Rel out0 ctx s a⌝⦄ eval fuel e
      ⦃⇓? r ctx s => ⌜r = res ∧ CtxOk A ctx ∧ Rel out0 ctx s a'⌝⦄) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ _ _ _ h => ?_, fun _ _ _ _ h => ?_, fun _ _ _ _ h => ?_, fun _ _ _ _ h => ?_⟩ <;>
      simp [absExecAll, absCall, absExec, absEval] at h
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval⟩ := ih
    exact ⟨execAll_sound A out0 fuel hExec, call_sound A out0 fuel hExec,
      exec_sound A out0 fuel hAll hCall hEval, eval_sound A out0 fuel hCall hEval⟩

/-- **The outcome of a policy**, from the abstract evaluator. -/
theorem process_sound {A : AIn} {ctx : Context} {pol : RoutingPolicy} {out0 : Route} {o : Outcome}
    {acc : Bool} {L : Option (Array Community)} (hctx : CtxOk A ctx) (hout : out0.bgp.isSome = true)
    (h : process ctx pol out0 = .ok o) (habs : absProcess A pol = some (acc, L)) :
    o.accepted = acc ∧ o.output.asPath = out0.asPath ∧ o.output.bgp.isSome = true ∧
      o.output.communities = commsOf ctx.original out0 L ∧ o.output.nextHop = out0.nextHop ∧
      o.output.generated = out0.generated := by
  simp only [absProcess, Option.bind_eq_bind, Option.bind_eq_some_iff] at habs
  obtain ⟨⟨r, a⟩, hr, habs⟩ := habs
  simp only [Option.some.injEq, Prod.mk.injEq] at habs
  obtain ⟨rfl, rfl⟩ := habs
  simp only [process, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i res hres
    cases h
    have := triple_result ((sound A out0 policyFuel).2.1 pol {} r a hr)
      (P := fun ctx' s => CtxOk A ctx' ∧ Rel out0 ctx' s {})
      ⟨hctx, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hout, rfl, rfl, rfl⟩⟩ hres
    obtain ⟨h1, _, h3⟩ := this
    subst h1
    exact ⟨by simp [h3.supp], h3.asPath, h3.bgp, h3.comms, h3.nextHop, h3.generated⟩

end FatTree.Abs
