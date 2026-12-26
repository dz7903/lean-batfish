import experiments.fattree.runs.trial.Ok

/-!
# `okCall` policies never fail
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Policy

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

section
variable (cfg : Configuration)

abbrev GoodS (s : State) : Prop := s.readFromIntermediate = false

abbrev ExecOk (f : Nat) : Prop :=
  ∀ st ctx s, ctx.config = cfg → GoodS s → okExec cfg f st = true →
    ∃ r s', exec f st ctx s = .ok (r, s') ∧ GoodS s'

abbrev EvalOk (f : Nat) : Prop :=
  ∀ e ctx s, ctx.config = cfg → GoodS s → okEval cfg f e = true →
    ∃ r s', eval f e ctx s = .ok (r, s') ∧ GoodS s'

abbrev CallOk' (f : Nat) : Prop :=
  ∀ p ctx s, ctx.config = cfg → GoodS s → okCall cfg f p = true →
    ∃ r s', callPolicy f p ctx s = .ok (r, s') ∧ GoodS s'

abbrev AllOk (f : Nat) : Prop :=
  ∀ stmts ctx s, ctx.config = cfg → GoodS s → okAll cfg f stmts = true →
    ∃ r s', execAll f stmts ctx s = .ok (r, s') ∧ GoodS s'

theorem execAll_ok (f : Nat) (hE : ExecOk cfg f) :
    ∀ (l : List Statement) ctx s, ctx.config = cfg → GoodS s → (l.all (okExec cfg f)) = true →
      ∃ r s', execAll (f + 1) l.toArray ctx s = .ok (r, s') ∧ GoodS s' := by
  intro l
  induction l with
  | nil =>
    intro ctx s _ hs _
    simp only [execAll]
    rw [← Array.forIn_toList]
    simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure]
    exact ⟨_, _, ⟨rfl, rfl⟩, hs⟩
  | cons st rest ih =>
    intro ctx s hc hs ha
    simp only [List.all_cons, Bool.and_eq_true] at ha
    have ih' := ih ctx
    simp only [execAll] at ih' ⊢
    rw [← Array.forIn_toList] at ih' ⊢
    simp only [List.toList_toArray, List.forIn_cons] at ih' ⊢
    obtain ⟨rv, sv, hv, hsv⟩ := hE st ctx s hc hs ha.1
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hv] at ih' ⊢
    by_cases hx : (rv.exit || rv.ret) = true
    · rw [if_pos hx]
      simp [pure, ReaderT.pure, StateT.pure, Except.pure]
      exact ⟨_, _, ⟨rfl, rfl⟩, hsv⟩
    · rw [if_neg hx]
      simp only [pure, ReaderT.pure, StateT.pure, Except.pure] at ih' ⊢
      exact ih' sv hc hsv ha.2

theorem callPolicy_ok (f : Nat) (hE : ExecOk cfg f) :
    ∀ (l : List Statement) (p : RoutingPolicy) ctx s, p.statements.toList = l →
      ctx.config = cfg → GoodS s → (l.all (okExec cfg f)) = true →
      ∃ r s', callPolicy (f + 1) p ctx s = .ok (r, s') ∧ GoodS s' := by
  intro l
  induction l with
  | nil =>
    intro p ctx s hp _ hs _
    simp only [callPolicy]
    rw [← Array.forIn_toList, hp]
    simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
      MonadLift.monadLift]
    exact ⟨_, _, ⟨rfl, rfl⟩, hs⟩
  | cons st rest ih =>
    intro p ctx s hp hc hs ha
    simp only [List.all_cons, Bool.and_eq_true] at ha
    have ih' := ih ⟨p.name, rest.toArray⟩ ctx
    simp only [callPolicy] at ih' ⊢
    rw [← Array.forIn_toList, hp]
    rw [← Array.forIn_toList] at ih'
    simp only [List.toList_toArray, List.forIn_cons, forall_const] at ih' ⊢
    obtain ⟨rv, sv, hv, hsv⟩ := hE st ctx s hc hs ha.1
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hv] at ih' ⊢
    by_cases he : rv.exit = true
    · rw [if_pos he]
      simp [pure, ReaderT.pure, StateT.pure, Except.pure]
      exact ⟨_, _, ⟨rfl, rfl⟩, hsv⟩
    · rw [if_neg he]
      by_cases hret : rv.ret = true
      · rw [if_pos hret]
        simp [pure, ReaderT.pure, StateT.pure, Except.pure]
        exact ⟨_, _, ⟨rfl, rfl⟩, hsv⟩
      · rw [if_neg hret]
        simp only [pure, ReaderT.pure, StateT.pure, Except.pure] at ih' ⊢
        exact ih' sv hc hsv ha.2

theorem conj_ok (f : Nat) (hV : EvalOk cfg f) :
    ∀ (l : List BooleanExpr) ctx s, ctx.config = cfg → GoodS s → (l.all (okEval cfg f)) = true →
      ∃ r s', eval (f + 1) (.conjunction l.toArray) ctx s = .ok (r, s') ∧ GoodS s' := by
  intro l
  induction l with
  | nil =>
    intro ctx s _ hs _
    simp only [eval]
    rw [← Array.forIn_toList]
    simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure]
    exact ⟨_, _, ⟨rfl, rfl⟩, hs⟩
  | cons e rest ih =>
    intro ctx s hc hs ha
    simp only [List.all_cons, Bool.and_eq_true] at ha
    have ih' := ih ctx
    simp only [eval] at ih' ⊢
    rw [← Array.forIn_toList] at ih' ⊢
    simp only [List.toList_toArray, List.forIn_cons] at ih' ⊢
    obtain ⟨rv, sv, hv, hsv⟩ := hV e ctx s hc hs ha.1
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hv] at ih' ⊢
    by_cases he : rv.exit = true
    · rw [if_pos he]
      simp [pure, ReaderT.pure, StateT.pure, Except.pure]
      exact ⟨_, _, ⟨rfl, rfl⟩, hsv⟩
    · rw [if_neg he]
      by_cases hn : (!rv.value) = true
      · rw [if_pos hn]
        simp [pure, ReaderT.pure, StateT.pure, Except.pure]
        exact ⟨_, _, ⟨rfl, rfl⟩, hsv⟩
      · rw [if_neg hn]
        simp only [pure, ReaderT.pure, StateT.pure, Except.pure] at ih' ⊢
        exact ih' sv hc hsv ha.2

theorem exec_ok_succ (f : Nat) (hV : EvalOk cfg f) (hA : AllOk cfg f) : ExecOk cfg (f + 1) := by
  intro st ctx s hc hs ha
  cases st with
  | static t =>
    simp only [exec]
    cases t <;> simp [okExec, okStatic] at ha <;>
      simp [staticStatement, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe,
        MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, bind, ReaderT.bind,
        StateT.bind, Except.bind] <;> exact ⟨_, _, ⟨rfl, rfl⟩, hs⟩
  | ifThen g ts fs =>
    simp only [okExec, Bool.and_eq_true] at ha
    obtain ⟨⟨hg, hts⟩, hfs⟩ := ha
    obtain ⟨rv, sv, hv, hsv⟩ := hV g ctx s hc hs hg
    simp only [exec, bind, ReaderT.bind, StateT.bind, Except.bind, hv]
    by_cases hx : rv.exit = true
    · rw [if_pos hx]
      simp [pure, ReaderT.pure, StateT.pure, Except.pure]; exact ⟨_, _, ⟨rfl, rfl⟩, hsv⟩
    · rw [if_neg hx]
      simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
      obtain ⟨rw', sw, hw, hsw⟩ := hA (if rv.value = true then ts else fs) ctx sv hc hsv
        (by split <;> assumption)
      rw [hw]; dsimp only
      split <;> simp [pure, ReaderT.pure, StateT.pure, Except.pure] <;> exact ⟨_, _, ⟨rfl, rfl⟩, hsw⟩
  | traceable inner =>
    simp only [okExec] at ha
    obtain ⟨rw', sw, hw, hsw⟩ := hA inner ctx s hc hs ha
    simp only [exec, bind, ReaderT.bind, StateT.bind, Except.bind, hw]
    split <;> simp [pure, ReaderT.pure, StateT.pure, Except.pure] <;> exact ⟨_, _, ⟨rfl, rfl⟩, hsw⟩
  | setLocalPreference e =>
    cases e <;> simp only [okExec, reduceCtorEq, Bool.false_eq_true] at ha
    simp [exec, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read,
      ReaderT.read, liftM, monadLift, MonadLift.monadLift, pure, ReaderT.pure, StateT.pure,
      Except.pure, get, getThe, MonadStateOf.get, StateT.get, writeBgp, write, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, evalLong]
    cases hk : ctx.outputKind.hasBgpAttributes <;> (try simp only [hk]) <;> exact ⟨_, _, rfl, hs⟩
  | setMetric e =>
    cases e <;> simp only [okExec, reduceCtorEq, Bool.false_eq_true] at ha
    simp [exec, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read,
      ReaderT.read, liftM, monadLift, MonadLift.monadLift, pure, ReaderT.pure, StateT.pure,
      Except.pure, get, getThe, MonadStateOf.get, StateT.get, writeBgp, write, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, evalLong]
    exact ⟨_, _, ⟨rfl, rfl⟩, hs⟩
  | setCommunities e =>
    simp only [okExec, Option.isSome_iff_exists] at ha
    obtain ⟨L, hL⟩ := ha
    have he := unionLit_eq hL; subst he
    simp [exec, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read,
      ReaderT.read, liftM, monadLift, MonadLift.monadLift, communityContext, readCommunities,
      liftEval, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get,
      StateT.get, writeBgp, write, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      StateT.lift, csUnion]
    have hs' : s.readFromIntermediate = false := hs
    cases hk : ctx.outputKind.hasBgpAttributes <;> cases hu : ctx.useOutputAttributes <;>
      simp [hk, hu, hs', ReaderT.bind, StateT.bind, Except.bind, StateT.get, StateT.pure, ReaderT.pure,
        StateT.modifyGet, StateT.lift, pure, Except.pure, bind] <;> exact ⟨_, _, ⟨rfl, rfl⟩, by simpa using hs'⟩
  | _ => simp [okExec] at ha

theorem eval_ok_succ (f : Nat) (hV : EvalOk cfg f) (hC : CallOk' cfg f) : EvalOk cfg (f + 1) := by
  intro e ctx s hc hs ha
  cases e with
  | static t =>
    cases t <;> simp only [okEval, reduceCtorEq, Bool.false_eq_true] at ha <;>
      simp [eval, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
        Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
        MonadLift.monadLift] <;> exact ⟨_, _, ⟨rfl, rfl⟩, hs⟩
  | call name =>
    simp only [okEval] at ha
    split at ha
    · rename_i p hp
      simp only [eval, lookupPolicy, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe,
        MonadReaderOf.read, ReaderT.read, liftM, monadLift, MonadLift.monadLift, pure,
        ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, modify,
        modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, hc, hp]
      obtain ⟨rv, sv, hv, hsv⟩ := hC p ctx { s with callExprContext := true } hc hs ha
      rw [hv]
      exact ⟨_, _, rfl, hsv⟩
    · cases ha
  | conjunction es =>
    simp only [okEval] at ha
    have := conj_ok cfg f hV es.toList ctx s hc hs ha
    simpa using this
  | matchCommunities se me =>
    cases se <;> simp only [okEval, reduceCtorEq, Bool.false_eq_true] at ha
    obtain ⟨v, hv⟩ := okCsm_sound cfg { config := ctx.config, input := ctx.original.communities }
      ctx.original.communities hc policyFuel me ha
    have hs' : s.readFromIntermediate = false := hs
    cases hu : ctx.useOutputAttributes <;> cases hk : ctx.outputKind.hasBgpAttributes <;>
    simp [eval, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read,
      ReaderT.read, liftM, monadLift, MonadLift.monadLift, communityContext, readCommunities,
      liftEval, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get,
      StateT.get, hu, hk, hs', StateT.lift, csInput]
    all_goals first
      | (obtain ⟨v, hv⟩ := okCsm_sound cfg { config := ctx.config, input := ctx.original.communities }
          ctx.original.communities hc policyFuel me ha
         rw [hv]; exact ⟨_, _, rfl, hs⟩)
      | (obtain ⟨v, hv⟩ := okCsm_sound cfg { config := ctx.config, input := s.output.communities }
          s.output.communities hc policyFuel me ha
         rw [hv]; exact ⟨_, _, rfl, hs⟩)
  | matchPrefixSet ps =>
    cases ps <;> simp only [okEval, reduceCtorEq, Bool.false_eq_true] at ha
    rename_i name
    simp only [Option.isSome_iff_exists] at ha
    obtain ⟨l, hl⟩ := ha
    simp [eval, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe,
      MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, hc, hl]
    exact ⟨_, _, ⟨rfl, rfl⟩, hs⟩
  | _ => simp [okEval] at ha

theorem ok_all : ∀ f, ExecOk cfg f ∧ EvalOk cfg f ∧ CallOk' cfg f ∧ AllOk cfg f := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ _ _ ha <;>
      simp [okExec, okEval, okCall, okAll] at ha
  | succ f ih =>
    obtain ⟨hE, hV, hC, hA⟩ := ih
    refine ⟨exec_ok_succ cfg f hV hA, eval_ok_succ cfg f hV hC, ?_, ?_⟩
    · intro p ctx s hc hs ha
      simp only [okCall] at ha
      exact callPolicy_ok cfg f hE _ p ctx s rfl hc hs ha
    · intro stmts ctx s hc hs ha
      simp only [okAll] at ha
      have := execAll_ok cfg f hE stmts.toList ctx s hc hs ha
      simpa using this

end

/-- **A policy that passes `okCall` never fails**, on any route. -/
theorem process_ok' {ctx : Context} {P : RoutingPolicy} {out : Route}
    (h : okCall ctx.config policyFuel P = true) : ∃ o, process ctx P out = .ok o := by
  obtain ⟨r, s', hrun, _⟩ := (ok_all ctx.config policyFuel).2.2.1 P ctx { output := out } rfl rfl h
  exact ⟨{ accepted := r.value && s'.suppressed != some true, output := s'.output }, by
    simp only [process, bind, Except.bind, ReaderT.run, StateT.run]
    rw [hrun]
    rfl⟩

end FatTree.Exits.K4.Trial
