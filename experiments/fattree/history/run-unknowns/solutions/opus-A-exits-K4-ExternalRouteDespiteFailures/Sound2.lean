import experiments.fattree.runs.trial.Sound

/-!
# Soundness of the abstract interpreter: statements
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Policy

/-- What the abstraction assumes of the context. -/
def CtxOk (E : AEnv) (ctx : Context) : Prop :=
  ctx.config = E.cfg ∧ ctx.useOutputAttributes = false ∧ ctx.outputKind = .bgp ∧
  (∀ c ∈ tracked, ctx.original.communities.contains c = E.K c) ∧ External ctx.original.network

/-- What the abstraction knows of the state: the output carries the tracked communities `a`,
keeps its next hop `nh` and AS path `ap`, and the flags stay at their defaults. -/
def StOk (nh : NextHop) (ap : AsPath) (s : State) (a : Bits) : Prop :=
  (∀ c ∈ tracked, s.output.communities.contains c = a c) ∧ s.defaultAction = false ∧
  s.localDefaultAction = false ∧ s.suppressed = none ∧ s.readFromIntermediate = false ∧
  s.output.nextHop = nh ∧ s.output.asPath = ap ∧ s.output.bgp.isSome = true ∧
  s.output.generated = false

section
variable (E : AEnv) (nh : NextHop) (ap : AsPath)

abbrev ExecSound (f : Nat) : Prop :=
  ∀ st a res ctx s r s', CtxOk E ctx → StOk nh ap s a → aExec E f st a = some res →
    exec f st ctx s = .ok (r, s') → r = res.1 ∧ StOk nh ap s' res.2

abbrev EvalSound (f : Nat) : Prop :=
  ∀ e a res ctx s r s', CtxOk E ctx → StOk nh ap s a → aEval E f e a = some res →
    eval f e ctx s = .ok (r, s') → r = res.1 ∧ StOk nh ap s' res.2

abbrev CallSound (f : Nat) : Prop :=
  ∀ p a res ctx s r s', CtxOk E ctx → StOk nh ap s a → aCall E f p a = some res →
    callPolicy f p ctx s = .ok (r, s') → r = res.1 ∧ StOk nh ap s' res.2

abbrev AllSound (f : Nat) : Prop :=
  ∀ stmts a res ctx s r s', CtxOk E ctx → StOk nh ap s a → aAll E f stmts a = some res →
    execAll f stmts ctx s = .ok (r, s') → r = res.1 ∧ StOk nh ap s' res.2

theorem execAll_loop (f : Nat) (hE : ExecSound E nh ap f) :
    ∀ (l : List Statement) a res ctx s r s', CtxOk E ctx → StOk nh ap s a →
      aSeq (aExec E f) l a = some res → execAll (f + 1) l.toArray ctx s = .ok (r, s') →
      r = res.1 ∧ StOk nh ap s' res.2 := by
  intro l
  induction l with
  | nil =>
    intro a res ctx s r s' _ hs ha hr
    simp only [aSeq, Option.some.injEq] at ha; subst ha
    simp only [execAll] at hr
    rw [← Array.forIn_toList] at hr
    simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, hs⟩
  | cons st rest ih =>
    intro a res ctx s r s' hc hs ha hr
    simp only [aSeq] at ha
    split at ha
    · rename_i r1 a1 hst
      have ih' := ih a1 res ctx
      simp only [execAll] at hr ih'
      rw [← Array.forIn_toList] at hr ih'
      simp only [List.toList_toArray, List.forIn_cons] at hr ih'
      cases hv : exec f st ctx s with
      | error e => simp [bind, ReaderT.bind, StateT.bind, Except.bind, hv] at hr
      | ok v =>
        obtain ⟨rv, sv⟩ := v
        simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hv] at hr ih'
        obtain ⟨hr1, hs1⟩ := hE st a (r1, a1) ctx s rv sv hc hs hst hv
        simp only at hr1; subst hr1
        split at ha
        · rename_i hx
          simp only [Option.some.injEq] at ha; subst ha
          simp only [Bool.or_eq_true] at hx
          simp [hx, pure, ReaderT.pure, StateT.pure, Except.pure] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact ⟨rfl, hs1⟩
        · rename_i hx
          rw [if_neg hx] at hr
          simp only [pure, ReaderT.pure, StateT.pure, Except.pure] at hr ih'
          exact ih' sv r s' hc hs1 ha hr
    · cases ha


/-- The result `callPolicy` gives after its loop. -/
def callRes : Option Result → Result
  | some r => if r.exit then r else { r with ret := false }
  | none => { fallThrough := true, value := false }

theorem aCall_eq (f : Nat) (p : RoutingPolicy) (a : Bits) :
    aCall E (f + 1) p a = (aSeq (aExec E f) p.statements.toList a).map
      fun (o, a') => (callRes o, a') := by
  simp only [aCall]
  split <;> rename_i h <;> simp [h, callRes]

theorem callPolicy_loop (f : Nat) (hE : ExecSound E nh ap f) :
    ∀ (l : List Statement) (p : RoutingPolicy) a o a' ctx s r s', p.statements.toList = l →
      CtxOk E ctx → StOk nh ap s a →
      aSeq (aExec E f) l a = some (o, a') → callPolicy (f + 1) p ctx s = .ok (r, s') →
      r = callRes o ∧ StOk nh ap s' a' := by
  intro l
  induction l with
  | nil =>
    intro p a o a' ctx s r s' hp _ hs ha hr
    simp only [aSeq, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
    simp only [callPolicy] at hr
    rw [← Array.forIn_toList, hp] at hr
    simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
      MonadLift.monadLift] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨by simp [callRes, hs.2.1], hs⟩
  | cons st rest ih =>
    intro p a o a' ctx s r s' hp hc hs ha hr
    simp only [aSeq] at ha
    split at ha
    · rename_i r1 a1 hst
      have ih' := ih ⟨p.name, rest.toArray⟩ a1 o a' ctx
      simp only [callPolicy] at hr ih'
      rw [← Array.forIn_toList, hp] at hr
      rw [← Array.forIn_toList] at ih'
      simp only [List.toList_toArray, List.forIn_cons, forall_const] at hr ih'
      cases hv : exec f st ctx s with
      | error e => simp [bind, ReaderT.bind, StateT.bind, Except.bind, hv] at hr
      | ok v =>
        obtain ⟨rv, sv⟩ := v
        simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hv] at hr ih'
        obtain ⟨hr1, hs1⟩ := hE st a (r1, a1) ctx s rv sv hc hs hst hv
        simp only at hr1; subst hr1
        split at ha
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
          by_cases he : rv.exit = true
          · rw [if_pos he] at hr
            simp [pure, ReaderT.pure, StateT.pure, Except.pure] at hr
            obtain ⟨rfl, rfl⟩ := hr
            exact ⟨by simp [callRes, he], hs1⟩
          · have hret : rv.ret = true := by simp_all
            rw [if_neg he, if_pos hret] at hr
            simp [pure, ReaderT.pure, StateT.pure, Except.pure] at hr
            obtain ⟨rfl, rfl⟩ := hr
            exact ⟨by simp [callRes, he], hs1⟩
        · rename_i hx
          have he : ¬ rv.exit = true := by simp_all
          have hret : ¬ rv.ret = true := by simp_all
          rw [if_neg he, if_neg hret] at hr
          simp only [pure, ReaderT.pure, StateT.pure, Except.pure] at hr ih'
          exact ih' sv r s' hc hs1 ha hr
    · cases ha

theorem conj_loop (f : Nat) (hV : EvalSound E nh ap f) :
    ∀ (l : List BooleanExpr) a res ctx s r s', CtxOk E ctx → StOk nh ap s a →
      aConj (aEval E f) l a = some res → eval (f + 1) (.conjunction l.toArray) ctx s = .ok (r, s') →
      r = res.1 ∧ StOk nh ap s' res.2 := by
  intro l
  induction l with
  | nil =>
    intro a res ctx s r s' _ hs ha hr
    simp only [aConj, Option.some.injEq] at ha; subst ha
    simp only [eval] at hr
    rw [← Array.forIn_toList] at hr
    simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
      Except.pure] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, hs⟩
  | cons e rest ih =>
    intro a res ctx s r s' hc hs ha hr
    simp only [aConj] at ha
    split at ha
    · rename_i r1 a1 hst
      have ih' := ih a1 res ctx
      simp only [eval] at hr ih'
      rw [← Array.forIn_toList] at hr ih'
      simp only [List.toList_toArray, List.forIn_cons] at hr ih'
      cases hv : eval f e ctx s with
      | error e => simp [bind, ReaderT.bind, StateT.bind, Except.bind, hv] at hr
      | ok v =>
        obtain ⟨rv, sv⟩ := v
        simp only [bind, ReaderT.bind, StateT.bind, Except.bind, hv] at hr ih'
        obtain ⟨hr1, hs1⟩ := hV e a (r1, a1) ctx s rv sv hc hs hst hv
        simp only at hr1; subst hr1
        by_cases he : rv.exit = true
        · rw [if_pos he] at ha hr
          simp only [Option.some.injEq] at ha; subst ha
          simp [pure, ReaderT.pure, StateT.pure, Except.pure] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact ⟨rfl, hs1⟩
        · rw [if_neg he] at ha hr
          by_cases hn : (!rv.value) = true
          · rw [if_pos hn] at ha hr
            simp only [Option.some.injEq] at ha; subst ha
            simp [pure, ReaderT.pure, StateT.pure, Except.pure] at hr
            obtain ⟨rfl, rfl⟩ := hr
            exact ⟨rfl, hs1⟩
          · rw [if_neg hn] at ha hr
            simp only [pure, ReaderT.pure, StateT.pure, Except.pure] at hr ih'
            exact ih' sv r s' hc hs1 ha hr
    · cases ha


theorem stOk_modify {s : State} {a : Bits} (h : StOk nh ap s a) (f : State → State)
    (hf : (f s).output = s.output) (h1 : (f s).defaultAction = s.defaultAction)
    (h2 : (f s).localDefaultAction = s.localDefaultAction) (h3 : (f s).suppressed = s.suppressed)
    (h4 : (f s).readFromIntermediate = s.readFromIntermediate) : StOk nh ap (f s) a := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨by rw [hf]; exact a1, h1 ▸ a2, h2 ▸ a3, h3 ▸ a4, h4 ▸ a5, hf ▸ a6, hf ▸ a7, hf ▸ a8, hf ▸ a9⟩

theorem exec_static (t : StaticStatementType) (r0 : Result) (ht : aStatic t = some r0)
    (ctx : Context) (s : State) (a : Bits) (hs : StOk nh ap s a) (r : Result) (s' : State)
    (h : staticStatement t ctx s = .ok (r, s')) : r = r0 ∧ StOk nh ap s' a := by
  cases t <;> simp [aStatic] at ht <;> subst ht <;>
    simp [staticStatement, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe,
      MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, bind, ReaderT.bind,
      StateT.bind, Except.bind] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [hs.2.2.1] <;> exact hs


theorem unionLit_eq {e : CommunitySetExpr} {L : Array Community} (h : unionLit? e = some L) :
    e = .union #[.input, .literal L] := by
  unfold unionLit? at h
  split at h
  · rename_i es
    split at h
    · rename_i hes
      simp only [Option.some.injEq] at h; subst h
      congr
      cases es; simp_all
    · cases h
  · cases h

theorem csUnion (cctx : CommunityContext) (L : Array Community) :
    CommunitySetExpr.eval cctx policyFuel (.union #[.input, .literal L]) =
      .ok (.ofArray ((#[] ++ cctx.input.toArray) ++ (CommunitySet.ofArray L).toArray)) := by
  show CommunitySetExpr.eval cctx (255 + 1) _ = _
  rw [CommunitySetExpr.eval]
  simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil]
  rw [CommunitySetExpr.eval, CommunitySetExpr.eval]
  rfl

theorem csInput (cctx : CommunityContext) :
    CommunitySetExpr.eval cctx policyFuel .input = .ok cctx.input := by
  show CommunitySetExpr.eval cctx (255 + 1) _ = _
  rw [CommunitySetExpr.eval]
  rfl

end

end FatTree.Exits.K4.Trial
