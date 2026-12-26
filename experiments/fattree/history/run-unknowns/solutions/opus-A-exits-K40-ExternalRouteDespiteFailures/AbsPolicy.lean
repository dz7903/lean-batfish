import experiments.fattree.runs.trial.AbsComm

/-! # Running routing policies on routes known up to some communities

`aAll`, `aCall`, `aExec`, `aEval` follow the interpreter (`Policy/Eval.lean`) on a route whose
membership is known for the communities the policy tests. The abstract state is what the policy
did to the output's communities: nothing (`none`), or set them to "the input's (if the flag is
set) plus literal communities". Unsupported constructs give `none`. `abs_sound` proves that the
interpreter agrees, for Cisco-style policies (`CtxOk`), and leaves the other attributes that
matter here (network, next hop, protocol, distance, AS path) unchanged. -/

namespace FatTreeProof

open LeanBatfish Policy

abbrev AState := Option (Bool × Array Community)

/-- Run abstractly a list of statements as `execAll` does. -/
def seqA (g : Statement → AState → Option (Result × AState)) :
    List Statement → AState → Option (Option Result × AState)
  | [], a => some (none, a)
  | st :: rest, a => match g st a with
    | some (r, a') => if r.exit || r.ret then some (some r, a') else seqA g rest a'
    | none => none

/-- Run abstractly a policy's statements as `callPolicy` does (default action *reject*). -/
def seqC (g : Statement → AState → Option (Result × AState)) :
    List Statement → AState → Option (Result × AState)
  | [], a => some ({ fallThrough := true, value := false }, a)
  | st :: rest, a => match g st a with
    | some (r, a') => if r.exit then some (r, a') else if r.ret then some ({ r with ret := false }, a')
      else seqC g rest a'
    | none => none

def seqConj (g : BooleanExpr → AState → Option (Result × AState)) :
    List BooleanExpr → AState → Option (Result × AState)
  | [], a => some ({ value := true }, a)
  | e :: rest, a => match g e a with
    | some (r, a') => if r.exit then some (r, a') else if !r.value then some ({ r with ret := false }, a')
      else seqConj g rest a'
    | none => none

def seqDisj (g : BooleanExpr → AState → Option (Result × AState)) :
    List BooleanExpr → AState → Option (Result × AState)
  | [], a => some ({ value := false }, a)
  | e :: rest, a => match g e a with
    | some (r, a') => if r.exit then some (r, a') else if r.value then some ({ r with ret := false }, a')
      else seqDisj g rest a'
    | none => none

def aStatic : StaticStatementType → Option Result
  | .defaultAction => some { exit := true, value := false }
  | .exitAccept => some { exit := true, value := true }
  | .exitReject => some { exit := true, value := false }
  | .fallThrough => some { ret := true, fallThrough := true }
  | .return => some { ret := true }
  | .returnFalse => some { ret := true, value := false }
  | .returnTrue => some { ret := true, value := true }
  | .returnLocalDefaultAction => some { ret := true, value := false }
  | _ => none

def literalLong : LongExpr → Bool
  | .literal _ => true
  | _ => false

/-- What the abstract interpreter knows: the configuration, the known memberships of the
original route's communities, and the values of prefix-set matches on its network. -/
structure AEnv where
  cfg : Configuration
  known : List (Community × Bool)
  pfx : PrefixSetExpr → Option Bool

mutual

def aAll (E : AEnv) : Nat → Array Statement → AState → Option (Option Result × AState)
  | 0, _, _ => none
  | f + 1, stmts, a => seqA (aExec E f) stmts.toList a

def aCall (E : AEnv) : Nat → RoutingPolicy → AState → Option (Result × AState)
  | 0, _, _ => none
  | f + 1, p, a => seqC (aExec E f) p.statements.toList a

def aExec (E : AEnv) : Nat → Statement → AState → Option (Result × AState)
  | 0, _, _ => none
  | f + 1, st, a =>
    match st with
    | .static t => (aStatic t).map (·, a)
    | .ifThen g ts fs => do
      let (gr, a1) ← aEval E f g a
      if gr.exit then some (gr, a1) else
      match aAll E f (if gr.value then ts else fs) a1 with
      | some (some r, a2) => some (r, a2)
      | some (none, a2) => some ({ fallThrough := true }, a2)
      | none => none
    | .call name =>
      match E.cfg.routingPolicies.find? name with
      | none => some ({ value := false }, a)
      | some p => (aCall E f p a).map fun (r, a') => ({ r with ret := false }, a')
    | .comment => some ({}, a)
    | .setDefaultPolicy _ => some ({}, a)
    | .setLocalPreference e => if literalLong e then some ({}, a) else none
    | .setMetric e => if literalLong e then some ({}, a) else none
    | .setWeight _ => some ({}, a)
    | .setOrigin _ => some ({}, a)
    | .setCommunities e => (aCS E.cfg policyFuel e).map fun x => ({}, some x)
    | .traceable inner =>
      match aAll E f inner a with
      | some (some r, a2) => some (r, a2)
      | some (none, a2) => some ({ fallThrough := true }, a2)
      | none => none
    | _ => none

def aEval (E : AEnv) : Nat → BooleanExpr → AState → Option (Result × AState)
  | 0, _, _ => none
  | f + 1, e, a =>
    match e with
    | .static .true => some ({ value := true }, a)
    | .static .false => some ({ value := false }, a)
    | .call name =>
      match E.cfg.routingPolicies.find? name with
      | none => some ({ value := false }, a)
      | some p => (aCall E f p a).map fun (r, a') => ({ r with ret := false }, a')
    | .conjunction es => seqConj (aEval E f) es.toList a
    | .disjunction es => seqDisj (aEval E f) es.toList a
    | .not e => (aEval E f e a).map fun (r, a') => (if r.exit then r else { value := !r.value }, a')
    | .matchCommunities .input me => (aCSM E.cfg E.known policyFuel me).map fun b => ({ value := b }, a)
    | .matchPrefixSet ps => (E.pfx ps).map fun b => ({ value := b }, a)
    | .matchIpv4 => some ({ value := true }, a)
    | _ => none

end


/-! ## Runs of the interpreter -/

def Runs {α : Type} (x : PolicyM α) (ctx : Context) (s : State) (a : α) (s' : State) : Prop :=
  (x.run ctx).run s = .ok (a, s')

theorem runs_bind {α β : Type} {x : PolicyM α} {f : α → PolicyM β} {ctx : Context} {s s'' : State}
    {b : β} : Runs (x >>= f) ctx s b s'' ↔ ∃ a s', Runs x ctx s a s' ∧ Runs (f a) ctx s' b s'' := by
  unfold Runs
  simp only [bind, ReaderT.bind, ReaderT.run, StateT.bind, StateT.run, Except.bind]
  constructor
  · intro h
    split at h
    · cases h
    · rename_i v hv
      exact ⟨v.1, v.2, hv, h⟩
  · rintro ⟨a, s', h1, h2⟩
    rw [h1]; exact h2

theorem runs_pure {α : Type} {a b : α} {ctx : Context} {s s' : State} :
    Runs (pure a : PolicyM α) ctx s b s' ↔ b = a ∧ s' = s := by
  unfold Runs
  simp only [pure, ReaderT.pure, ReaderT.run, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
    Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

theorem runs_get {ctx : Context} {s s' a : State} : Runs (get : PolicyM State) ctx s a s' ↔ a = s ∧ s' = s := by
  unfold Runs
  simp only [get, getThe, MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ReaderT.run,
    StateT.get, StateT.run, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

theorem runs_read {ctx a : Context} {s s' : State} : Runs (read : PolicyM Context) ctx s a s' ↔ a = ctx ∧ s' = s := by
  unfold Runs
  simp only [read, readThe, MonadReaderOf.read, ReaderT.read, ReaderT.run, pure, StateT.pure, StateT.run,
    Except.pure, Except.ok.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

theorem runs_modify {f : State → State} {ctx : Context} {s s' : State} {u : PUnit} :
    Runs (modify f : PolicyM PUnit) ctx s u s' ↔ s' = f s := by
  unfold Runs
  simp only [modify, modifyGet, MonadStateOf.modifyGet, liftM, monadLift, MonadLift.monadLift,
    ReaderT.run, StateT.modifyGet, StateT.run, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨-, h⟩; exact h.symm
  · intro h; exact ⟨trivial, h.symm⟩

theorem runs_liftEval {α : Type} {x : EvalM α} {ctx : Context} {s s' : State} {a : α} :
    Runs (liftEval x) ctx s a s' ↔ x = .ok a ∧ s' = s := by
  unfold Runs liftEval
  simp only [monadLift, MonadLift.monadLift, ReaderT.run, StateT.lift, StateT.run, bind, Except.bind]
  cases x with
  | error e => simp
  | ok v =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1 ▸ rfl, h2.symm⟩
    · rintro ⟨h1, h2⟩; cases h1; exact ⟨rfl, h2.symm⟩


/-! ## Soundness -/

/-- The value of a prefix-set match on network `p`, as `eval` computes it. -/
def psVal (c : Configuration) : PrefixSetExpr → Prefix → Bool
  | .explicit space, p => space.containsPrefix p
  | .named name, p => match c.routeFilterLists.find? name with
    | some l => l.permits p
    | none => false

structure CtxOk (E : AEnv) (ctx : Context) : Prop where
  cfg : ctx.config = E.cfg
  uoa : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp
  known : Knows E.known ctx.original.communities
  pfx : ∀ ps b, E.pfx ps = some b → psVal ctx.config ps ctx.original.network = b

/-- The communities of the output, after what the abstract state says. -/
def commsOf (out0 : Route) (orig : CommunitySet) : AState → Community → Bool
  | none, x => out0.communities.contains x
  | some (inc, lits), x => (inc && orig.contains x) || lits.contains x

structure SRel (out0 : Route) (orig : CommunitySet) (a : AState) (s : State) : Prop where
  da : s.defaultAction = false
  lda : s.localDefaultAction = false
  sup : s.suppressed = none
  rfi : s.readFromIntermediate = false
  wti : s.writeToIntermediate = false
  net : s.output.network = out0.network
  nh : s.output.nextHop = out0.nextHop
  proto : s.output.protocol = out0.protocol
  admin : s.output.admin = out0.admin
  nonRouting : s.output.nonRouting = out0.nonRouting
  asPath : s.output.asPath = out0.asPath
  bgp : s.output.bgp.isSome = true
  gen : s.output.generated = out0.generated
  comms : ∀ x, s.output.communities.contains x = commsOf out0 orig a x

/-- The four parts of the soundness statement at one fuel. -/
def SoundAt (E : AEnv) (out0 : Route) (fuel : Nat) : Prop :=
  (∀ stmts a ctx s r s' res, CtxOk E ctx → SRel out0 ctx.original.communities a s →
     aAll E fuel stmts a = some res → Runs (execAll fuel stmts) ctx s r s' →
     r = res.1 ∧ SRel out0 ctx.original.communities res.2 s') ∧
  (∀ p a ctx s r s' res, CtxOk E ctx → SRel out0 ctx.original.communities a s →
     aCall E fuel p a = some res → Runs (callPolicy fuel p) ctx s r s' →
     r = res.1 ∧ SRel out0 ctx.original.communities res.2 s') ∧
  (∀ st a ctx s r s' res, CtxOk E ctx → SRel out0 ctx.original.communities a s →
     aExec E fuel st a = some res → Runs (exec fuel st) ctx s r s' →
     r = res.1 ∧ SRel out0 ctx.original.communities res.2 s') ∧
  (∀ e a ctx s r s' res, CtxOk E ctx → SRel out0 ctx.original.communities a s →
     aEval E fuel e a = some res → Runs (eval fuel e) ctx s r s' →
     r = res.1 ∧ SRel out0 ctx.original.communities res.2 s')

theorem sound_zero (E : AEnv) (out0 : Route) : SoundAt E out0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [aAll, aCall, aExec, aEval]

theorem sound_all (E : AEnv) (out0 : Route) (f : Nat) (ih : SoundAt E out0 f) :
    ∀ stmts a ctx s r s' res, CtxOk E ctx → SRel out0 ctx.original.communities a s →
     aAll E (f + 1) stmts a = some res → Runs (execAll (f + 1) stmts) ctx s r s' →
     r = res.1 ∧ SRel out0 ctx.original.communities res.2 s' := by
  intro stmts a ctx s r s' res hctx hs ha hr
  simp only [aAll] at ha
  unfold execAll at hr
  rw [← Array.forIn_toList] at hr
  revert hr ha
  generalize stmts.toList = l
  intro hr ha
  induction l generalizing a s with
  | nil =>
    simp only [List.forIn_nil, seqA, Option.some.injEq] at ha hr
    subst hr
    rw [runs_bind] at ha
    obtain ⟨v, s1, h1, h2⟩ := ha
    rw [runs_pure] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [runs_pure] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨rfl, hs⟩
  | cons st rest ihl =>
    rw [List.forIn_cons] at ha
    simp only [runs_bind] at ha
    obtain ⟨v, s1, ⟨w, s2, ⟨r1, s3, hex, hif⟩, hm⟩, hpost⟩ := ha
    simp only [seqA] at hr
    split at hr
    · rename_i r0 a0 hae
      obtain ⟨hr1, hs3⟩ := ih.2.2.1 st a ctx s r1 s3 (r0, a0) hctx hs hae hex
      simp only [] at hr1; subst hr1
      split at hif
      · rename_i hx
        rw [if_pos hx] at hr
        simp only [Option.some.injEq] at hr; subst hr
        rw [runs_pure] at hif; obtain ⟨rfl, rfl⟩ := hif
        simp only [] at hm
        rw [runs_pure] at hm; obtain ⟨rfl, rfl⟩ := hm
        simp only [] at hpost
        rw [runs_pure] at hpost; obtain ⟨rfl, rfl⟩ := hpost
        exact ⟨rfl, hs3⟩
      · rename_i hx
        rw [if_neg hx] at hr
        rw [runs_pure] at hif; obtain ⟨rfl, rfl⟩ := hif
        simp only [] at hm
        apply ihl a0 _ hs3 hr
        rw [runs_bind]; exact ⟨v, s1, hm, hpost⟩
    · cases hr


theorem sound_call (E : AEnv) (out0 : Route) (f : Nat) (ih : SoundAt E out0 f) :
    ∀ p a ctx s r s' res, CtxOk E ctx → SRel out0 ctx.original.communities a s →
     aCall E (f + 1) p a = some res → Runs (callPolicy (f + 1) p) ctx s r s' →
     r = res.1 ∧ SRel out0 ctx.original.communities res.2 s' := by
  intro p a ctx s r s' res hctx hs ha hr
  simp only [aCall] at ha
  unfold callPolicy at hr
  rw [← Array.forIn_toList] at hr
  revert hr ha
  generalize p.statements.toList = l
  intro hr ha
  induction l generalizing a s with
  | nil =>
    simp only [List.forIn_nil, seqC, Option.some.injEq] at ha hr
    subst hr
    rw [runs_bind] at ha
    obtain ⟨v, s1, h1, h⟩ := ha
    rw [runs_pure] at h1; obtain ⟨rfl, rfl⟩ := h1
    simp only [runs_bind, runs_pure, runs_get] at h
    obtain ⟨g, s2, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
    exact ⟨by simp [hs.da], hs⟩
  | cons st rest ihl =>
    rw [List.forIn_cons] at ha
    simp only [runs_bind] at ha
    obtain ⟨v, s1, ⟨w, s2, ⟨r1, s3, hex, hif⟩, hm⟩, hpost⟩ := ha
    simp only [seqC] at hr
    split at hr
    · rename_i r0 a0 hae
      obtain ⟨hr1, hs3⟩ := ih.2.2.1 st a ctx s r1 s3 (r0, a0) hctx hs hae hex
      simp only [] at hr1; subst hr1
      split at hif
      · rename_i hx
        rw [if_pos hx] at hr
        simp only [Option.some.injEq] at hr; subst hr
        rw [runs_pure] at hif; obtain ⟨rfl, rfl⟩ := hif
        simp only [] at hm
        rw [runs_pure] at hm; obtain ⟨rfl, rfl⟩ := hm
        simp only [] at hpost
        rw [runs_pure] at hpost; obtain ⟨rfl, rfl⟩ := hpost
        exact ⟨rfl, hs3⟩
      · rename_i hx
        rw [if_neg hx] at hr
        split at hif
        · rename_i hx2
          rw [if_pos hx2] at hr
          simp only [Option.some.injEq] at hr; subst hr
          rw [runs_pure] at hif; obtain ⟨rfl, rfl⟩ := hif
          simp only [] at hm
          rw [runs_pure] at hm; obtain ⟨rfl, rfl⟩ := hm
          simp only [] at hpost
          rw [runs_pure] at hpost; obtain ⟨rfl, rfl⟩ := hpost
          exact ⟨rfl, hs3⟩
        · rename_i hx2
          rw [if_neg hx2] at hr
          rw [runs_pure] at hif; obtain ⟨rfl, rfl⟩ := hif
          simp only [] at hm
          apply ihl a0 _ hs3 hr
          rw [runs_bind]; exact ⟨v, s1, hm, hpost⟩
    · cases hr


theorem sound_conj (E : AEnv) (out0 : Route) (f : Nat) (ih : SoundAt E out0 f) :
    ∀ es a ctx s r s' res, CtxOk E ctx → SRel out0 ctx.original.communities a s →
     seqConj (aEval E f) es.toList a = some res → Runs (eval (f + 1) (.conjunction es)) ctx s r s' →
     r = res.1 ∧ SRel out0 ctx.original.communities res.2 s' := by
  intro es a ctx s r s' res hctx hs ha hr
  unfold eval at hr
  simp only [] at hr
  rw [← Array.forIn_toList] at hr
  revert hr ha
  generalize es.toList = l
  intro hr ha
  induction l generalizing a s with
  | nil =>
    simp only [List.forIn_nil, seqConj, Option.some.injEq] at ha hr
    subst hr
    rw [runs_bind] at ha
    obtain ⟨v, s1, h1, h⟩ := ha
    rw [runs_pure] at h1; obtain ⟨rfl, rfl⟩ := h1
    simp only [runs_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hs⟩
  | cons st rest ihl =>
    rw [List.forIn_cons] at ha
    simp only [runs_bind] at ha
    obtain ⟨v, s1, ⟨w, s2, ⟨r1, s3, hex, hif⟩, hm⟩, hpost⟩ := ha
    simp only [seqConj] at hr
    split at hr
    · rename_i r0 a0 hae
      obtain ⟨hr1, hs3⟩ := ih.2.2.2 st a ctx s r1 s3 (r0, a0) hctx hs hae hex
      simp only [] at hr1; subst hr1
      split at hif
      · rename_i hx
        rw [if_pos hx] at hr
        simp only [Option.some.injEq] at hr; subst hr
        rw [runs_pure] at hif; obtain ⟨rfl, rfl⟩ := hif
        simp only [] at hm
        rw [runs_pure] at hm; obtain ⟨rfl, rfl⟩ := hm
        simp only [] at hpost
        rw [runs_pure] at hpost; obtain ⟨rfl, rfl⟩ := hpost
        exact ⟨rfl, hs3⟩
      · rename_i hx
        rw [if_neg hx] at hr
        split at hif
        · rename_i hx2
          rw [if_pos hx2] at hr
          simp only [Option.some.injEq] at hr; subst hr
          rw [runs_pure] at hif; obtain ⟨rfl, rfl⟩ := hif
          simp only [] at hm
          rw [runs_pure] at hm; obtain ⟨rfl, rfl⟩ := hm
          simp only [] at hpost
          rw [runs_pure] at hpost; obtain ⟨rfl, rfl⟩ := hpost
          exact ⟨rfl, hs3⟩
        · rename_i hx2
          rw [if_neg hx2] at hr
          rw [runs_pure] at hif; obtain ⟨rfl, rfl⟩ := hif
          simp only [] at hm
          apply ihl a0 _ hs3 hr
          rw [runs_bind]; exact ⟨v, s1, hm, hpost⟩
    · cases hr

theorem sound_disj (E : AEnv) (out0 : Route) (f : Nat) (ih : SoundAt E out0 f) :
    ∀ es a ctx s r s' res, CtxOk E ctx → SRel out0 ctx.original.communities a s →
     seqDisj (aEval E f) es.toList a = some res → Runs (eval (f + 1) (.disjunction es)) ctx s r s' →
     r = res.1 ∧ SRel out0 ctx.original.communities res.2 s' := by
  intro es a ctx s r s' res hctx hs ha hr
  unfold eval at hr
  simp only [] at hr
  rw [← Array.forIn_toList] at hr
  revert hr ha
  generalize es.toList = l
  intro hr ha
  induction l generalizing a s with
  | nil =>
    simp only [List.forIn_nil, seqDisj, Option.some.injEq] at ha hr
    subst hr
    rw [runs_bind] at ha
    obtain ⟨v, s1, h1, h⟩ := ha
    rw [runs_pure] at h1; obtain ⟨rfl, rfl⟩ := h1
    simp only [runs_pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hs⟩
  | cons st rest ihl =>
    rw [List.forIn_cons] at ha
    simp only [runs_bind] at ha
    obtain ⟨v, s1, ⟨w, s2, ⟨r1, s3, hex, hif⟩, hm⟩, hpost⟩ := ha
    simp only [seqDisj] at hr
    split at hr
    · rename_i r0 a0 hae
      obtain ⟨hr1, hs3⟩ := ih.2.2.2 st a ctx s r1 s3 (r0, a0) hctx hs hae hex
      simp only [] at hr1; subst hr1
      split at hif
      · rename_i hx
        rw [if_pos hx] at hr
        simp only [Option.some.injEq] at hr; subst hr
        rw [runs_pure] at hif; obtain ⟨rfl, rfl⟩ := hif
        simp only [] at hm
        rw [runs_pure] at hm; obtain ⟨rfl, rfl⟩ := hm
        simp only [] at hpost
        rw [runs_pure] at hpost; obtain ⟨rfl, rfl⟩ := hpost
        exact ⟨rfl, hs3⟩
      · rename_i hx
        rw [if_neg hx] at hr
        split at hif
        · rename_i hx2
          rw [if_pos hx2] at hr
          simp only [Option.some.injEq] at hr; subst hr
          rw [runs_pure] at hif; obtain ⟨rfl, rfl⟩ := hif
          simp only [] at hm
          rw [runs_pure] at hm; obtain ⟨rfl, rfl⟩ := hm
          simp only [] at hpost
          rw [runs_pure] at hpost; obtain ⟨rfl, rfl⟩ := hpost
          exact ⟨rfl, hs3⟩
        · rename_i hx2
          rw [if_neg hx2] at hr
          rw [runs_pure] at hif; obtain ⟨rfl, rfl⟩ := hif
          simp only [] at hm
          apply ihl a0 _ hs3 hr
          rw [runs_bind]; exact ⟨v, s1, hm, hpost⟩
    · cases hr


theorem communities_modifyBgp (r : Route) (g : BgpAttrs → BgpAttrs)
    (hg : ∀ b, (g b).communities = b.communities) : (r.modifyBgp g).communities = r.communities := by
  unfold Route.modifyBgp Route.communities
  cases r.bgp <;> simp [hg]

theorem asPath_modifyBgp (r : Route) (g : BgpAttrs → BgpAttrs)
    (hg : ∀ b, (g b).asPath = b.asPath) : (r.modifyBgp g).asPath = r.asPath := by
  unfold Route.modifyBgp Route.asPath
  cases r.bgp <;> simp [hg]

theorem srel_modifyBgp {out0 : Route} {orig : CommunitySet} {a : AState} {s : State}
    (g : BgpAttrs → BgpAttrs) (hc : ∀ b, (g b).communities = b.communities)
    (hp : ∀ b, (g b).asPath = b.asPath) (hs : SRel out0 orig a s) :
    SRel out0 orig a ({ s with
      output := s.output.modifyBgp g
      intermediate := if s.writeToIntermediate then s.intermediate.map (fun x => x.modifyBgp g)
        else s.intermediate } : State) where
  da := hs.da
  lda := hs.lda
  sup := hs.sup
  rfi := hs.rfi
  wti := hs.wti
  net := hs.net
  nh := hs.nh
  proto := hs.proto
  admin := hs.admin
  nonRouting := hs.nonRouting
  gen := hs.gen
  asPath := by simp only []; rw [asPath_modifyBgp _ _ hp]; exact hs.asPath
  bgp := by simp only [Route.modifyBgp, Option.isSome_map]; exact hs.bgp
  comms := by intro x; simp only []; rw [communities_modifyBgp _ _ hc]; exact hs.comms x

theorem srel_write {out0 : Route} {orig : CommunitySet} {a : AState} {s : State}
    (g : Route → Route) (hn : ∀ r, (g r).network = r.network) (hh : ∀ r, (g r).nextHop = r.nextHop)
    (hpr : ∀ r, (g r).protocol = r.protocol) (had : ∀ r, (g r).admin = r.admin)
    (hnr : ∀ r, (g r).nonRouting = r.nonRouting) (hb : ∀ r, (g r).bgp = r.bgp)
    (hgen : ∀ r, (g r).generated = r.generated)
    (hs : SRel out0 orig a s) :
    SRel out0 orig a ({ s with
      output := g s.output
      intermediate := if s.writeToIntermediate then s.intermediate.map g else s.intermediate } : State) where
  da := hs.da
  lda := hs.lda
  sup := hs.sup
  rfi := hs.rfi
  wti := hs.wti
  net := by simp only [hn]; exact hs.net
  nh := by simp only [hh]; exact hs.nh
  proto := by simp only [hpr]; exact hs.proto
  admin := by simp only [had]; exact hs.admin
  nonRouting := by simp only [hnr]; exact hs.nonRouting
  gen := by simp only [hgen]; exact hs.gen
  asPath := by simp only [Route.asPath, hb]; exact hs.asPath
  bgp := by simp only [hb]; exact hs.bgp
  comms := by intro x; simp only [Route.communities, hb]; exact hs.comms x

theorem srel_set {out0 : Route} {orig : CommunitySet} {a : AState} {s : State} (hs : SRel out0 orig a s)
    (s' : State) (h1 : s'.output = s.output) (h2 : s'.defaultAction = s.defaultAction)
    (h3 : s'.localDefaultAction = s.localDefaultAction) (h4 : s'.suppressed = s.suppressed)
    (h5 : s'.readFromIntermediate = s.readFromIntermediate)
    (h6 : s'.writeToIntermediate = s.writeToIntermediate) : SRel out0 orig a s' where
  da := h2 ▸ hs.da
  lda := h3 ▸ hs.lda
  sup := h4 ▸ hs.sup
  rfi := h5 ▸ hs.rfi
  wti := h6 ▸ hs.wti
  net := h1 ▸ hs.net
  nh := h1 ▸ hs.nh
  proto := h1 ▸ hs.proto
  admin := h1 ▸ hs.admin
  nonRouting := h1 ▸ hs.nonRouting
  gen := h1 ▸ hs.gen
  asPath := h1 ▸ hs.asPath
  bgp := h1 ▸ hs.bgp
  comms := h1 ▸ hs.comms

theorem srel_setComms {out0 : Route} {orig : CommunitySet} {a : AState} {s : State}
    (cs : CommunitySet) (inc : Bool) (lits : Array Community)
    (hcs : ∀ x, cs.contains x = ((inc && orig.contains x) || lits.contains x))
    (hs : SRel out0 orig a s) (s' : State)
    (h1 : s'.output = s.output.modifyBgp (fun b => { b with communities := cs }))
    (h2 : s'.defaultAction = s.defaultAction)
    (h3 : s'.localDefaultAction = s.localDefaultAction) (h4 : s'.suppressed = s.suppressed)
    (h5 : s'.readFromIntermediate = s.readFromIntermediate)
    (h6 : s'.writeToIntermediate = s.writeToIntermediate) :
    SRel out0 orig (some (inc, lits)) s' where
  da := h2 ▸ hs.da
  lda := h3 ▸ hs.lda
  sup := h4 ▸ hs.sup
  rfi := h5 ▸ hs.rfi
  wti := h6 ▸ hs.wti
  net := h1 ▸ hs.net
  nh := h1 ▸ hs.nh
  proto := h1 ▸ hs.proto
  admin := h1 ▸ hs.admin
  nonRouting := h1 ▸ hs.nonRouting
  gen := h1 ▸ hs.gen
  asPath := by
    rw [h1]; rw [asPath_modifyBgp _ (fun b => { b with communities := cs }) (fun _ => rfl)]
    exact hs.asPath
  bgp := by rw [h1]; simp only [Route.modifyBgp, Option.isSome_map]; exact hs.bgp
  comms := by
    intro x
    have hb := hs.bgp
    rw [h1]
    simp only [Route.modifyBgp, Route.communities, commsOf]
    cases h : s.output.bgp with
    | none => rw [h] at hb; cases hb
    | some b => simp [hcs]

theorem sound_exec (E : AEnv) (out0 : Route) (f : Nat) (ih : SoundAt E out0 f) :
    ∀ st a ctx s r s' res, CtxOk E ctx → SRel out0 ctx.original.communities a s →
     aExec E (f + 1) st a = some res → Runs (exec (f + 1) st) ctx s r s' →
     r = res.1 ∧ SRel out0 ctx.original.communities res.2 s' := by
  intro st a ctx s r s' res hctx hs ha hr
  cases st with
  | static t =>
    simp only [aExec, Option.map_eq_some_iff] at ha
    obtain ⟨r0, hr0, rfl⟩ := ha
    unfold exec at hr
    cases t <;> simp [aStatic] at hr0 <;> subst hr0 <;>
      simp only [staticStatement, runs_bind, runs_pure, runs_get] at hr <;>
      first
      | (obtain ⟨rfl, rfl⟩ := hr; exact ⟨rfl, hs⟩)
      | (obtain ⟨x, y, ⟨rfl, rfl⟩, rfl, rfl⟩ := hr; exact ⟨by simp [hs.da, hs.lda], hs⟩)
  | setLocalPreference e =>
    simp only [aExec] at ha
    split at ha
    · rename_i hl
      simp only [Option.some.injEq] at ha; subst ha
      cases e <;> simp [literalLong] at hl
      unfold exec at hr
      simp only [evalLong, writeBgp, write, runs_bind, runs_pure, runs_read, runs_modify, hctx.kind] at hr
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨_, _, ⟨rfl, rfl⟩, h⟩, rfl, rfl⟩ := hr
      simp only [hctx.kind, OutputKind.hasBgpAttributes, ite_true, runs_modify] at h
      subst h
      exact ⟨rfl, srel_modifyBgp _ (fun _ => rfl) (fun _ => rfl) hs⟩
    · cases ha
  | setMetric e =>
    simp only [aExec] at ha
    split at ha
    · rename_i hl
      simp only [Option.some.injEq] at ha; subst ha
      cases e <;> simp [literalLong] at hl
      unfold exec at hr
      simp only [evalLong, write, runs_bind, runs_pure, runs_modify] at hr
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, h, rfl, rfl⟩ := hr
      subst h
      exact ⟨rfl, srel_write (fun r : Route => { r with metric := _ }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hs⟩
    · cases ha
  | setWeight w =>
    simp only [aExec, Option.some.injEq] at ha; subst ha
    unfold exec at hr
    simp only [writeBgp, write, runs_bind, runs_pure, runs_read, runs_modify] at hr
    obtain ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, h⟩, rfl, rfl⟩ := hr
    simp only [hctx.kind, OutputKind.hasBgpAttributes, ite_true, runs_modify] at h
    subst h
    exact ⟨rfl, srel_modifyBgp _ (fun _ => rfl) (fun _ => rfl) hs⟩
  | setOrigin o =>
    simp only [aExec, Option.some.injEq] at ha; subst ha
    unfold exec at hr
    simp only [writeBgp, write, runs_bind, runs_pure, runs_read, runs_modify] at hr
    obtain ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, h⟩, rfl, rfl⟩ := hr
    simp only [hctx.kind, OutputKind.hasBgpAttributes, ite_true, runs_modify] at h
    subst h
    exact ⟨rfl, srel_modifyBgp _ (fun _ => rfl) (fun _ => rfl) hs⟩
  | comment =>
    simp only [aExec, Option.some.injEq] at ha; subst ha
    unfold exec at hr
    simp only [runs_pure] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, hs⟩
  | setDefaultPolicy n =>
    simp only [aExec, Option.some.injEq] at ha; subst ha
    unfold exec at hr
    simp only [runs_bind, runs_pure, runs_modify] at hr
    obtain ⟨_, _, rfl, rfl, rfl⟩ := hr
    exact ⟨rfl, srel_set hs _ rfl rfl rfl rfl rfl rfl⟩
  | setCommunities e =>
    simp only [aExec, Option.map_eq_some_iff] at ha
    obtain ⟨⟨inc, lits⟩, hx, rfl⟩ := ha
    unfold exec at hr
    simp only [communityContext, readCommunities, writeBgp, write, runs_bind, runs_pure, runs_read,
      runs_get, runs_modify, runs_liftEval, hctx.kind, hctx.uoa, exists_eq_left, exists_and_left,
      and_assoc, OutputKind.hasBgpAttributes, ite_true, Bool.false_and, hs.rfi, Bool.false_eq_true,
      ite_false] at hr
    obtain ⟨cs, hev, rfl, _, rfl⟩ := hr
    obtain ⟨R, hR, hRx⟩ := aCS_sound E.cfg { config := ctx.config, input := ctx.original.communities }
      hctx.cfg policyFuel e inc lits hx
    rw [hR] at hev; cases hev
    exact ⟨rfl, srel_setComms (orig := ctx.original.communities) _ inc lits hRx hs _ rfl rfl rfl rfl (by simp [hs.rfi]) rfl⟩
  | call name =>
    simp only [aExec] at ha
    unfold exec at hr
    simp only [lookupPolicy, runs_bind, runs_read, runs_pure, runs_get, runs_modify, exists_eq_left,
      exists_and_left, and_assoc, hctx.cfg] at hr
    split at ha
    · rename_i hfind
      simp only [Option.some.injEq] at ha; subst ha
      rw [hfind] at hr
      simp only [runs_bind, runs_pure, runs_modify, exists_eq_left, exists_and_left, and_assoc] at hr
      obtain ⟨rfl, _, rfl⟩ := hr
      exact ⟨rfl, srel_set hs _ rfl rfl rfl rfl rfl rfl⟩
    · rename_i p hfind
      rw [hfind] at hr
      simp only [runs_bind, runs_pure, runs_modify, runs_get, exists_eq_left, exists_and_left, and_assoc] at hr
      obtain ⟨old, r1, s1, hrun, rfl, _, rfl⟩ := hr
      obtain ⟨⟨r0, a0⟩, hac, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨hr1, hs1⟩ := ih.2.1 p a ctx _ r1 s1 (r0, a0) hctx
        (srel_set hs { s with callStatementContext := true } rfl rfl rfl rfl rfl rfl) hac hrun
      simp only [] at hr1; subst hr1
      exact ⟨rfl, srel_set hs1 _ rfl rfl rfl rfl rfl rfl⟩
  | traceable inner =>
    simp only [aExec] at ha
    unfold exec at hr
    simp only [runs_bind] at hr
    obtain ⟨v, s1, hrun, hm⟩ := hr
    split at ha
    · rename_i r0 a2 hal
      simp only [Option.some.injEq] at ha; subst ha
      obtain ⟨rfl, hs1⟩ := ih.1 inner a ctx s v s1 (some r0, a2) hctx hs hal hrun
      simp only [runs_pure] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨rfl, hs1⟩
    · rename_i a2 hal
      simp only [Option.some.injEq] at ha; subst ha
      obtain ⟨rfl, hs1⟩ := ih.1 inner a ctx s v s1 (none, a2) hctx hs hal hrun
      simp only [runs_pure] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨rfl, hs1⟩
    · cases ha
  | ifThen g ts fs =>
    simp only [aExec, Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
    obtain ⟨⟨gr, a1⟩, hg, ha⟩ := ha
    unfold exec at hr
    simp only [runs_bind] at hr
    obtain ⟨g1, s1, hgr, hr⟩ := hr
    obtain ⟨rfl, hs1⟩ := ih.2.2.2 g a ctx s g1 s1 (gr, a1) hctx hs hg hgr
    simp only [] at ha hr
    split at ha
    · rename_i hx
      simp only [Option.some.injEq] at ha; subst ha
      simp only [hx, ite_true, runs_pure] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨rfl, hs1⟩
    · rename_i hx
      simp only [hx, Bool.false_eq_true, ite_false, runs_bind] at hr
      obtain ⟨v, s2, hrun, hm⟩ := hr
      split at ha
      · rename_i r0 a2 hal
        simp only [Option.some.injEq] at ha; subst ha
        obtain ⟨rfl, hs2⟩ := ih.1 _ a1 ctx s1 v s2 (some r0, a2) hctx hs1 hal hrun
        simp only [runs_pure] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨rfl, hs2⟩
      · rename_i a2 hal
        simp only [Option.some.injEq] at ha; subst ha
        obtain ⟨rfl, hs2⟩ := ih.1 _ a1 ctx s1 v s2 (none, a2) hctx hs1 hal hrun
        simp only [runs_pure] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨rfl, hs2⟩
      · cases ha
  | _ => simp [aExec] at ha


theorem sound_eval (E : AEnv) (out0 : Route) (f : Nat) (ih : SoundAt E out0 f) :
    ∀ e a ctx s r s' res, CtxOk E ctx → SRel out0 ctx.original.communities a s →
     aEval E (f + 1) e a = some res → Runs (eval (f + 1) e) ctx s r s' →
     r = res.1 ∧ SRel out0 ctx.original.communities res.2 s' := by
  intro e a ctx s r s' res hctx hs ha hr
  cases e with
  | static t =>
    cases t <;> simp only [aEval, Option.some.injEq, reduceCtorEq] at ha <;> subst ha <;>
      unfold eval at hr <;> simp only [runs_bind, runs_get, runs_pure, exists_eq_left, exists_and_left,
        and_assoc] at hr <;> obtain ⟨rfl, rfl⟩ := hr <;> exact ⟨rfl, hs⟩
  | call name =>
    simp only [aEval] at ha
    unfold eval at hr
    simp only [lookupPolicy, runs_bind, runs_read, runs_pure, runs_get, runs_modify, exists_eq_left,
      exists_and_left, and_assoc, hctx.cfg] at hr
    split at ha
    · rename_i hfind
      simp only [Option.some.injEq] at ha; subst ha
      rw [hfind] at hr
      simp only [runs_bind, runs_pure, runs_modify, exists_eq_left, exists_and_left, and_assoc] at hr
      obtain ⟨rfl, _, rfl⟩ := hr
      exact ⟨rfl, srel_set hs _ rfl rfl rfl rfl rfl rfl⟩
    · rename_i p hfind
      rw [hfind] at hr
      simp only [runs_bind, runs_pure, runs_modify, runs_get, exists_eq_left, exists_and_left, and_assoc] at hr
      obtain ⟨old, r1, s1, hrun, rfl, _, rfl⟩ := hr
      obtain ⟨⟨r0, a0⟩, hac, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨hr1, hs1⟩ := ih.2.1 p a ctx _ r1 s1 (r0, a0) hctx
        (srel_set hs { s with callExprContext := true } rfl rfl rfl rfl rfl rfl) hac hrun
      simp only [] at hr1; subst hr1
      exact ⟨rfl, srel_set hs1 _ rfl rfl (by simp [hs1.lda, hs.lda]) rfl rfl rfl⟩
  | conjunction es =>
    simp only [aEval] at ha
    exact sound_conj E out0 f ih es a ctx s r s' res hctx hs ha hr
  | disjunction es =>
    simp only [aEval] at ha
    exact sound_disj E out0 f ih es a ctx s r s' res hctx hs ha hr
  | not e =>
    simp only [aEval] at ha
    obtain ⟨⟨r0, a0⟩, hae, rfl⟩ := Option.map_eq_some_iff.mp ha
    unfold eval at hr
    simp only [runs_bind] at hr
    obtain ⟨r1, s1, hrun, hm⟩ := hr
    obtain ⟨rfl, hs1⟩ := ih.2.2.2 e a ctx s r1 s1 (r0, a0) hctx hs hae hrun
    simp only [runs_pure] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨rfl, hs1⟩
  | matchCommunities se me =>
    cases se with
    | input =>
      simp only [aEval] at ha
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ha
      unfold eval at hr
      simp only [communityContext, readCommunities, runs_bind, runs_pure, runs_read,
        runs_get, runs_liftEval, hctx.kind, hctx.uoa, exists_eq_left, exists_and_left,
        and_assoc, OutputKind.hasBgpAttributes, ite_true, Bool.false_and, hs.rfi, Bool.false_eq_true,
        ite_false] at hr
      obtain ⟨set, hset, v, hv, rfl, rfl⟩ := hr
      simp only [CommunitySetExpr.eval, policyFuel, pure, Except.pure, Except.ok.injEq] at hset
      subst hset
      have := aCSM_sound E.cfg E.known { config := ctx.config, input := ctx.original.communities } hctx.cfg
        ctx.original.communities hctx.known policyFuel me b hb
      rw [this] at hv; cases hv
      exact ⟨rfl, hs⟩
    | _ => simp [aEval] at ha
  | matchPrefixSet ps =>
    simp only [aEval] at ha
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ha
    have hv := hctx.pfx ps b hb
    unfold eval at hr
    cases ps with
    | explicit space =>
      simp only [runs_bind, runs_read, runs_pure, exists_eq_left, exists_and_left, and_assoc] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [psVal] at hv
      exact ⟨by simp [hv], hs⟩
    | named n =>
      simp only [runs_bind, runs_read, runs_pure, exists_eq_left, exists_and_left, and_assoc] at hr
      simp only [psVal] at hv
      split at hr
      · rename_i l hl
        rw [hl] at hv
        simp only [runs_pure] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨by simp [hv], hs⟩
      · rename_i hl
        rw [hl] at hv
        simp only [runs_bind, runs_pure, runs_modify, exists_eq_left, exists_and_left, and_assoc] at hr
        obtain ⟨rfl, _, rfl⟩ := hr
        exact ⟨by simp [← hv], srel_set hs _ rfl rfl rfl rfl rfl rfl⟩
  | matchIpv4 =>
    simp only [aEval, Option.some.injEq] at ha; subst ha
    unfold eval at hr
    simp only [runs_pure] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, hs⟩
  | _ => simp [aEval] at ha


theorem abs_sound (E : AEnv) (out0 : Route) : ∀ fuel, SoundAt E out0 fuel := by
  intro fuel
  induction fuel with
  | zero => exact sound_zero E out0
  | succ f ih =>
    exact ⟨sound_all E out0 f ih, sound_call E out0 f ih, sound_exec E out0 f ih, sound_eval E out0 f ih⟩

/-- What a policy run gives, when the abstract run succeeds. -/
structure Outcome' (out0 : Route) (orig : CommunitySet) (a : AState) (o : Outcome) (v : Bool) : Prop where
  acc : o.accepted = v
  net : o.output.network = out0.network
  nh : o.output.nextHop = out0.nextHop
  proto : o.output.protocol = out0.protocol
  admin : o.output.admin = out0.admin
  nonRouting : o.output.nonRouting = out0.nonRouting
  asPath : o.output.asPath = out0.asPath
  bgp : o.output.bgp.isSome = true
  gen : o.output.generated = out0.generated
  comms : ∀ x, o.output.communities.contains x = commsOf out0 orig a x

theorem process_abs {E : AEnv} {ctx : Context} {pol : RoutingPolicy} {out0 : Route} {o : Outcome}
    {r : Result} {a : AState} (h : Policy.process ctx pol out0 = .ok o) (hctx : CtxOk E ctx)
    (hb : out0.bgp.isSome = true) (ha : aCall E policyFuel pol none = some (r, a)) :
    Outcome' out0 ctx.original.communities a o r.value := by
  unfold Policy.process at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hs0 : SRel out0 ctx.original.communities none ({ output := out0 } : State) :=
      { da := rfl, lda := rfl, sup := rfl, rfi := rfl, wti := rfl, net := rfl, nh := rfl, proto := rfl
        admin := rfl, nonRouting := rfl, asPath := rfl, bgp := hb, gen := rfl, comms := fun _ => rfl }
    obtain ⟨h1, h2⟩ := (abs_sound E out0 policyFuel).2.1 pol none ctx _ v.1 v.2 (r, a) hctx hs0 ha hv
    simp only [] at h1
    subst h1
    exact { acc := by simp [h2.sup], net := h2.net, nh := h2.nh, proto := h2.proto, admin := h2.admin
            nonRouting := h2.nonRouting, asPath := h2.asPath, bgp := h2.bgp, gen := h2.gen, comms := h2.comms }

end FatTreeProof
