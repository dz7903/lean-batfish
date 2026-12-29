import LeanBatfish

/-! # A tiny route-map language and how the policy interpreter runs it -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Policy

macro "mono_simp" : tactic => `(tactic| simp only [bind, ReaderT.bind, StateT.bind, Except.bind,
  pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, liftM, monadLift,
  MonadLift.monadLift, ReaderT.read, StateT.get, read, readThe, MonadReaderOf.read,
  MonadReader.read])

/-- The contexts of Cisco neighbor policies. -/
def mkCtx (c : Configuration) (r : Route) (d : Direction) (ss : Option Session) : Context :=
  { config := c, original := r, direction := d, useOutputAttributes := false, session := ss,
    outputKind := .bgp }

theorem callPolicy_one (f : Nat) (n : String) (s : Statement) (ctx : Context) (st : State) :
    callPolicy (f+1) ⟨n, #[s]⟩ ctx st = (match exec f s ctx st with
      | .ok (r, st') => if r.exit then .ok (r, st') else if r.ret then .ok ({ r with ret := false }, st')
          else .ok ({ fallThrough := true, value := st'.defaultAction }, st')
      | .error e => .error e) := by
  simp only [callPolicy, List.forIn_toArray, List.forIn_cons, List.forIn_nil]
  mono_simp
  cases h : exec f s ctx st with
  | error e => rfl
  | ok v =>
    obtain ⟨r, st'⟩ := v
    cases hx : r.exit <;> cases hr : r.ret <;> simp [hx, hr] <;> rfl

theorem execAll_cons (f : Nat) (s : Statement) (ss : List Statement) (ctx : Context) (st : State) :
    execAll (f+1) (s :: ss).toArray ctx st = (match exec f s ctx st with
      | .ok (r, st') => if r.exit || r.ret then .ok (some r, st') else execAll (f+1) ss.toArray ctx st'
      | .error e => .error e) := by
  simp only [execAll, List.forIn_toArray, List.forIn_cons]
  mono_simp
  cases h : exec f s ctx st with
  | error e => rfl
  | ok v =>
    obtain ⟨r, st'⟩ := v
    cases hx : r.exit <;> cases hr : r.ret <;> simp [hx, hr] <;> rfl

theorem execAll_nil (f : Nat) (ctx : Context) (st : State) :
    execAll (f+1) (#[] : Array Statement) ctx st = .ok (none, st) := rfl

theorem exec_traceable (f : Nat) (inner : Array Statement) (ctx : Context) (st : State) :
    exec (f+1) (.traceable inner) ctx st = (match execAll f inner ctx st with
      | .ok (some r, st') => .ok (r, st')
      | .ok (none, st') => .ok ({ fallThrough := true }, st')
      | .error e => .error e) := by
  simp only [exec]
  mono_simp
  cases execAll f inner ctx st with
  | error e => rfl
  | ok v => obtain ⟨o, st'⟩ := v; cases o <;> rfl

theorem exec_ifThen (f : Nat) (g : BooleanExpr) (ts fs : Array Statement) (ctx : Context)
    (st : State) :
    exec (f+1) (.ifThen g ts fs) ctx st = (match eval f g ctx st with
      | .ok (gr, st') => if gr.exit then .ok (gr, st') else
          (match execAll f (if gr.value then ts else fs) ctx st' with
            | .ok (some r, st'') => .ok (r, st'')
            | .ok (none, st'') => .ok ({ fallThrough := true }, st'')
            | .error e => .error e)
      | .error e => .error e) := by
  simp only [exec]
  mono_simp
  cases h : eval f g ctx st with
  | error e => rfl
  | ok v =>
    obtain ⟨gr, st'⟩ := v
    cases hx : gr.exit
    · simp only [hx, Bool.false_eq_true, ite_false]
      mono_simp
      cases h2 : execAll f (if gr.value then ts else fs) ctx st' with
      | error e => simp [h2]
      | ok w => obtain ⟨o, st''⟩ := w; cases o <;> simp [h2] <;> rfl
    · simp [hx]; rfl


/-- What `write f` does to the state. -/
def wr (f : Route → Route) (st : State) : State :=
  { st with output := f st.output
            intermediate := if st.writeToIntermediate then st.intermediate.map f else st.intermediate }

/-- The communities `setCommunities (union [input, literal cs])` writes. -/
def unionComms (r : Route) (cs : Array Community) : CommunitySet :=
  .ofArray (#[r.communities, CommunitySet.ofArray cs].foldl (· ++ ·.toArray) #[])

inductive SetSt
  | lp (n : Int)
  | metric (n : Int)
  | comm (cs : Array Community)

def SetSt.toStmt : SetSt → Statement
  | .lp n => .setLocalPreference (.literal n)
  | .metric n => .setMetric (.literal n)
  | .comm cs => .setCommunities (.union #[.input, .literal cs])

/-- The change a set statement makes to the output, for original route `r`. -/
def SetSt.apply (r : Route) : SetSt → Route → Route
  | .lp n => (·.modifyBgp ({ · with localPreference := toU32 n }))
  | .metric n => ({ · with metric := (n : Int).toNat })
  | .comm cs => (·.modifyBgp ({ · with communities := unionComms r cs }))

theorem eval_union (ctx : CommunityContext) (cs : Array Community) :
    CommunitySetExpr.eval ctx policyFuel (.union #[.input, .literal cs]) =
      .ok (.ofArray (#[ctx.input, CommunitySet.ofArray cs].foldl (· ++ ·.toArray) #[])) := by
  rw [policyFuel, CommunitySetExpr.eval]
  simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil]
  rw [CommunitySetExpr.eval, CommunitySetExpr.eval]
  rfl

theorem exec_set (f : Nat) (s : SetSt) (c : Configuration) (r : Route) (d : Direction)
    (ss : Option Session) (st : State) (hrd : st.readFromIntermediate = false) :
    exec (f+1) s.toStmt (mkCtx c r d ss) st = .ok ({}, wr (s.apply r) st) := by
  cases s with
  | lp n => rfl
  | metric n => rfl
  | comm cs =>
    cases st
    simp only at hrd
    subst hrd
    simp only [SetSt.toStmt, exec, eval_union]
    rfl


inductive Guard
  | asPath (n : String)
  | comm (n : String)
  | pfx (n : String)

def Guard.toExpr : Guard → BooleanExpr
  | .asPath n => .legacyMatchAsPath n
  | .comm n => .matchCommunities .input (.reference n)
  | .pfx n => .matchPrefixSet (.named n)

/-- Guard `g` evaluates to `b` on the original route `r`. -/
def Guard.Val (c : Configuration) (r : Route) (b : Bool) : Guard → Prop
  | .asPath n => ∃ l, c.asPathAccessLists.find? n = some l ∧ l.permits r.asPath = .ok b
  | .comm n => ∃ e, c.communitySetMatchExprs.find? n = some e ∧
      CommunitySetMatchExpr.eval ⟨c, r.communities⟩ 255 e r.communities = .ok b
  | .pfx n => ∃ l, c.routeFilterLists.find? n = some l ∧ l.permits r.network = b

theorem eval_guard (f : Nat) (g : Guard) (c : Configuration) (r : Route) (d : Direction)
    (ss : Option Session) (st : State) (hrd : st.readFromIntermediate = false) (b : Bool)
    (hv : g.Val c r b) : eval (f+1) g.toExpr (mkCtx c r d ss) st = .ok ({ value := b }, st) := by
  cases st
  simp only at hrd
  subst hrd
  cases g with
  | asPath n =>
    obtain ⟨l, hl, hp⟩ := hv
    simp only [Guard.toExpr, eval]
    mono_simp
    simp only [mkCtx, hl, Bool.false_eq_true, ite_false]
    mono_simp
    simp only [Bool.false_eq_true, ↓reduceIte]
    mono_simp
    simp only [ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, StateT.lift, liftEval,
      monadLift, MonadLift.monadLift, hp]
    rfl
  | comm n =>
    obtain ⟨e, he, hb⟩ := hv
    simp only [Guard.toExpr, eval]
    mono_simp
    simp only [communityContext, readCommunities, mkCtx]
    mono_simp
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, liftEval]
    simp only [ReaderT.bind, StateT.bind, StateT.get, ReaderT.pure, StateT.pure, Except.bind,
      Except.pure, Bool.false_eq_true, ↓reduceIte, monadLift, MonadLift.monadLift, StateT.lift,
      liftEval, ReaderT.read]
    have h1 : CommunitySetExpr.eval { config := c, input := r.communities } policyFuel
        CommunitySetExpr.input = .ok r.communities := by rw [policyFuel, CommunitySetExpr.eval]; rfl
    have h2 : CommunitySetMatchExpr.eval { config := c, input := r.communities } policyFuel
        (.reference n) r.communities = .ok b := by
      rw [policyFuel, CommunitySetMatchExpr.eval]; simp only [he]; exact hb
    mono_simp
    split
    · rename_i hx; simp [pure, StateT.get, ReaderT.pure, StateT.pure, Except.pure] at hx
    · rename_i v hv
      simp only [pure, StateT.get, ReaderT.pure, StateT.pure, Except.pure, Bool.false_eq_true,
        ↓reduceIte, Except.ok.injEq] at hv
      subst hv
      simp only [h1, h2]
  | pfx n =>
    obtain ⟨l, hl, hp⟩ := hv
    simp only [Guard.toExpr, eval]
    mono_simp
    simp only [mkCtx, hl, hp]
    rfl


theorem exec_static (f : Nat) (t : StaticStatementType) (ctx : Context) (st : State) :
    exec (f+1) (.static t) ctx st = staticStatement t ctx st := rfl

/-- The statements of a permit clause: the sets, then `returnTrue`. -/
def body (sets : List SetSt) : List Statement := sets.map SetSt.toStmt ++ [.static .returnTrue]

def applyAll (r : Route) : List SetSt → State → State
  | [], st => st
  | s :: ss, st => applyAll r ss (wr (s.apply r) st)

theorem wr_rd (f : Route → Route) (st : State) : (wr f st).readFromIntermediate = st.readFromIntermediate := rfl
theorem wr_lda (f : Route → Route) (st : State) : (wr f st).localDefaultAction = st.localDefaultAction := rfl

theorem execAll_body (f : Nat) (sets : List SetSt) (c : Configuration) (r : Route) (d : Direction)
    (ss : Option Session) (st : State) (hrd : st.readFromIntermediate = false) :
    execAll (f+2) (body sets).toArray (mkCtx c r d ss) st =
      .ok (some { ret := true, value := true }, applyAll r sets st) := by
  induction sets generalizing st with
  | nil => rfl
  | cons s sets ih =>
    simp only [body, List.map_cons, List.cons_append]
    rw [execAll_cons, exec_set _ _ _ _ _ _ _ hrd]
    simp only [Bool.or_false, Bool.false_eq_true, ite_false]
    exact ih _ (by rw [wr_rd]; exact hrd)

inductive RM
  | permit (sets : List SetSt)
  | deny (g : Guard) (rest : RM)
  | permitIf (g : Guard) (sets : List SetSt)

def RM.stmt : RM → Statement
  | .permit sets => .traceable (body sets).toArray
  | .deny g rest => .ifThen g.toExpr #[.traceable #[.static .returnFalse]] #[rest.stmt]
  | .permitIf g sets =>
    .ifThen g.toExpr #[.traceable (body sets).toArray] #[.static .returnLocalDefaultAction]

def RM.depth : RM → Nat
  | .permit _ => 0
  | .deny _ rest => rest.depth + 1
  | .permitIf _ _ => 0

/-- The route map accepts the route with these sets (`some`), or refuses it (`none`). -/
def RM.Run (c : Configuration) (r : Route) : RM → Option (List SetSt) → Prop
  | .permit sets, o => o = some sets
  | .deny g rest, o => (g.Val c r true ∧ o = none) ∨ (g.Val c r false ∧ rest.Run c r o)
  | .permitIf g sets, o => (g.Val c r true ∧ o = some sets) ∨ (g.Val c r false ∧ o = none)

def outState (r : Route) (st : State) : Option (List SetSt) → State
  | some sets => applyAll r sets st
  | none => st

theorem exec_rm (rm : RM) (c : Configuration) (r : Route) (d : Direction) (ss : Option Session)
    (o : Option (List SetSt)) (h : rm.Run c r o) (f : Nat) (st : State)
    (hrd : st.readFromIntermediate = false) (hlda : st.localDefaultAction = false) :
    exec (f + 2 * rm.depth + 5) rm.stmt (mkCtx c r d ss) st =
      .ok ({ ret := true, value := o.isSome }, outState r st o) := by
  induction rm generalizing f o with
  | permit sets =>
    simp only [RM.Run] at h; subst h
    show exec (f + 4 + 1) _ _ _ = _
    rw [RM.stmt, exec_traceable]
    rw [show f + 4 = (f + 2) + 2 from rfl, execAll_body _ _ _ _ _ _ _ hrd]
    rfl
  | deny g rest ih =>
    simp only [RM.depth]
    show exec ((f + 2 * rest.depth + 5 + 1) + 1) _ _ _ = _
    rw [RM.stmt, exec_ifThen]
    rcases h with ⟨hv, rfl⟩ | ⟨hv, hrest⟩
    · rw [eval_guard _ _ _ _ _ _ _ hrd _ hv]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rfl
    · rw [eval_guard _ _ _ _ _ _ _ hrd _ hv]
      simp only [Bool.false_eq_true, ite_false]
      rw [show f + 2 * rest.depth + 5 + 1 = (f + 2 * rest.depth + 5) + 1 from rfl]
      rw [show (#[rest.stmt] : Array Statement) = [rest.stmt].toArray from rfl, execAll_cons,
        ih _ hrest]
      rfl
  | permitIf g sets =>
    show exec ((f + 3) + 1 + 1) _ _ _ = _
    rw [RM.stmt, exec_ifThen]
    rcases h with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
    · rw [eval_guard _ _ _ _ _ _ _ hrd _ hv]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [show (#[.traceable (body sets).toArray] : Array Statement) =
        [.traceable (body sets).toArray].toArray from rfl, execAll_cons, exec_traceable,
        show f + 3 = (f + 1) + 2 from rfl, execAll_body _ _ _ _ _ _ _ hrd]
      rfl
    · rw [eval_guard _ _ _ _ _ _ _ hrd _ hv]
      simp only [Bool.false_eq_true, ite_false]
      rw [show (#[.static .returnLocalDefaultAction] : Array Statement) =
        [.static .returnLocalDefaultAction].toArray from rfl, execAll_cons, exec_static]
      simp only [staticStatement]
      mono_simp
      simp only [hlda]
      rfl


theorem applyAll_suppressed (r : Route) (sets : List SetSt) (st : State) :
    (applyAll r sets st).suppressed = st.suppressed := by
  induction sets generalizing st with
  | nil => rfl
  | cons s ss ih => exact ih _

theorem outState_suppressed (r : Route) (st : State) (o : Option (List SetSt)) :
    (outState r st o).suppressed = st.suppressed := by
  cases o
  · rfl
  · exact applyAll_suppressed _ _ _

theorem applyAll_flags (r : Route) (sets : List SetSt) (st : State) :
    (applyAll r sets st).readFromIntermediate = st.readFromIntermediate ∧
    (applyAll r sets st).localDefaultAction = st.localDefaultAction ∧
    (applyAll r sets st).callExprContext = st.callExprContext ∧
    (applyAll r sets st).defaultAction = st.defaultAction := by
  induction sets generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons s ss ih => exact ih _

theorem process_rm (rm : RM) (c : Configuration) (r : Route) (d : Direction)
    (ss : Option Session) (o : Option (List SetSt)) (h : rm.Run c r o) (n : String)
    (out : Route) (hd : rm.depth ≤ 100) :
    Policy.process (mkCtx c r d ss) ⟨n, #[rm.stmt]⟩ out =
      .ok ⟨o.isSome, (outState r { output := out } o).output⟩ := by
  unfold Policy.process
  have : policyFuel = (250 - 2 * rm.depth + 2 * rm.depth + 5) + 1 := by
    rw [policyFuel]; omega
  rw [this]
  simp only [StateT.run, ReaderT.run]
  rw [callPolicy_one, exec_rm rm c r d ss o h _ _ rfl rfl]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  simp only [bind, Except.bind, pure, Except.pure, outState_suppressed]
  cases o <;> rfl

theorem policyContext_eq (c : Configuration) (s : Bgp.Session) (dir : Direction) (r : Route)
    (h : useOutputAttributesFor c = false) :
    Bgp.policyContext c s dir r = mkCtx c r dir (some s.forPolicy) := by
  simp [Bgp.policyContext, mkCtx, h]


theorem eval_call (f : Nat) (name : String) (p : RoutingPolicy) (c : Configuration) (r : Route)
    (d : Direction) (ss : Option Session) (st : State)
    (hp : c.routingPolicies.find? name = some p) :
    eval (f+1) (.call name) (mkCtx c r d ss) st =
      (match callPolicy f p (mkCtx c r d ss) { st with callExprContext := true } with
        | .ok (res, st2) => .ok ({ res with ret := false },
            { st2 with callExprContext := st.callExprContext,
                       localDefaultAction := st.localDefaultAction })
        | .error e => .error e) := by
  simp only [eval]
  mono_simp
  simp only [lookupPolicy, mkCtx]
  mono_simp
  simp only [hp]
  mono_simp
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  mono_simp
  simp only [StateT.modifyGet, pure, Except.pure]
  rcases h : callPolicy f p (mkCtx c r d ss) { st with callExprContext := true } with e | ⟨res, st2⟩
    <;> (try simp only [mkCtx] at h) <;> (try simp only [h]) <;> (try rfl)

theorem eval_conj2 (f : Nat) (a b : BooleanExpr) (ctx : Context) (st : State) :
    eval (f+1) (.conjunction #[a, b]) ctx st =
      (match eval f a ctx st with
        | .ok (ra, s1) => if ra.exit then .ok (ra, s1) else if !ra.value then .ok ({ ra with ret := false }, s1)
          else (match eval f b ctx s1 with
            | .ok (rb, s2) => if rb.exit then .ok (rb, s2)
                else if !rb.value then .ok ({ rb with ret := false }, s2) else .ok ({ value := true }, s2)
            | .error e => .error e)
        | .error e => .error e) := by
  simp only [eval, List.forIn_toArray, List.forIn_cons, List.forIn_nil]
  mono_simp
  cases h : eval f a ctx st with
  | error e => rfl
  | ok v =>
    obtain ⟨ra, s1⟩ := v
    cases hx : ra.exit <;> cases hv : ra.value <;> simp [hx, hv] <;> try rfl
    all_goals
      simp only [ReaderT.pure, ReaderT.bind, StateT.bind, StateT.pure, Except.bind, Except.pure,
        pure, bind]
      cases h2 : eval f b ctx s1 with
      | error e => simp [h2]
      | ok w =>
        obtain ⟨rb, s2⟩ := w
        cases hx2 : rb.exit <;> cases hv2 : rb.value <;> simp [h2, hx2, hv2] <;> rfl


/-- The output route after the sets. -/
def outR (r : Route) (sets : List SetSt) (out : Route) : Route :=
  sets.foldl (fun x s => s.apply r x) out

theorem applyAll_output (r : Route) (sets : List SetSt) (st : State) :
    (applyAll r sets st).output = outR r sets st.output := by
  induction sets generalizing st with
  | nil => rfl
  | cons s ss ih => exact ih _

def outRoute (r : Route) (out : Route) : Option (List SetSt) → Route
  | some sets => outR r sets out
  | none => out

theorem outState_output (r : Route) (st : State) (o : Option (List SetSt)) :
    (outState r st o).output = outRoute r st.output o := by
  cases o
  · rfl
  · exact applyAll_output _ _ _

def wrapStmt (cn xn : String) : Statement :=
  .ifThen (.conjunction #[.call cn, .call xn]) #[.static .exitAccept] #[.static .exitReject]

theorem process_wrap (rm : RM) (c : Configuration) (r : Route) (d : Direction)
    (ss : Option Session) (o : Option (List SetSt)) (h : rm.Run c r o) (hd : rm.depth ≤ 100)
    (cn xn wn cn' xn' : String)
    (hc : c.routingPolicies.find? cn = some ⟨cn', #[.static .returnTrue]⟩)
    (hx : c.routingPolicies.find? xn = some ⟨xn', #[rm.stmt]⟩) (out : Route) :
    Policy.process (mkCtx c r d ss) ⟨wn, #[wrapStmt cn xn]⟩ out =
      .ok ⟨o.isSome, outRoute r out o⟩ := by
  unfold Policy.process
  have hf : policyFuel = (246 - 2 * rm.depth + 2 * rm.depth + 5) + 4 + 1 := by
    rw [policyFuel]; omega
  rw [hf]
  simp only [StateT.run, ReaderT.run]
  rw [callPolicy_one]
  rw [show 246 - 2 * rm.depth + 2 * rm.depth + 5 + 4 = (246 - 2 * rm.depth + 2 * rm.depth + 5 + 3) + 1
    from rfl, wrapStmt, exec_ifThen]
  rw [show 246 - 2 * rm.depth + 2 * rm.depth + 5 + 3 = (246 - 2 * rm.depth + 2 * rm.depth + 5 + 2) + 1
    from rfl, eval_conj2]
  rw [show 246 - 2 * rm.depth + 2 * rm.depth + 5 + 2 = (246 - 2 * rm.depth + 2 * rm.depth + 5 + 1) + 1
    from rfl, eval_call _ _ _ _ _ _ _ _ hc, callPolicy_one,
    show 246 - 2 * rm.depth + 2 * rm.depth + 5 = (246 - 2 * rm.depth + 2 * rm.depth + 4) + 1 from rfl,
    exec_static]
  simp only [staticStatement, pure, ReaderT.pure, StateT.pure, Except.pure, Bool.false_eq_true,
    ite_false, ite_true, Bool.not_true]
  rw [eval_call _ _ _ _ _ _ _ _ hx, callPolicy_one, exec_rm rm c r d ss o h _ _ rfl rfl]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  cases o with
  | none =>
    simp only [Option.isSome_none, Bool.not_false, ite_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (#[.static .exitReject] : Array Statement) = [.static .exitReject].toArray from rfl,
      execAll_cons, exec_static]
    rfl
  | some sets =>
    simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      ↓reduceIte]
    rw [show (#[.static .exitAccept] : Array Statement) = [.static .exitAccept].toArray from rfl,
      execAll_cons, exec_static]
    simp only [staticStatement, pure, ReaderT.pure, StateT.pure, Except.pure, Bool.true_or,
      ite_true, bind, Except.bind, outState, applyAll_output, applyAll_suppressed]
    rfl

end FatTree.Paths.K4.Trial
