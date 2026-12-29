import experiments.fattree.runs.trial.QSort

/-!
# Route maps, symbolically

The policies of the snapshot are Cisco route maps: chains of clauses, each with at most one
guard, setting the local preference, the metric or adding communities, and accepting or
rejecting. `rmSem` computes the outcome of such a chain from the values of its guards, and
`rm_exec` proves that the interpreter agrees.
-/

namespace FT

open LeanBatfish LeanBatfish.Policy

attribute [local simp] ReaderT.run StateT.run bind ReaderT.bind StateT.bind Except.bind pure
  ReaderT.pure StateT.pure Except.pure read readThe MonadReaderOf.read ReaderT.read modify modifyGet
  MonadStateOf.modifyGet StateT.modifyGet get getThe MonadStateOf.get StateT.get set
  MonadStateOf.set StateT.set Functor.map StateT.map Except.map liftM monadLift
  MonadLift.monadLift StateT.lift liftEval

/-- The context and state the snapshot's policies run in: Cisco reads the original route, and
nothing reads or writes intermediate attributes. -/
structure Good (ctx : Context) (st : State) : Prop where
  uoa : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp
  rfi : st.readFromIntermediate = false
  wti : st.writeToIntermediate = false

def runP {α : Type} (m : PolicyM α) (ctx : Context) (st : State) : EvalM (α × State) :=
  (m.run ctx).run st

/-- The communities a `set community … additive` writes. -/
def addComms (o : Route) (L : Array Community) : CommunitySet :=
  CommunitySet.ofArray ((#[] ++ o.communities.toArray) ++ (CommunitySet.ofArray L).toArray)

/-- What a setter does to the output route, for the original route `o`. -/
def applySet (o : Route) (out : Route) : Statement → Option Route
  | .setLocalPreference (.literal v) => some (out.modifyBgp fun b => { b with localPreference := toU32 v })
  | .setMetric (.literal v) => some { out with metric := v.toNat }
  | .setCommunities (.union es) => match es.toList with
    | [.input, .literal L] => some (out.modifyBgp fun b => { b with communities := addComms o L })
    | _ => none
  | _ => none

def applySets (o : Route) : Route → List Statement → Option Route
  | out, [] => some out
  | out, s :: ss => (applySet o out s).bind fun out' => applySets o out' ss

theorem eval_union (cc : CommunityContext) (n : Nat) (L : Array Community) :
    CommunitySetExpr.eval cc (n+2) (.union #[CommunitySetExpr.input, CommunitySetExpr.literal L]) =
      .ok (CommunitySet.ofArray ((#[] ++ cc.input.toArray) ++ (CommunitySet.ofArray L).toArray)) := by
  unfold CommunitySetExpr.eval
  simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil]
  unfold CommunitySetExpr.eval
  unfold CommunitySetExpr.eval
  rfl

theorem exec_setter (ctx : Context) (st : State) (hg : Good ctx st) (s : Statement) (out' : Route)
    (h : applySet ctx.original st.output s = some out') (f : Nat) :
    runP (exec (f+1) s) ctx st = .ok ({}, { st with output := out' }) := by
  unfold applySet at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    simp [runP, exec, evalLong, writeBgp, write, hg.kind, hg.wti, OutputKind.hasBgpAttributes]
  · simp only [Option.some.injEq] at h; subst h
    simp [runP, exec, evalLong, writeBgp, write, hg.kind, hg.wti, OutputKind.hasBgpAttributes]
  · split at h
    · simp only [Option.some.injEq] at h; subst h
      rename_i arr _ L hes
      have : arr = #[CommunitySetExpr.input, CommunitySetExpr.literal L] := by
        cases arr; simp_all
      subst this
      simp [runP, exec, writeBgp, write, hg.kind, hg.wti, OutputKind.hasBgpAttributes,
        communityContext, readCommunities, hg.uoa, hg.rfi, show policyFuel = 254 + 2 from rfl,
        eval_union, addComms]
    · cases h
  · cases h

/-! ## Bodies of clauses -/

def isRet : Statement → Option Bool
  | .static .returnTrue => some true
  | .static .returnFalse => some false
  | _ => none

/-- A clause body: setters, then `return true` or `return false`. -/
def bodySem : List Statement → Option (Bool × List Statement)
  | [] => none
  | [s] => (isRet s).map fun b => (b, [])
  | s :: ss => (bodySem ss).map fun (b, l) => (b, s :: l)

theorem good_output {ctx : Context} {st : State} (hg : Good ctx st) (out : Route) :
    Good ctx { st with output := out } := ⟨hg.uoa, hg.kind, hg.rfi, hg.wti⟩

theorem runP_bind {α β : Type} (x : PolicyM α) (k : α → PolicyM β) (ctx : Context) (st : State) :
    runP (x >>= k) ctx st = (runP x ctx st).bind (fun p => runP (k p.1) ctx p.2) := rfl

theorem runP_pure {α : Type} (a : α) (ctx : Context) (st : State) : runP (pure a) ctx st = .ok (a, st) := rfl

theorem exec_ret (ctx : Context) (st : State) (s : Statement) (b : Bool) (h : isRet s = some b) (f : Nat) :
    runP (exec (f+1) s) ctx st = .ok ({ ret := true, value := b }, st) := by
  unfold isRet at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem forIn_steps (ctx : Context) {β : Type} (init : β) (fin : Bool → β)
    (g : Statement → β → PolicyM (ForInStep β))
    (hset : ∀ s st' out'', Good ctx st' → applySet ctx.original st'.output s = some out'' →
      runP (g s init) ctx st' = .ok (.yield init, { st' with output := out'' }))
    (hret : ∀ s b st', isRet s = some b → runP (g s init) ctx st' = .ok (.done (fin b), st')) :
    ∀ (l : List Statement) (st : State) (b : Bool) (sets : List Statement) (out' : Route),
      Good ctx st → bodySem l = some (b, sets) → applySets ctx.original st.output sets = some out' →
      runP (forIn l init g) ctx st = .ok (fin b, { st with output := out' }) := by
  intro l
  induction l with
  | nil => intro st b sets out' _ hb; simp [bodySem] at hb
  | cons s rest ih =>
    intro st b sets out' hg hb ha
    cases rest with
    | nil =>
      simp only [bodySem, Option.map_eq_some_iff, Prod.mk.injEq] at hb
      obtain ⟨b', hr, rfl, rfl⟩ := hb
      simp only [applySets, Option.some.injEq] at ha
      subst ha
      rw [List.forIn_cons, runP_bind, hret s b' st hr]
      cases st; rfl
    | cons s2 rest2 =>
      simp only [bodySem, Option.map_eq_some_iff, Prod.mk.injEq] at hb
      obtain ⟨⟨b', l'⟩, hr, rfl, rfl⟩ := hb
      simp only [applySets, Option.bind_eq_some_iff] at ha
      obtain ⟨o1, h1, h2⟩ := ha
      rw [List.forIn_cons, runP_bind, hset s st o1 hg h1]
      simp only [Except.bind]
      have := ih { st with output := o1 } b' l' out' (good_output hg o1) hr h2
      exact this

theorem execAll_body (ctx : Context) (f : Nat) (body : Array Statement) :
    ∀ (st : State) (b : Bool) (sets : List Statement) (out' : Route),
      Good ctx st → bodySem body.toList = some (b, sets) → applySets ctx.original st.output sets = some out' →
      runP (execAll (f+2) body) ctx st = .ok (some { ret := true, value := b }, { st with output := out' }) := by
  intro st b sets out' hg hb ha
  unfold execAll
  rw [runP_bind, ← Array.forIn_toList]
  rw [forIn_steps ctx (none, ()) (fun b => (some (some { ret := true, value := b }), ())) _ ?_ ?_ _ st b sets out' hg hb ha]
  · rfl
  · intro s st' o' hg' hs
    rw [runP_bind, exec_setter ctx st' hg' s o' hs]
    rfl
  · intro s b st' hr
    rw [runP_bind, exec_ret ctx st' s b hr]
    rfl

/-! ## Chains of clauses -/

/-- The outcome of a route-map chain: whether it accepts, and the setters it runs, from the
values of its guards (`none`: unknown). -/
def rmSem (gv : BooleanExpr → Option Bool) : Nat → Statement → Option (Bool × List Statement)
  | 0, _ => none
  | n+1, s => match s with
    | .static .returnLocalDefaultAction => some (false, [])
    | .traceable body => bodySem body.toList
    | .ifThen g ts fs => match ts.toList, fs.toList with
       | [t], [e] => match gv g with
          | some true => rmSem gv n t
          | some false => rmSem gv n e
          | none => none
       | _, _ => none
    | _ => none

/-- The guards evaluate to `gv`, without changing the state. -/
def GuardsOk (ctx : Context) (gv : BooleanExpr → Option Bool) : Prop :=
  ∀ g b, gv g = some b → ∀ f st, Good ctx st → runP (eval (f+1) g) ctx st = .ok ({ value := b }, st)

theorem execAll_single (ctx : Context) (st : State) (f : Nat) (x : Statement) (r : Result) (st' : State)
    (hr : r.ret = true) (h : runP (exec f x) ctx st = .ok (r, st')) :
    runP (execAll (f+1) #[x]) ctx st = .ok (some r, st') := by
  unfold execAll
  rw [runP_bind, ← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil]
  rw [runP_bind, runP_bind, h]
  simp [hr, Except.bind, runP]

theorem rm_exec (ctx : Context) (gv : BooleanExpr → Option Bool) (hgv : GuardsOk ctx gv) :
    ∀ n s b sets, rmSem gv n s = some (b, sets) → ∀ st out', Good ctx st → st.localDefaultAction = false →
      applySets ctx.original st.output sets = some out' → ∀ f, 2 * n + 2 ≤ f →
      runP (exec f s) ctx st = .ok ({ ret := true, value := b }, { st with output := out' }) := by
  intro n
  induction n with
  | zero => intro s b sets h; simp [rmSem] at h
  | succ n ih =>
    intro s b sets h st out' hg hl ha f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [rmSem] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [applySets, Option.some.injEq] at ha
      subst ha
      simp only [exec, staticStatement]
      cases st; simp_all [runP]
    · rename_i body
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
      simp only [exec]
      rw [runP_bind, execAll_body ctx f body st b sets out' hg h ha]
      rfl
    · rename_i g ts fs
      split at h
      · rename_i t e hts hfs
        have hts' : ts = #[t] := by cases ts; simp_all
        have hfs' : fs = #[e] := by cases fs; simp_all
        subst hts' hfs'
        obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        simp only [exec]
        split at h
        · rename_i hgt
          rw [runP_bind, hgv g true hgt f st hg]
          simp only [Except.bind, Bool.false_eq_true, ite_false, ite_true, if_true, if_false, ↓reduceIte]
          rw [runP_bind]
          rw [execAll_single ctx st f t _ _ rfl (ih t b sets h st out' hg hl ha f (by omega))]
          rfl
        · rename_i hgt
          rw [runP_bind, hgv g false hgt f st hg]
          simp only [Except.bind, Bool.false_eq_true, ite_false, ite_true, if_true, if_false, ↓reduceIte]
          rw [runP_bind]
          rw [execAll_single ctx st f e _ _ rfl (ih e b sets h st out' hg hl ha f (by omega))]
          rfl
        · cases h
      · cases h
    · cases h

/-! ## Policies -/

def rmPol (gv : BooleanExpr → Option Bool) (P : RoutingPolicy) : Option (Bool × List Statement) :=
  match P.statements.toList with
  | [s] => rmSem gv 100 s
  | _ => none

theorem callPolicy_rm (ctx : Context) (gv : BooleanExpr → Option Bool) (hgv : GuardsOk ctx gv)
    (P : RoutingPolicy) (b : Bool) (sets : List Statement) (h : rmPol gv P = some (b, sets))
    (st : State) (out' : Route) (hg : Good ctx st) (hl : st.localDefaultAction = false)
    (ha : applySets ctx.original st.output sets = some out') (f : Nat) (hf : 203 ≤ f) :
    runP (callPolicy (f+1) P) ctx st = .ok ({ value := b }, { st with output := out' }) := by
  unfold rmPol at h
  split at h
  · rename_i s hs
    have hP : P.statements = #[s] := by
      cases P with | mk name stmts => cases stmts; simp_all
    unfold callPolicy
    rw [runP_bind, hP, ← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil]
    rw [runP_bind, runP_bind, rm_exec ctx gv hgv 100 s b sets h st out' hg hl ha f (by omega)]
    simp [Except.bind, runP]
  · cases h

theorem process_rm (ctx : Context) (gv : BooleanExpr → Option Bool) (hgv : GuardsOk ctx gv)
    (huoa : ctx.useOutputAttributes = false) (hkind : ctx.outputKind = .bgp)
    (P : RoutingPolicy) (b : Bool) (sets : List Statement) (h : rmPol gv P = some (b, sets))
    (out out' : Route) (ha : applySets ctx.original out sets = some out') :
    process ctx P out = .ok ⟨b, out'⟩ := by
  unfold process
  have := callPolicy_rm ctx gv hgv P b sets h { output := out } out' ⟨huoa, hkind, rfl, rfl⟩ rfl ha 255
    (by omega)
  simp only [runP] at this
  rw [show policyFuel = 255 + 1 from rfl, this]
  simp

/-- The peer export policy Batfish writes for a Cisco neighbor: the common export policy, which
accepts everything, and then the neighbor's route map. -/
def wrapRM (c : Configuration) (W : RoutingPolicy) : Option RoutingPolicy :=
  match W.statements.toList with
  | [.ifThen (.conjunction es) ts fs] =>
    match es.toList, ts.toList, fs.toList with
    | [.call c1, .call c2], [.static .exitAccept], [.static .exitReject] =>
      match c.routingPolicies.find? c1, c.routingPolicies.find? c2 with
      | some p1, some p2 =>
        match p1.statements.toList with
        | [.static .returnTrue] => some p2
        | _ => none
      | _, _ => none
    | _, _, _ => none
  | _ => none

theorem callPolicy_true (ctx : Context) (p : RoutingPolicy) (hp : p.statements.toList = [.static .returnTrue])
    (st : State) (f : Nat) : runP (callPolicy (f+2) p) ctx st = .ok ({ value := true }, st) := by
  have hP : p.statements = #[.static .returnTrue] := by
    cases p with | mk name stmts => cases stmts; simp_all
  unfold callPolicy
  rw [runP_bind, hP, ← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil]
  rw [runP_bind, runP_bind, exec_ret ctx st _ true rfl f]
  simp [Except.bind, runP]

theorem eval_call (ctx : Context) (name : String) (p : RoutingPolicy)
    (hp : ctx.config.routingPolicies.find? name = some p) (st st1 : State) (r : Result) (f : Nat)
    (h : runP (callPolicy f p) ctx { st with callExprContext := true } = .ok (r, st1)) :
    runP (eval (f+1) (.call name)) ctx st = .ok ({ r with ret := false },
      { st1 with callExprContext := st.callExprContext, localDefaultAction := st.localDefaultAction }) := by
  simp only [eval, lookupPolicy]
  simp only [runP, ReaderT.run, StateT.run] at h
  simp [runP, hp, h]

theorem eval_conj2 (ctx : Context) (g1 g2 : BooleanExpr) (st st2 : State) (b : Bool) (f : Nat)
    (h1 : runP (eval f g1) ctx st = .ok ({ value := true }, st))
    (h2 : runP (eval f g2) ctx st = .ok ({ value := b }, st2)) :
    runP (eval (f+1) (.conjunction #[g1, g2])) ctx st = .ok ({ value := b }, st2) := by
  simp only [runP, ReaderT.run, StateT.run] at h1 h2 ⊢
  simp only [eval]
  rw [← Array.forIn_toList]
  cases b <;> simp [h1, h2, List.forIn_cons]

theorem process_wrap (ctx : Context) (gv : BooleanExpr → Option Bool) (hgv : GuardsOk ctx gv)
    (huoa : ctx.useOutputAttributes = false) (hkind : ctx.outputKind = .bgp)
    (W P : RoutingPolicy) (hW : wrapRM ctx.config W = some P)
    (b : Bool) (sets : List Statement) (h : rmPol gv P = some (b, sets))
    (out out' : Route) (ha : applySets ctx.original out sets = some out') :
    process ctx W out = .ok ⟨b, out'⟩ := by
  unfold wrapRM at hW
  split at hW
  · rename_i es ts fs hWs
    split at hW
    · rename_i c1 c2 hes hts hfs
      split at hW
      · rename_i p1 p2 hp1 hp2
        split at hW
        · rename_i hp1s
          simp only [Option.some.injEq] at hW
          subst hW
          have hWs' : W.statements = #[.ifThen (.conjunction es) ts fs] := by
            cases W with | mk name stmts => cases stmts; simp_all
          have hes' : es = #[.call c1, .call c2] := by cases es; simp_all
          have hts' : ts = #[.static .exitAccept] := by cases ts; simp_all
          have hfs' : fs = #[.static .exitReject] := by cases fs; simp_all
          subst hes' hts' hfs'
          let st0 : State := { output := out }
          have hg0 : Good ctx st0 := ⟨huoa, hkind, rfl, rfl⟩
          have hc1 := eval_call ctx c1 p1 hp1 st0 _ _ 252
            (callPolicy_true ctx p1 hp1s { st0 with callExprContext := true } 250)
          have hc2 := eval_call ctx c2 p2 hp2 st0 _ _ 252
            (callPolicy_rm ctx gv hgv p2 b sets h { st0 with callExprContext := true } out'
              ⟨huoa, hkind, rfl, rfl⟩ rfl ha 251 (by omega))
          have hconj := eval_conj2 ctx (.call c1) (.call c2) st0 _ b 253 hc1 hc2
          unfold process
          rw [show policyFuel = 255 + 1 from rfl]
          have hex : runP (exec (254+1) (.ifThen (.conjunction #[.call c1, .call c2])
              #[.static .exitAccept] #[.static .exitReject])) ctx st0 =
              .ok ({ exit := true, value := b }, ({ output := out' } : State)) := by
            simp only [exec]
            rw [runP_bind, hconj]
            cases b <;> simp [execAll, runP, staticStatement, List.forIn_cons, ← Array.forIn_toList] <;> rfl
          have hcw : runP (callPolicy (255+1) W) ctx st0 = .ok ({ exit := true, value := b }, ({ output := out' } : State)) := by
            unfold callPolicy
            rw [runP_bind, hWs', ← Array.forIn_toList]
            simp only [List.forIn_cons, List.forIn_nil]
            rw [runP_bind, runP_bind, hex]
            simp [Except.bind, runP]
          have hcw' : (ReaderT.run (callPolicy (255 + 1) W) ctx).run { output := out } =
              .ok ({ exit := true, value := b }, ({ output := out' } : State)) := hcw
          rw [hcw']
          simp [bind, Except.bind, pure, Except.pure]
        · cases hW
      · cases hW
    · cases hW
  · cases hW

end FT
