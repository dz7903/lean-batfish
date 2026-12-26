import experiments.fattree.runs.trial.PolicyModel

/-!
# The model of route maps is sound

`model_sound`: when `mExec` (or `mEval`) gives an outcome, the interpreter gives the same
outcome (`Det`), on routes whose communities in `kSet` and prefix-list matches are those the
model assumes.
-/
open LeanBatfish LeanBatfish.Policy FatTreeProof

namespace FatTreeProof
def execAllL (f : Statement → PolicyM Result) : List Statement → PolicyM (Option Result)
  | [] => pure none
  | st :: rest => do
    let r ← f st
    if r.exit || r.ret then return some r
    execAllL f rest

theorem execAll_eq (fuel : Nat) (stmts : Array Statement) :
    execAll (fuel + 1) stmts = execAllL (exec fuel) stmts.toList := by
  rw [execAll, ← Array.forIn_toList]
  generalize stmts.toList = l
  induction l with
  | nil => simp [execAllL]
  | cons st rest ih =>
    simp only [List.forIn_cons, execAllL]
    rw [← ih]
    simp only [bind_assoc]
    congr 1
    funext r
    split <;> simp

def callL (f : Statement → PolicyM Result) : List Statement → PolicyM Result
  | [] => do return { fallThrough := true, value := (← get).defaultAction }
  | st :: rest => do
    let r ← f st
    if r.exit then return r
    if r.ret then return { r with ret := false }
    callL f rest

theorem callPolicy_eq (fuel : Nat) (p : RoutingPolicy) :
    callPolicy (fuel + 1) p = callL (exec fuel) p.statements.toList := by
  rw [callPolicy, ← Array.forIn_toList]
  generalize p.statements.toList = l
  induction l with
  | nil => simp [callL]
  | cons st rest ih =>
    simp only [List.forIn_cons, callL]
    rw [← ih]
    simp only [bind_assoc]
    congr 1
    funext r
    split
    · simp
    · split <;> simp

def conjL (f : BooleanExpr → PolicyM Result) : List BooleanExpr → PolicyM Result
  | [] => pure { value := true }
  | c :: rest => do
    let r ← f c
    if r.exit then return r
    if !r.value then return { r with ret := false }
    conjL f rest

theorem conj_eq (fuel : Nat) (es : Array BooleanExpr) :
    eval (fuel + 1) (.conjunction es) = conjL (eval fuel) es.toList := by
  rw [eval, ← Array.forIn_toList]
  generalize es.toList = l
  induction l with
  | nil => simp [conjL]
  | cons st rest ih =>
    simp only [List.forIn_cons, conjL]
    rw [← ih]
    simp only [bind_assoc]
    congr 1
    funext r
    split
    · simp
    · split <;> simp

/-! ## Single steps -/

theorem flags_with {s : State} (hs : Flags s) (o : Route) : Flags { s with output := o } := hs

theorem det_static {ctx : Context} {t : StaticStatementType} {r : Result} (h : mStatic t = some r) :
    Det (staticStatement t) ctx r {} := by
  intro s hs
  obtain ⟨_, _, hl, _⟩ := hs
  rw [EffD.apply_none]
  cases s
  cases t <;> simp [mStatic] at h <;> subst h <;> simp_all [staticStatement] <;> rfl

theorem det_callL_nil (ctx : Context) (f : Statement → PolicyM Result) :
    Det (callL f []) ctx { fallThrough := true, value := false } {} := by
  intro s hs
  rw [EffD.apply_none]
  cases s
  obtain ⟨_, _, _, hd⟩ := hs
  simp_all [callL]
  rfl

theorem EffD.then_empty (e : EffD) : e.then {} = e := by
  obtain ⟨a, b, c⟩ := e
  cases a <;> cases b <;> cases c <;> rfl

/-- What the model assumes of the context in which a policy runs. -/
structure Agree (m : MCtx) (ctx : Context) : Prop where
  config : ctx.config = m.config
  useOut : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp
  bits : ∀ c ∈ kSet, ctx.original.communities.contains c = m.bits.contains c
  pfx : ∀ name l, m.config.routeFilterLists.find? name = some l →
    l.permits ctx.original.network = m.pfx

theorem det_ite {α : Type} {c : Prop} [Decidable c] {a b : PolicyM α} {ctx : Context} {x : α}
    {e : EffD} (h : c → Det a ctx x e) (h' : ¬ c → Det b ctx x e) :
    Det (if c then a else b) ctx x e := by
  by_cases hc : c
  · rw [if_pos hc]; exact h hc
  · rw [if_neg hc]; exact h' hc

theorem det_execAllL {m : MCtx} {ctx : Context} {fuel : Nat}
    (hst : ∀ st r e, mExec m fuel st = some (r, e) → Det (exec fuel st) ctx r e) :
    ∀ l o e, mExecAll m fuel l = some (o, e) → Det (execAllL (exec fuel) l) ctx o e := by
  intro l
  induction l with
  | nil =>
    intro o e h
    simp [mExecAll] at h
    obtain ⟨rfl, rfl⟩ := h
    exact det_pure _ _
  | cons st rest ih =>
    intro o e h
    simp only [mExecAll] at h
    cases h1 : mExec m fuel st with
    | none => simp [h1] at h
    | some re =>
      obtain ⟨r, e1⟩ := re
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
      simp only [execAllL]
      by_cases hc : (r.exit || r.ret) = true
      · simp [hc] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← EffD.then_empty e1]
        refine det_bind (hst _ _ _ h1) ?_
        rw [if_pos hc]; exact det_pure _ _
      · simp only [hc] at h
        cases h2 : mExecAll m fuel rest with
        | none => simp [h2] at h
        | some oe =>
          obtain ⟨o', e2⟩ := oe
          simp [h2] at h
          obtain ⟨rfl, rfl⟩ := h
          refine det_bind (hst _ _ _ h1) ?_
          rw [if_neg hc]; exact ih _ _ h2

theorem det_callL {m : MCtx} {ctx : Context} {fuel : Nat}
    (hst : ∀ st r e, mExec m fuel st = some (r, e) → Det (exec fuel st) ctx r e) :
    ∀ l o e, mCallL m fuel l = some (o, e) → Det (callL (exec fuel) l) ctx o e := by
  intro l
  induction l with
  | nil =>
    intro o e h
    simp [mCallL] at h
    obtain ⟨rfl, rfl⟩ := h
    exact det_callL_nil _ _
  | cons st rest ih =>
    intro o e h
    simp only [mCallL] at h
    cases h1 : mExec m fuel st with
    | none => simp [h1] at h
    | some re =>
      obtain ⟨r, e1⟩ := re
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
      simp only [callL]
      by_cases hc : r.exit = true
      · simp [hc] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← EffD.then_empty e1]
        refine det_bind (hst _ _ _ h1) ?_
        rw [if_pos hc]; exact det_pure _ _
      · by_cases hr : r.ret = true
        · simp [hc, hr] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [← EffD.then_empty e1]
          refine det_bind (hst _ _ _ h1) ?_
          rw [if_neg hc, if_pos hr]
          have hx : r.exit = false := by simpa using hc
          simp only [hx]; exact det_pure _ _
        · simp only [hc, hr] at h
          cases h2 : mCallL m fuel rest with
          | none => simp [h2] at h
          | some oe =>
            obtain ⟨o', e2⟩ := oe
            simp [h2] at h
            obtain ⟨rfl, rfl⟩ := h
            refine det_bind (hst _ _ _ h1) ?_
            rw [if_neg hc, if_neg hr]; exact ih _ _ h2

theorem det_conjL {m : MCtx} {ctx : Context} {fuel : Nat}
    (hev : ∀ g r e, mEval m fuel g = some (r, e) → Det (eval fuel g) ctx r e) :
    ∀ l o e, mConj m fuel l = some (o, e) → Det (conjL (eval fuel) l) ctx o e := by
  intro l
  induction l with
  | nil =>
    intro o e h
    simp [mConj] at h
    obtain ⟨rfl, rfl⟩ := h
    exact det_pure _ _
  | cons st rest ih =>
    intro o e h
    simp only [mConj] at h
    cases h1 : mEval m fuel st with
    | none => simp [h1] at h
    | some re =>
      obtain ⟨r, e1⟩ := re
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
      simp only [conjL]
      by_cases hc : r.exit = true
      · simp [hc] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← EffD.then_empty e1]
        refine det_bind (hev _ _ _ h1) ?_
        rw [if_pos hc]; exact det_pure _ _
      · by_cases hr : r.value = false
        · simp [hc, hr] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [← EffD.then_empty e1]
          refine det_bind (hev _ _ _ h1) ?_
          rw [if_neg hc, if_pos (by simp [hr])]
          have hx : r.exit = false := by simpa using hc
          simp only [hx, hr]; exact det_pure _ _
        · simp only [hc, hr] at h
          cases h2 : mConj m fuel rest with
          | none => simp [h2] at h
          | some oe =>
            obtain ⟨o', e2⟩ := oe
            simp [h2] at h
            obtain ⟨rfl, rfl⟩ := h
            refine det_bind (hev _ _ _ h1) ?_
            rw [if_neg hc, if_neg (by simpa using hr)]; exact ih _ _ h2

theorem det_read {α : Type} {k : Context → PolicyM α} {ctx : Context} {a : α} {e : EffD}
    (h : Det (k ctx) ctx a e) : Det (read >>= k) ctx a e := fun s hs => h s hs

theorem det_write {f : Route → Route} {ctx : Context} {e : EffD}
    (hf : ∀ o, f o = e.apply ctx.original.communities o) : Det (write f) ctx () e := by
  intro s hs
  rcases s with ⟨o, inter, da, lda, dp, cec, csc, rfi, wti, tes, sup, err⟩
  obtain ⟨hw, _, _, _⟩ := hs
  simp only at hw
  subst hw
  show Except.ok ((), _) = _
  simp [hf]

theorem det_writeBgp {f : BgpAttrs → BgpAttrs} {ctx : Context} {e : EffD}
    (hk : ctx.outputKind = .bgp)
    (hf : ∀ o, o.modifyBgp f = e.apply ctx.original.communities o) : Det (writeBgp f) ctx () e := by
  unfold writeBgp
  refine det_read ?_
  simp only [hk, OutputKind.hasBgpAttributes, if_true]
  exact det_write hf

theorem det_setLP {m : MCtx} {ctx : Context} (hA : Agree m ctx) (fuel : Nat) (v : Int) :
    Det (exec (fuel + 1) (.setLocalPreference (.literal v))) ctx {} { lp := some (toU32 v) } := by
  simp only [exec, evalLong, pure_bind]
  rw [← EffD.then_empty { lp := some (toU32 v) }]
  refine det_bind (det_writeBgp hA.kind ?_) (det_pure _ _)
  intro o
  cases o with
  | mk n nh pr ad me tg nr nf rc sp bgp omt os gen ia =>
    cases bgp <;> simp [EffD.apply, Route.modifyBgp]

theorem det_setMetric {ctx : Context} (fuel : Nat) (v : Int) :
    Det (exec (fuel + 1) (.setMetric (.literal v))) ctx {} { metric := some v.toNat } := by
  simp only [exec, evalLong, pure_bind]
  rw [← EffD.then_empty { metric := some v.toNat }]
  refine det_bind (det_write ?_) (det_pure _ _)
  intro o
  cases o with
  | mk n nh pr ad me tg nr nf rc sp bgp omt os gen ia =>
    cases bgp <;> simp [EffD.apply]

theorem det_get {α : Type} {k : State → PolicyM α} {ctx : Context} {a : α} {e : EffD}
    (h : ∀ s, Flags s → k s ctx s = .ok (a, { s with output := e.apply ctx.original.communities s.output })) :
    Det (get >>= k) ctx a e := fun s hs => h s hs

theorem det_liftEval {α : Type} {x : EvalM α} {a : α} (ctx : Context) (h : x = .ok a) :
    Det (liftEval x) ctx a {} := by
  intro s _
  subst h
  rw [EffD.apply_none]
  rfl

theorem det_readCommunities {ctx : Context} (hu : ctx.useOutputAttributes = false) :
    Det readCommunities ctx ctx.original.communities {} := by
  unfold readCommunities
  refine det_read ?_
  simp only [hu, Bool.false_and, Bool.false_eq_true, if_false]
  refine det_get ?_
  intro s hs
  rw [EffD.apply_none]
  rcases s with ⟨o, inter, da, lda, dp, cec, csc, rfi, wti, tes, sup, err⟩
  obtain ⟨_, hr, _, _⟩ := hs
  simp only at hr
  subst hr
  rfl

theorem det_communityContext {ctx : Context} (hu : ctx.useOutputAttributes = false) :
    Det communityContext ctx { config := ctx.config, input := ctx.original.communities } {} := by
  unfold communityContext
  refine det_read ?_
  rw [← EffD.then_empty {}]
  exact det_bind (det_readCommunities hu) (det_pure _ _)

theorem union_eval (cctx : CommunityContext) (L : Array Community) :
    CommunitySetExpr.eval cctx policyFuel (.union #[.input, .literal L]) =
      .ok (CommunitySet.ofArray ((#[] ++ cctx.input.toArray) ++ (CommunitySet.ofArray L).toArray)) := by
  rw [show policyFuel = 255 + 1 from rfl, CommunitySetExpr.eval]
  have h1 : CommunitySetExpr.eval cctx 255 .input = .ok cctx.input := by
    rw [show (255 : Nat) = 254 + 1 from rfl, CommunitySetExpr.eval]; rfl
  have h2 : CommunitySetExpr.eval cctx 255 (.literal L) = .ok (.ofArray L) := by
    rw [show (255 : Nat) = 254 + 1 from rfl, CommunitySetExpr.eval]; rfl
  simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil, h1, h2]
  rfl

theorem EffD.empty_then (e : EffD) : ({} : EffD).then e = e := by
  obtain ⟨a, b, c⟩ := e
  cases a <;> cases b <;> cases c <;> rfl

theorem det_setComm {m : MCtx} {ctx : Context} (hA : Agree m ctx) (fuel : Nat)
    (es : Array CommunitySetExpr) (L : Array Community)
    (hes : es.toList = [.input, .literal L]) :
    Det (exec (fuel + 1) (.setCommunities (.union es))) ctx {} { lit := some (.ofArray L) } := by
  have hes' : es = #[.input, .literal L] := by
    cases es; simp_all
  subst hes'
  simp only [exec]
  refine det_read ?_
  simp only [hA.kind, OutputKind.hasBgpAttributes, if_true]
  rw [← EffD.empty_then { lit := some (.ofArray L) }]
  refine det_bind (det_communityContext hA.useOut) ?_
  rw [← EffD.empty_then { lit := some (.ofArray L) }]
  refine det_bind (det_liftEval ctx (union_eval _ L)) ?_
  rw [← EffD.then_empty { lit := some (.ofArray L) }]
  refine det_bind (det_writeBgp hA.kind fun o => ?_) (det_pure _ _)
  cases o with
  | mk n nh pr ad me tg nr nf rc sp bgp omt os gen ia =>
    cases bgp <;> simp [EffD.apply, Route.modifyBgp]

/-! ## Community lists -/

theorem anyM_pure_list (l : List Community) (f : Community → Bool) :
    (l.anyM (fun x => (Except.ok (f x) : EvalM Bool))) = .ok (l.any f) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.anyM, List.any_cons]
    cases hfa : f a
    · simp only [ih]; rfl
    · rfl

theorem is_eval (cctx : CommunityContext) (f : Nat) (c x : Community) :
    CommunityMatchExpr.eval cctx (f + 1) (.is c) x = .ok (x == c) := by
  rw [CommunityMatchExpr.eval]; rfl

theorem hasCommunity_eval (cctx : CommunityContext) (f : Nat) (c : Community) (s : CommunitySet) :
    CommunitySetMatchExpr.eval cctx (f + 2) (.hasCommunity (.is c)) s = .ok (s.contains c) := by
  rw [CommunitySetMatchExpr.eval]
  simp only [is_eval]
  rw [← Array.anyM_toList]
  rw [anyM_pure_list (f := fun a => a == c)]
  simp only [CommunitySet.contains, Array.contains, Array.any_toList]
  congr 2
  funext a
  exact Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (beq_iff_eq.mp h).symm,
    fun h => beq_iff_eq.mpr (beq_iff_eq.mp h).symm⟩

theorem mCommunity_spec {e : CommunityMatchExpr} {c : Community} (h : mCommunity e = some c) :
    e = .is c ∧ c ∈ kSet := by
  cases e with
  | is c' =>
    simp only [mCommunity] at h
    split at h
    · rename_i h1
      cases h
      exact ⟨rfl, List.contains_iff_mem.mp h1⟩
    · cases h
  | _ => simp only [mCommunity] at h; cases h

theorem acl_eval (cctx : CommunityContext) (f : Nat) (lines : Array (LineAction × CommunitySetMatchExpr))
    (s : CommunitySet) :
    CommunitySetMatchExpr.eval cctx (f + 1) (.acl lines) s =
      (lines.toList.foldr (init := (pure false : EvalM Bool)) fun (action, e) rest => do
        if ← CommunitySetMatchExpr.eval cctx f e s then pure (action == .permit) else rest) := by
  rw [CommunitySetMatchExpr.eval, ← Array.forIn_toList]
  generalize lines.toList = l
  induction l with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨action, e⟩ := a
    simp only [List.forIn_cons, List.foldr_cons]
    rw [← ih]
    simp only [bind_assoc]
    cases CommunitySetMatchExpr.eval cctx f e s with
    | error err => rfl
    | ok v => cases v <;> rfl

theorem csmBody_sound {bits : List Community} {cctx : CommunityContext}
    (hbits : ∀ c ∈ kSet, cctx.input.contains c = bits.contains c) (f : Nat)
    {e : CommunitySetMatchExpr} {v : Bool} (h : mCsmBody bits e = some v) :
    CommunitySetMatchExpr.eval cctx (f + 3) e cctx.input = .ok v := by
  cases e with
  | hasCommunity me =>
    simp only [mCsmBody] at h
    cases hc : mCommunity me with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨rfl, hk⟩ := mCommunity_spec hc
      rw [show f + 3 = (f + 1) + 2 from rfl, hasCommunity_eval, hbits c hk]
  | acl lines =>
    simp only [mCsmBody] at h
    rw [acl_eval]
    generalize lines.toList = l at h ⊢
    induction l generalizing v with
    | nil => simp at h; subst h; rfl
    | cons a as ih =>
      obtain ⟨action, e⟩ := a
      simp only [List.foldr_cons] at h ⊢
      cases e with
      | hasCommunity me =>
        cases hc : mCommunity me with
        | none => simp [hc] at h
        | some c =>
          obtain ⟨rfl, hk⟩ := mCommunity_spec hc
          rw [show f + 2 = (f + 0) + 2 from rfl, hasCommunity_eval, hbits c hk]
          simp only [hc, Option.bind_some] at h
          cases hb : bits.contains c
          · simp only [hb] at h
            exact ih h
          · simp only [hb, if_true, Option.some.injEq] at h
            subst h; rfl
      | _ => simp at h
  | _ => simp [mCsmBody] at h

theorem csm_sound {m : MCtx} {cctx : CommunityContext} (hc : cctx.config = m.config)
    (hbits : ∀ c ∈ kSet, cctx.input.contains c = m.bits.contains c) {me : CommunitySetMatchExpr}
    {v : Bool} (h : mCsm m.config m.bits me = some v) :
    CommunitySetMatchExpr.eval cctx policyFuel me cctx.input = .ok v := by
  cases me with
  | reference name =>
    simp only [mCsm] at h
    rw [show policyFuel = 255 + 1 from rfl, CommunitySetMatchExpr.eval]
    simp only [hc]
    cases hf : m.config.communitySetMatchExprs.find? name with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      exact csmBody_sound hbits 252 h
  | _ => simp [mCsm] at h

/-! ## Boolean expressions -/

theorem input_eval (cctx : CommunityContext) :
    CommunitySetExpr.eval cctx policyFuel .input = .ok cctx.input := by
  rw [show policyFuel = 255 + 1 from rfl, CommunitySetExpr.eval]; rfl

theorem det_matchCommunities {m : MCtx} {ctx : Context} (hA : Agree m ctx) (fuel : Nat)
    {me : CommunitySetMatchExpr} {v : Bool} (h : mCsm m.config m.bits me = some v) :
    Det (eval (fuel + 1) (.matchCommunities .input me)) ctx { value := v } {} := by
  simp only [eval]
  rw [← EffD.empty_then {}]
  refine det_bind (det_communityContext hA.useOut) ?_
  rw [← EffD.empty_then {}]
  refine det_bind (det_liftEval ctx (input_eval _)) ?_
  rw [← EffD.empty_then {}]
  refine det_bind (det_liftEval ctx (csm_sound (m := m) hA.config hA.bits h)) ?_
  exact det_pure _ _

theorem det_matchPrefix {m : MCtx} {ctx : Context} (hA : Agree m ctx) (fuel : Nat)
    {name : String} {l : RouteFilterList} (hl : m.config.routeFilterLists.find? name = some l) :
    Det (eval (fuel + 1) (.matchPrefixSet (.named name))) ctx { value := m.pfx } {} := by
  simp only [eval]
  refine det_read ?_
  simp only [hA.config, hl]
  rw [hA.pfx name l hl]
  exact det_pure _ _

theorem det_staticEval {ctx : Context} (fuel : Nat) (b : Bool) :
    Det (eval (fuel + 1) (.static (if b then .true else .false))) ctx { value := b } {} := by
  intro s _
  rw [EffD.apply_none]
  cases b <;> rfl

theorem bind_apply {α β : Type} (x : PolicyM α) (f : α → PolicyM β) (ctx : Context) (s : State) :
    (x >>= f) ctx s = (x ctx s >>= fun (p : α × State) => f p.1 ctx p.2) := rfl

theorem get_apply (ctx : Context) (s : State) : (get : PolicyM State) ctx s = .ok (s, s) := rfl

theorem read_apply (ctx : Context) (s : State) : (read : PolicyM Context) ctx s = .ok (ctx, s) := rfl

theorem pure_apply {α : Type} (a : α) (ctx : Context) (s : State) :
    (pure a : PolicyM α) ctx s = .ok (a, s) := rfl

theorem modify_apply (g : State → State) (ctx : Context) (s : State) :
    (modify g : PolicyM Unit) ctx s = .ok ((), g s) := rfl

theorem Except.bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem det_call {m : MCtx} {ctx : Context} (hA : Agree m ctx) (fuel : Nat) {name : String}
    {p : RoutingPolicy} (hp : m.config.routingPolicies.find? name = some p) {r : Result} {e : EffD}
    (h : Det (callPolicy fuel p) ctx r e) :
    Det (eval (fuel + 1) (.call name)) ctx { r with ret := false } e := by
  intro s hs
  have hs' : Flags { s with callExprContext := true } := hs
  have hc := h _ hs'
  simp only [eval, lookupPolicy]
  rw [bind_apply, bind_apply]
  simp only [read_apply, pure_apply, Except.bind_ok, hA.config, hp]
  rw [bind_apply, get_apply, Except.bind_ok, bind_apply, modify_apply, Except.bind_ok, bind_apply, hc,
    Except.bind_ok, bind_apply, modify_apply, Except.bind_ok, pure_apply]


/-! ## Soundness -/

theorem det_matchOpt {ctx : Context} {x : PolicyM (Option Result)} {o : Option Result} {e : EffD}
    (h : Det x ctx o e) :
    Det (do match ← x with
      | some r => pure r
      | none => pure { fallThrough := true }) ctx (o.getD { fallThrough := true }) e := by
  rw [← EffD.then_empty e]
  refine det_bind h ?_
  cases o <;> exact det_pure _ _

theorem model_sound {m : MCtx} {ctx : Context} (hA : Agree m ctx) : ∀ fuel,
    (∀ st r e, mExec m fuel st = some (r, e) → Det (exec fuel st) ctx r e) ∧
    (∀ g r e, mEval m fuel g = some (r, e) → Det (eval fuel g) ctx r e) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
  match fuel with
  | 0 => exact ⟨fun st r e h => by simp [mExec] at h, fun g r e h => by simp [mEval] at h⟩
  | fuel + 1 =>
  have ihf := ih fuel (Nat.lt_succ_self _)
  refine ⟨fun st r e h => ?_, fun g r e h => ?_⟩
  · cases st with
    | static t =>
      simp only [mExec, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r', h1, rfl, rfl⟩ := h
      exact det_static h1
    | ifThen g ts fs =>
      simp only [mExec] at h
      cases h1 : mEval m fuel g with
      | none => simp [h1] at h
      | some ge =>
        obtain ⟨gr, e1⟩ := ge
        simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
        simp only [exec]
        by_cases hx : gr.exit = true
        · simp [hx] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [← EffD.then_empty e1]
          refine det_bind (ihf.2 _ _ _ h1) ?_
          rw [if_pos hx]; exact det_pure _ _
        · simp only [hx] at h
          cases h2 : mExecAll m (fuel - 1) (if gr.value = true then ts else fs).toList with
          | none => simp [h2] at h
          | some oe =>
            obtain ⟨o, e2⟩ := oe
            simp only [h2, Option.bind_some] at h
            match fuel, ih, ihf, h, h2 with
            | 0, _, _, h, _ => simp at h
            | f + 1, ih, ihf, h, h2 =>
              simp at h
              obtain ⟨rfl, rfl⟩ := h
              refine det_bind (ihf.2 _ _ _ h1) ?_
              rw [if_neg hx, execAll_eq]
              refine det_matchOpt ?_
              have := det_execAllL (ih f (by omega)).1 _ _ _ h2
              cases hv : gr.value <;> simp only [hv] at this ⊢ <;> exact this
    | comment =>
      simp [mExec] at h
      obtain ⟨rfl, rfl⟩ := h
      exact det_pure _ _
    | setLocalPreference v =>
      cases v <;> simp [mExec] at h
      obtain ⟨rfl, rfl⟩ := h
      exact det_setLP hA _ _
    | setMetric v =>
      cases v <;> simp [mExec] at h
      obtain ⟨rfl, rfl⟩ := h
      exact det_setMetric _ _
    | setCommunities ce =>
      cases ce with
      | union es =>
        simp only [mExec] at h
        split at h
        · rename_i L hes
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          exact det_setComm hA _ es L hes
        · cases h
      | _ => simp [mExec] at h
    | traceable inner =>
      simp only [mExec] at h
      match fuel, ih, ihf, h with
      | 0, _, _, h => simp at h
      | f + 1, ih, ihf, h =>
        simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false] at h
        cases h2 : mExecAll m f inner.toList with
        | none => simp [h2] at h
        | some oe =>
          obtain ⟨o, e2⟩ := oe
          simp [h2] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [exec]
          rw [execAll_eq]
          exact det_matchOpt (det_execAllL (ih f (by omega)).1 _ _ _ h2)
    | _ => simp [mExec] at h
  · cases g with
    | static t =>
      cases t <;> simp [mEval] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact det_staticEval (b := false) _
      · exact det_staticEval (b := true) _
    | call name =>
      simp only [mEval] at h
      cases hp : m.config.routingPolicies.find? name with
      | none => simp [hp] at h
      | some p =>
        simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
        match fuel, ih, ihf, h with
        | 0, _, _, h => simp at h
        | f + 1, ih, ihf, h =>
          simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false] at h
          cases h2 : mCallL m f p.statements.toList with
          | none => simp [h2] at h
          | some re =>
            obtain ⟨r', e'⟩ := re
            simp [h2] at h
            obtain ⟨rfl, rfl⟩ := h
            refine det_call hA _ hp ?_
            rw [callPolicy_eq]
            exact det_callL (ih f (by omega)).1 _ _ _ h2
    | conjunction es =>
      simp only [mEval] at h
      rw [conj_eq]
      exact det_conjL ihf.2 _ _ _ h
    | matchCommunities se me =>
      cases se with
      | input =>
        simp only [mEval, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨v, hv, rfl, rfl⟩ := h
        exact det_matchCommunities hA _ hv
      | _ => simp [mEval] at h
    | matchPrefixSet ps =>
      cases ps with
      | named name =>
        simp only [mEval] at h
        cases hl : m.config.routeFilterLists.find? name with
        | none => simp [hl] at h
        | some l =>
          simp [hl] at h
          obtain ⟨rfl, rfl⟩ := h
          exact det_matchPrefix hA _ hl
      | _ => simp [mEval] at h
    | _ => simp [mEval] at h

end FatTreeProof
