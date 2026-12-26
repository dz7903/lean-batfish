import experiments.fattree.runs.trial.Qsort

/-!
# The routing policies of the fat tree, abstracted

Every BGP policy of the fat tree is a Cisco route map compiled by Batfish: a chain of `If`s whose
guards test communities through named community lists (or the prefix list `FABRIC`), ending in
clauses that set the local preference, the MED or communities (always added to those of the
route) and return true or false; peer export policies wrap such a route map with a call.

`Body` describes such a route map, `Body.toStmt` gives its statement, and `absBody` decides it
from the communities of the route, read only through `contains`. `body_sound` says that the
interpreter agrees: the policy returns `absBody`'s verdict, and the output route keeps everything
we track, with the communities of the last clause added.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Policy

/-! ## The fragment -/

inductive SetOp
  | lp (v : Int)
  | metric (v : Int)
  | comm (L : Array Community)

def SetOp.toStmt : SetOp → Statement
  | .lp v => .setLocalPreference (.literal v)
  | .metric v => .setMetric (.literal v)
  | .comm L => .setCommunities (.union #[.input, .literal L])

inductive Guard
  | comm (name : String)
  | pfx (name : String)

def Guard.toExpr : Guard → BooleanExpr
  | .comm name => .matchCommunities .input (.reference name)
  | .pfx name => .matchPrefixSet (.named name)

inductive Body
  | final (sets : List SetOp) (acc : Bool)
  | ite (g : Guard) (t e : Body)
  | dflt

def Body.toStmt : Body → Statement
  | .final sets acc => .traceable
      ((sets.map SetOp.toStmt).toArray.push (.static (if acc then .returnTrue else .returnFalse)))
  | .ite g t e => .ifThen g.toExpr #[t.toStmt] #[e.toStmt]
  | .dflt => .static .returnLocalDefaultAction

/-- The communities the last community clause adds, if any. -/
def lastComm : List SetOp → Option (Array Community)
  | [] => none
  | .comm L :: rest => (lastComm rest).getD L |> some
  | _ :: rest => lastComm rest

/-- The value of a community-set match expression of the fragment, from membership. -/
def csmeVal (κ : Community → Bool) : CommunitySetMatchExpr → Option Bool
  | .hasCommunity (.is c) => some (κ c)
  | .acl lines => lines.toList.foldr (fun (a, e) rest => match a, e with
      | .permit, .hasCommunity (.is c) => rest.map fun b => κ c || b
      | _, _ => none) (some false)
  | _ => none

def guardVal (cfg : Configuration) (κ : Community → Bool) (pv : String → Bool) : Guard → Option Bool
  | .comm name => (cfg.communitySetMatchExprs.find? name).bind (csmeVal κ)
  | .pfx name => if (cfg.routeFilterLists.find? name).isSome then some (pv name) else none

/-- The verdict of a route map and the communities it adds. -/
def absBody (cfg : Configuration) (κ : Community → Bool) (pv : String → Bool) :
    Body → Option (Bool × Option (Array Community))
  | .final sets acc => some (acc, lastComm sets)
  | .ite g t e => (guardVal cfg κ pv g).bind fun v => if v then absBody cfg κ pv t else absBody cfg κ pv e
  | .dflt => some (false, none)

/-- The depth of a route map, for fuel. -/
def Body.depth : Body → Nat
  | .final _ _ => 3
  | .ite _ t e => max t.depth e.depth + 2
  | .dflt => 2

/-! ## What the interpreter keeps -/

/-- The parts of the output route a fragment policy never writes. -/
def Keeps (o o' : Route) : Prop :=
  o'.network = o.network ∧ o'.nextHop = o.nextHop ∧ o'.protocol = o.protocol ∧
  o'.nonRouting = o.nonRouting ∧ o'.nonForwarding = o.nonForwarding ∧
  o'.bgp.isSome = o.bgp.isSome ∧ (o'.bgp.map (·.asPath)) = (o.bgp.map (·.asPath)) ∧
  (o'.bgp.map (·.receivedFrom)) = (o.bgp.map (·.receivedFrom)) ∧ o'.generated = o.generated

theorem Keeps.refl (o : Route) : Keeps o o := by simp [Keeps]

theorem Keeps.trans {a b c : Route} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c := by
  simp only [Keeps] at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9⟩

/-- The contexts of the fat tree's policies: Cisco, writing a BGP route. -/
structure CtxOk (cfg : Configuration) (ctx : Context) : Prop where
  config : ctx.config = cfg
  noOutAttrs : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp

/-- The flags of a state the fragment relies on. -/
structure StOk (s : State) : Prop where
  noRead : s.readFromIntermediate = false
  noWrite : s.writeToIntermediate = false
  noLDA : s.localDefaultAction = false

/-- `simp` with the definitions of the policy monad unfolded. -/
macro "msimp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [$ls,*, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, read, ReaderT.read, MonadReaderOf.read, MonadReader.read, readThe, get, getThe, MonadStateOf.get, StateT.get, MonadState.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, pure, ReaderT.pure, StateT.pure, Except.pure, set, MonadStateOf.set, StateT.set, MonadState.set, liftM, monadLift, MonadLift.monadLift, ReaderT.instMonadLift, StateT.lift, liftEval, Functor.map, StateT.map, Except.map, MonadLiftT.monadLift])
theorem execAll_cons (ctx : Context) (s : State) (a : Statement) (l : List Statement) (f : Nat) :
    ((execAll (f + 1) (a :: l).toArray).run ctx).run s =
      match ((exec f a).run ctx).run s with
      | .error e => .error e
      | .ok (r, s') => if r.exit || r.ret then .ok (some r, s') else ((execAll (f + 1) l.toArray).run ctx).run s' := by
  msimp [execAll, List.forIn_cons]
  cases h : exec f a ctx s with
  | error e => simp
  | ok v =>
    obtain ⟨r, s'⟩ := v
    by_cases hr : r.exit = true ∨ r.ret = true
    · simp [hr, ReaderT.pure, StateT.pure]
      rfl
    · simp [hr, ReaderT.pure, StateT.pure]
      rfl

theorem execAll_nil (ctx : Context) (s : State) (f : Nat) :
    ((execAll (f + 1) (#[] : Array Statement)).run ctx).run s = .ok (none, s) := by
  msimp [execAll]
theorem eval_union (cctx : CommunityContext) (f : Nat) (L : Array Community) :
    CommunitySetExpr.eval cctx (f + 2) (.union #[.input, .literal L]) =
      .ok (CommunitySet.ofArray (#[] ++ cctx.input.toArray ++ (CommunitySet.ofArray L).toArray)) := by
  simp only [CommunitySetExpr.eval]
  simp [Array.mapM_eq_mapM_toList, List.mapM, List.mapM.loop, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem eval_union_pf (cctx : CommunityContext) (L : Array Community) :
    CommunitySetExpr.eval cctx policyFuel (.union #[.input, .literal L]) =
      .ok (CommunitySet.ofArray (#[] ++ cctx.input.toArray ++ (CommunitySet.ofArray L).toArray)) :=
  eval_union cctx 254 L

theorem setOp_exec (cfg : Configuration) (ctx : Context) (hctx : CtxOk cfg ctx) (s : State)
    (hs : StOk s) (op : SetOp) (fuel : Nat) :
    ∃ o', ((exec (fuel + 1) op.toStmt).run ctx).run s = .ok ({}, { s with output := o' }) ∧
      Keeps s.output o' ∧
      o'.communities = (match op with
        | .comm L => if s.output.bgp.isSome then
            CommunitySet.ofArray (#[] ++ ctx.original.communities.toArray ++ (CommunitySet.ofArray L).toArray)
            else s.output.communities
        | _ => s.output.communities) := by
  cases op with
  | lp v =>
    refine ⟨s.output.modifyBgp ({ · with localPreference := toU32 v }), ?_, ?_, ?_⟩
    · msimp [SetOp.toStmt, exec, evalLong, writeBgp, write, hctx.kind, OutputKind.hasBgpAttributes, hs.noWrite]
    · simp [Keeps, Route.modifyBgp]; cases s.output.bgp <;> simp
    · simp [Route.communities, Route.modifyBgp]; cases s.output.bgp <;> simp
  | metric v =>
    refine ⟨{ s.output with metric := v.toNat }, ?_, ?_, ?_⟩
    · msimp [SetOp.toStmt, exec, evalLong, writeBgp, write, hs.noWrite]
    · simp [Keeps]
    · simp [Route.communities]
  | comm L =>
    refine ⟨s.output.modifyBgp ({ · with communities := CommunitySet.ofArray (#[] ++ ctx.original.communities.toArray ++ (CommunitySet.ofArray L).toArray) }), ?_, ?_, ?_⟩
    · msimp [SetOp.toStmt, exec, writeBgp, write, hctx.kind, OutputKind.hasBgpAttributes, hs.noWrite,
        communityContext, readCommunities, hctx.noOutAttrs, hs.noRead, liftEval, eval_union_pf]
    · simp [Keeps, Route.modifyBgp]; cases s.output.bgp <;> simp
    · simp [Route.communities, Route.modifyBgp]; cases s.output.bgp <;> simp

/-- The communities after the clauses `sets`, from `cur`, for an original route with
communities `C`. -/
def commsAfter (C : CommunitySet) (bgpSome : Bool) : CommunitySet → List SetOp → CommunitySet
  | cur, [] => cur
  | cur, .comm L :: rest => commsAfter C bgpSome
      (if bgpSome then CommunitySet.ofArray (#[] ++ C.toArray ++ (CommunitySet.ofArray L).toArray) else cur) rest
  | cur, _ :: rest => commsAfter C bgpSome cur rest

theorem execAll_sets (cfg : Configuration) (ctx : Context) (hctx : CtxOk cfg ctx) (acc : Bool) (f : Nat) :
    ∀ (sets : List SetOp) (s : State), StOk s →
    ∃ o', ((execAll (f + 2) ((sets.map SetOp.toStmt) ++
        [Statement.static (if acc then .returnTrue else .returnFalse)]).toArray).run ctx).run s =
      .ok (some { ret := true, value := acc }, { s with output := o' }) ∧ Keeps s.output o' ∧
      o'.communities = commsAfter ctx.original.communities s.output.bgp.isSome s.output.communities sets
  | [], s, hs => by
    refine ⟨s.output, ?_, Keeps.refl _, rfl⟩
    rw [List.map_nil, List.nil_append, execAll_cons]
    cases acc <;> msimp [exec, staticStatement]
  | op :: sets, s, hs => by
    obtain ⟨o1, h1, k1, c1⟩ := setOp_exec cfg ctx hctx s hs op f
    have hs1 : StOk { s with output := o1 } := ⟨hs.noRead, hs.noWrite, hs.noLDA⟩
    obtain ⟨o2, h2, k2, c2⟩ := execAll_sets cfg ctx hctx acc f sets { s with output := o1 } hs1
    refine ⟨o2, ?_, k1.trans k2, ?_⟩
    · rw [List.map_cons, List.cons_append, execAll_cons, h1]
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact h2
    · rw [c2]
      simp only [] at c1 ⊢
      have hb : o1.bgp.isSome = s.output.bgp.isSome := k1.2.2.2.2.2.1
      rw [hb]
      cases op with
      | comm L => simp only [commsAfter]; rw [c1]
      | lp v => simp only [commsAfter]; rw [c1]
      | metric v => simp only [commsAfter]; rw [c1]

theorem hasComm_eval (cctx : CommunityContext) (c : Community) (C : CommunitySet) (f : Nat) :
    CommunitySetMatchExpr.eval cctx (f + 2) (.hasCommunity (.is c)) C = .ok (C.contains c) := by
  simp only [CommunitySetMatchExpr.eval, CommunityMatchExpr.eval]
  rw [show (fun x => (pure (x == c) : EvalM Bool)) = fun x => pure ((· == c) x) from rfl]
  rw [Array.anyM_pure]
  simp [CommunitySet.contains, Array.contains, pure, Except.pure]
  congr 1; funext x; cases h : (x == c) <;> cases h2 : (c == x) <;> simp_all [beq_iff_eq]

theorem acl_cons (cctx : CommunityContext) (C : CommunitySet) (f : Nat) (a : LineAction)
    (e : CommunitySetMatchExpr) (rest : List (LineAction × CommunitySetMatchExpr)) :
    CommunitySetMatchExpr.eval cctx (f + 1) (.acl ((a, e) :: rest).toArray) C =
      match CommunitySetMatchExpr.eval cctx f e C with
      | .error err => .error err
      | .ok v => if v then .ok (a == .permit) else CommunitySetMatchExpr.eval cctx (f + 1) (.acl rest.toArray) C := by
  simp only [CommunitySetMatchExpr.eval]
  simp [List.forIn_cons, bind, Except.bind]
  cases h : CommunitySetMatchExpr.eval cctx f e C with
  | error err => rfl
  | ok v => cases v <;> rfl

theorem acl_nil (cctx : CommunityContext) (C : CommunitySet) (f : Nat) :
    CommunitySetMatchExpr.eval cctx (f + 1) (.acl (#[] : Array _)) C = .ok false := by
  simp [CommunitySetMatchExpr.eval]; rfl

theorem csme_eval (cctx : CommunityContext) (C : CommunitySet) (f : Nat) :
    ∀ (e : CommunitySetMatchExpr) (b : Bool), csmeVal C.contains e = some b →
      CommunitySetMatchExpr.eval cctx (f + 3) e C = .ok b := by
  intro e b h
  match e with
  | .hasCommunity (.is c) =>
    simp only [csmeVal, Option.some.injEq] at h; subst h
    exact hasComm_eval cctx c C (f + 1)
  | .acl ⟨lines⟩ =>
    simp only [csmeVal] at h
    induction lines generalizing b with
    | nil => simp at h; subst h; exact acl_nil cctx C (f + 2)
    | cons x rest ih =>
      obtain ⟨a, e⟩ := x
      simp only [List.foldr_cons] at h
      split at h
      · rename_i c
        rw [acl_cons, hasComm_eval]
        cases hfold : List.foldr _ (some false) rest with
        | none => rw [hfold] at h; simp at h
        | some b' =>
          rw [hfold] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have := ih b' hfold
          cases hc : C.contains c
          · simp only [hc, Bool.false_or] at h; subst h; simpa using this
          · simp only [hc, Bool.true_or] at h; subst h; simp
      · simp at h
  | .hasCommunity (.inSet _) | .hasCommunity (.matchAll _) | .hasCommunity (.matchAny _)
  | .hasCommunity (.not _) | .hasCommunity (.regex _ _) | .hasCommunity (.reference _)
  | .hasCommunity .allStandard | .hasCommunity .allExtended | .hasCommunity .allLarge
  | .hasCommunity (.acl _) | .hasCommunity (.standardHigh _) | .hasCommunity (.standardLow _)
  | .hasCommunity .routeTargetExtended | .hasCommunity .siteOfOriginExtended
  | .hasCommunity .vpnDistinguisherExtended | .hasCommunity (.opaqueExtended _ _)
  | .hasCommunity (.extendedGlobalAdmin _) | .hasCommunity (.extendedGlobalAdminHigh _)
  | .hasCommunity (.extendedGlobalAdminLow _) | .hasCommunity (.extendedLocalAdmin _)
  | .hasSize _ | .matchAll _ | .matchAny _ | .not _ | .regex _ _ | .reference _ =>
    simp [csmeVal] at h

theorem ref_eval (cctx : CommunityContext) (C : CommunitySet) (name : String)
    (e : CommunitySetMatchExpr) (b : Bool) (h : cctx.config.communitySetMatchExprs.find? name = some e)
    (hb : csmeVal C.contains e = some b) :
    CommunitySetMatchExpr.eval cctx policyFuel (.reference name) C = .ok b := by
  show CommunitySetMatchExpr.eval cctx (255 + 1) _ C = _
  rw [CommunitySetMatchExpr.eval]
  simp only [h]
  exact csme_eval cctx C 252 e b hb

theorem input_eval (cctx : CommunityContext) :
    CommunitySetExpr.eval cctx policyFuel .input = .ok cctx.input := by
  show CommunitySetExpr.eval cctx (255 + 1) _ = _
  rw [CommunitySetExpr.eval]; rfl

theorem guard_eval (cfg : Configuration) (ctx : Context) (hctx : CtxOk cfg ctx) (pv : String → Bool) (s : State)
    (hs : StOk s) (g : Guard) (b : Bool)
    (hg : guardVal cfg ctx.original.communities.contains pv g = some b)
    (hpfx : ∀ name l, cfg.routeFilterLists.find? name = some l → l.permits ctx.original.network = pv name)
    (f : Nat) : ((eval (f + 1) g.toExpr).run ctx).run s = .ok ({ value := b }, s) := by
  cases g with
  | comm name =>
    simp only [guardVal, Option.bind_eq_some_iff] at hg
    obtain ⟨e, he, hb⟩ := hg
    have hev := ref_eval { config := ctx.config, input := ctx.original.communities }
      ctx.original.communities name e b (by rw [hctx.config]; exact he) hb
    msimp [Guard.toExpr, eval, communityContext, readCommunities, hctx.noOutAttrs, hs.noRead,
      input_eval, hev]
  | pfx name =>
    simp only [guardVal] at hg
    split at hg
    · rename_i hl
      simp only [Option.some.injEq] at hg; subst hg
      obtain ⟨l, hl'⟩ := Option.isSome_iff_exists.mp hl
      msimp [Guard.toExpr, eval, hctx.config, hl', hpfx name l (hctx.config ▸ hl')]
    · simp at hg

theorem exec_traceable (ctx : Context) (s : State) (inner : Array Statement) (f : Nat) :
    ((exec (f + 1) (.traceable inner)).run ctx).run s =
      match ((execAll f inner).run ctx).run s with
      | .error e => .error e
      | .ok (some r, s') => .ok (r, s')
      | .ok (none, s') => .ok ({ fallThrough := true }, s') := by
  msimp [exec]
  cases h : execAll f inner ctx s with
  | error e => rfl
  | ok v => obtain ⟨r, s'⟩ := v; cases r <;> rfl

theorem exec_ifThen (ctx : Context) (s : State) (g : BooleanExpr) (ts fs : Array Statement) (f : Nat) :
    ((exec (f + 1) (.ifThen g ts fs)).run ctx).run s =
      match ((eval f g).run ctx).run s with
      | .error e => .error e
      | .ok (r, s1) => if r.exit then .ok (r, s1) else
        match ((execAll f (if r.value then ts else fs)).run ctx).run s1 with
        | .error e => .error e
        | .ok (some r, s') => .ok (r, s')
        | .ok (none, s') => .ok ({ fallThrough := true }, s') := by
  msimp [exec]
  cases h : eval f g ctx s with
  | error e => rfl
  | ok v =>
    obtain ⟨r, s1⟩ := v
    by_cases hx : r.exit = true
    · simp [hx]; rfl
    · simp [hx]
      simp only [ReaderT.bind, StateT.bind, bind, Except.bind]
      cases h2 : execAll f (if r.value = true then ts else fs) ctx s1 with
      | error e => simp [h2]
      | ok w => obtain ⟨o, s'⟩ := w; cases o <;> simp [h2] <;> rfl

theorem commsAfter_last (C : CommunitySet) (bgpSome : Bool) :
    ∀ (cur : CommunitySet) (sets : List SetOp), commsAfter C bgpSome cur sets =
      match lastComm sets with
      | none => cur
      | some L => if bgpSome then CommunitySet.ofArray (#[] ++ C.toArray ++ (CommunitySet.ofArray L).toArray) else cur
  | cur, [] => rfl
  | cur, .comm L :: rest => by
    simp only [commsAfter, lastComm]
    rw [commsAfter_last]
    cases h : lastComm rest <;> simp <;> cases bgpSome <;> simp
  | cur, .lp v :: rest => by simp only [commsAfter, lastComm]; exact commsAfter_last C bgpSome cur rest
  | cur, .metric v :: rest => by simp only [commsAfter, lastComm]; exact commsAfter_last C bgpSome cur rest

/-- The communities a fragment policy leaves, from `cur`. -/
def commsOut (C : CommunitySet) (bgpSome : Bool) (cur : CommunitySet) : Option (Array Community) → CommunitySet
  | none => cur
  | some L => if bgpSome then CommunitySet.ofArray (#[] ++ C.toArray ++ (CommunitySet.ofArray L).toArray) else cur

theorem body_exec (cfg : Configuration) (ctx : Context) (hctx : CtxOk cfg ctx) (pv : String → Bool)
    (hpfx : ∀ name l, cfg.routeFilterLists.find? name = some l → l.permits ctx.original.network = pv name) :
    ∀ (b : Body) (s : State), StOk s → ∀ (acc : Bool) (L : Option (Array Community)),
      absBody cfg ctx.original.communities.contains pv b = some (acc, L) →
      ∀ f, b.depth ≤ f →
      ∃ o', ((exec f b.toStmt).run ctx).run s = .ok ({ ret := true, value := acc }, { s with output := o' }) ∧
        Keeps s.output o' ∧
        o'.communities = commsOut ctx.original.communities s.output.bgp.isSome s.output.communities L
  | .final sets acc', s, hs, acc, L, habs, f, hf => by
    simp only [absBody, Option.some.injEq, Prod.mk.injEq] at habs
    obtain ⟨rfl, rfl⟩ := habs
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by simp [Body.depth] at hf; omega⟩
    obtain ⟨o', h, k, c⟩ := execAll_sets cfg ctx hctx acc' (g) sets s hs
    refine ⟨o', ?_, k, ?_⟩
    · have : ((sets.map SetOp.toStmt).toArray.push (Statement.static (if acc' then .returnTrue else .returnFalse))) =
          ((sets.map SetOp.toStmt) ++ [Statement.static (if acc' then .returnTrue else .returnFalse)]).toArray := by
        simp
      simp only [Body.toStmt]
      rw [this, exec_traceable, h]
    · rw [c, commsAfter_last]
      cases lastComm sets <;> rfl
  | .dflt, s, hs, acc, L, habs, f, hf => by
    simp only [absBody, Option.some.injEq, Prod.mk.injEq] at habs
    obtain ⟨rfl, rfl⟩ := habs
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Body.depth] at hf; omega⟩
    refine ⟨s.output, ?_, Keeps.refl _, rfl⟩
    have hl := hs.noLDA
    msimp [Body.toStmt, exec, staticStatement, hl]
    cases s; simp_all
  | .ite g t e, s, hs, acc, L, habs, f, hf => by
    simp only [absBody, Option.bind_eq_some_iff] at habs
    obtain ⟨v, hv, hb⟩ := habs
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 2 := ⟨f - 2, by simp [Body.depth] at hf; omega⟩
    have hge := guard_eval cfg ctx hctx pv s hs g v hv hpfx k
    cases v with
    | true =>
      simp only [↓reduceIte] at hb
      obtain ⟨o', h, kk, c⟩ := body_exec cfg ctx hctx pv hpfx t s hs acc L hb k
        (by simp [Body.depth] at hf; omega)
      refine ⟨o', ?_, kk, c⟩
      simp only [Body.toStmt]
      rw [exec_ifThen, hge]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (#[t.toStmt] : Array Statement) = [t.toStmt].toArray from rfl, execAll_cons, h]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨o', h, kk, c⟩ := body_exec cfg ctx hctx pv hpfx e s hs acc L hb k
        (by simp [Body.depth] at hf; omega)
      refine ⟨o', ?_, kk, c⟩
      simp only [Body.toStmt]
      rw [exec_ifThen, hge]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (#[e.toStmt] : Array Statement) = [e.toStmt].toArray from rfl, execAll_cons, h]
      rfl
theorem callPolicy_single (ctx : Context) (s : State) (name : String) (st : Statement) (f : Nat) :
    ((callPolicy (f + 1) ⟨name, #[st]⟩).run ctx).run s =
      match ((exec f st).run ctx).run s with
      | .error e => .error e
      | .ok (r, s') => if r.exit then .ok (r, s') else if r.ret then .ok ({ r with ret := false }, s')
          else .ok ({ fallThrough := true, value := s'.defaultAction }, s') := by
  msimp [callPolicy]
  cases h : exec f st ctx s with
  | error e => rfl
  | ok v =>
    obtain ⟨r, s'⟩ := v
    by_cases hx : r.exit = true
    · simp [hx]; rfl
    · by_cases hr : r.ret = true
      · simp [hx, hr]; rfl
      · simp [hx, hr]; rfl

theorem process_rm (cfg : Configuration) (ctx : Context) (hctx : CtxOk cfg ctx) (pv : String → Bool)
    (hpfx : ∀ name l, cfg.routeFilterLists.find? name = some l → l.permits ctx.original.network = pv name)
    (name : String) (b : Body) (o : Route) (acc : Bool) (L : Option (Array Community))
    (habs : absBody cfg ctx.original.communities.contains pv b = some (acc, L))
    (hd : b.depth ≤ 255) :
    ∃ o', process ctx ⟨name, #[b.toStmt]⟩ o = .ok ⟨acc, o'⟩ ∧ Keeps o o' ∧
      o'.communities = commsOut ctx.original.communities o.bgp.isSome o.communities L := by
  obtain ⟨o', h, k, c⟩ := body_exec cfg ctx hctx pv hpfx b { output := o } ⟨rfl, rfl, rfl⟩ acc L habs 255 hd
  refine ⟨o', ?_, k, c⟩
  unfold process
  rw [show policyFuel = 255 + 1 from rfl]
  simp only [bind, Except.bind]
  rw [callPolicy_single, h]
  simp [pure, Except.pure]

theorem exec_static_rt (ctx : Context) (s : State) (f : Nat) :
    ((exec (f + 1) (.static .returnTrue)).run ctx).run s = .ok ({ ret := true, value := true }, s) := by
  msimp [exec, staticStatement]

theorem execAll_acc (ctx : Context) (s : State) (f : Nat) :
    ((execAll (f + 2) #[Statement.static .exitAccept]).run ctx).run s =
      .ok (some { exit := true, value := true }, s) := by
  msimp [execAll, exec, staticStatement]

theorem execAll_rej (ctx : Context) (s : State) (f : Nat) :
    ((execAll (f + 2) #[Statement.static .exitReject]).run ctx).run s =
      .ok (some { exit := true, value := false }, s) := by
  msimp [execAll, exec, staticStatement]

theorem eval_call (ctx : Context) (s : State) (name : String) (p : RoutingPolicy) (f : Nat)
    (hp : ctx.config.routingPolicies.find? name = some p) :
    ((eval (f + 1) (.call name)).run ctx).run s =
      match ((callPolicy f p).run ctx).run { s with callExprContext := true } with
      | .error e => .error e
      | .ok (r, s') => .ok ({ r with ret := false },
          { s' with callExprContext := s.callExprContext, localDefaultAction := s.localDefaultAction }) := by
  msimp [eval, lookupPolicy, hp]
  cases h : callPolicy f p ctx { s with callExprContext := true } with
  | error e => rfl
  | ok v => obtain ⟨r, s'⟩ := v; rfl

theorem eval_conj2 (ctx : Context) (s : State) (a b : BooleanExpr) (f : Nat) :
    ((eval (f + 1) (.conjunction #[a, b])).run ctx).run s =
      match ((eval f a).run ctx).run s with
      | .error e => .error e
      | .ok (r, s1) => if r.exit then .ok (r, s1) else if !r.value then .ok ({ r with ret := false }, s1) else
        match ((eval f b).run ctx).run s1 with
        | .error e => .error e
        | .ok (r2, s2) => if r2.exit then .ok (r2, s2) else if !r2.value then .ok ({ r2 with ret := false }, s2)
            else .ok ({ value := true }, s2) := by
  msimp [eval]
  cases h : eval f a ctx s with
  | error e => rfl
  | ok v =>
    obtain ⟨r, s1⟩ := v
    by_cases hx : r.exit = true
    · simp [hx]; rfl
    · by_cases hv : r.value = true
      · simp [hx, hv]
        simp only [ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, bind, Except.bind, pure, Except.pure]
        cases h2 : eval f b ctx s1 with
        | error e => simp [h2]
        | ok w =>
          obtain ⟨r2, s2⟩ := w
          by_cases hx2 : r2.exit = true
          · simp [h2, hx2]; rfl
          · by_cases hv2 : r2.value = true
            · simp [h2, hx2, hv2]; rfl
            · simp [h2, hx2, hv2]; rfl
      · simp [hx, hv]; rfl

/-- The statement of a peer export policy: the common export policy, then the route map. -/
def wrapperStmt (common rm : String) : Statement :=
  .ifThen (.conjunction #[.call common, .call rm]) #[.static .exitAccept] #[.static .exitReject]

theorem process_wrapper (cfg : Configuration) (ctx : Context) (hctx : CtxOk cfg ctx) (pv : String → Bool)
    (hpfx : ∀ name l, cfg.routeFilterLists.find? name = some l → l.permits ctx.original.network = pv name)
    (name common rm cname rname : String) (b : Body) (o : Route) (acc : Bool) (L : Option (Array Community))
    (hc : cfg.routingPolicies.find? common = some ⟨cname, #[.static .returnTrue]⟩)
    (hr : cfg.routingPolicies.find? rm = some ⟨rname, #[b.toStmt]⟩)
    (habs : absBody cfg ctx.original.communities.contains pv b = some (acc, L))
    (hd : b.depth ≤ 251) :
    ∃ o', process ctx ⟨name, #[wrapperStmt common rm]⟩ o = .ok ⟨acc, o'⟩ ∧ Keeps o o' ∧
      o'.communities = commsOut ctx.original.communities o.bgp.isSome o.communities L := by
  have hc' : ctx.config.routingPolicies.find? common = some ⟨cname, #[.static .returnTrue]⟩ := by
    rw [hctx.config]; exact hc
  have hr' : ctx.config.routingPolicies.find? rm = some ⟨rname, #[b.toStmt]⟩ := by
    rw [hctx.config]; exact hr
  obtain ⟨o', h, k, c⟩ := body_exec cfg ctx hctx pv hpfx b { output := o, callExprContext := true } ⟨rfl, rfl, rfl⟩
    acc L habs 251 hd
  refine ⟨o', ?_, k, c⟩
  unfold process
  rw [show policyFuel = 255 + 1 from rfl]
  simp only [bind, Except.bind]
  rw [callPolicy_single, wrapperStmt, exec_ifThen, eval_conj2, eval_call _ _ _ _ _ hc', callPolicy_single]
  have hret : ((exec 251 (.static .returnTrue)).run ctx).run { output := o, callExprContext := true } =
      .ok ({ ret := true, value := true }, { output := o, callExprContext := true }) := by
    have := exec_static_rt ctx { output := o, callExprContext := true } 250
    exact this
  simp only [hret]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  rw [eval_call _ _ _ _ _ hr', callPolicy_single]
  simp only [h]
  have ha := execAll_acc ctx { output := o' } 252
  have hj := execAll_rej ctx { output := o' } 252
  cases acc <;> simp [ha, hj, pure, Except.pure]
end FatTree.Exits.K20.Trial
