import LeanBatfish
import experiments.fattree.runs.trial.Comm

/-!
# Policies on routes that agree on the communities they look at

Two runs of the policy interpreter, on routes that agree on the membership of the
communities in `M` (and on the networks' membership in the configuration's route-filter
lists), take the same branches, when the policies are in a fragment (`okS`, `okE`) that reads
nothing else of the route: they accept or reject alike, and their outputs again agree on `M`.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Policy

variable (M : List Community) (Q : AsPath → AsPath → Prop)

/-- Two community sets agree on the communities of `M`. -/
def CommEq (a b : CommunitySet) : Prop := ∀ c ∈ M, a.contains c = b.contains c

/-- What two routes have in common. -/
structure RRel (r1 r2 : Route) : Prop where
  bgp : r1.bgp.isSome = r2.bgp.isSome
  comm : CommEq M r1.communities r2.communities
  nh : r1.nextHop = r2.nextHop
  gen : r1.generated = r2.generated
  nr : r1.nonRouting = r2.nonRouting
  ap : Q r1.asPath r2.asPath

/-- Two policy contexts that differ in their original route only, which agree on `M`. -/
structure CRel (cfg : Configuration) (c1 c2 : Context) : Prop where
  cfg1 : c1.config = cfg
  cfg2 : c2.config = cfg
  dir : c1.direction = c2.direction
  uoa1 : c1.useOutputAttributes = false
  uoa2 : c2.useOutputAttributes = false
  ses : c1.session = c2.session
  kind1 : c1.outputKind = .bgp
  kind2 : c2.outputKind = .bgp
  comm : CommEq M c1.original.communities c2.original.communities
  net : ∀ name l, cfg.routeFilterLists.find? name = some l →
    l.permits c1.original.network = l.permits c2.original.network

/-- Two interpreter states that differ in their output route only, which agree on `M`. -/
structure SRel (s1 s2 : State) : Prop where
  out : RRel M Q s1.output s2.output
  inter1 : s1.intermediate = none
  inter2 : s2.intermediate = none
  da : s1.defaultAction = s2.defaultAction
  lda : s1.localDefaultAction = s2.localDefaultAction
  dp : s1.defaultPolicy = s2.defaultPolicy
  cec : s1.callExprContext = s2.callExprContext
  csc : s1.callStatementContext = s2.callStatementContext
  rfi1 : s1.readFromIntermediate = false
  rfi2 : s2.readFromIntermediate = false
  wti1 : s1.writeToIntermediate = false
  wti2 : s2.writeToIntermediate = false
  tes : s1.tagExplicitlySet = s2.tagExplicitlySet
  sup : s1.suppressed = s2.suppressed
  err : s1.error = s2.error

/-- Two outcomes agree: both fail, or both succeed with related values and states. -/
def Agree {α β : Type} (R : α → β → Prop) : Except String (α × State) → Except String (β × State) → Prop
  | .ok (a1, t1), .ok (a2, t2) => R a1 a2 ∧ SRel M Q t1 t2
  | .error _, .error _ => True
  | _, _ => False

/-- Two computations agree from related contexts and states. -/
def SimR {α β : Type} (cfg : Configuration) (R : α → β → Prop) (x : PolicyM α) (y : PolicyM β) :
    Prop :=
  ∀ c1 c2 s1 s2, CRel M cfg c1 c2 → SRel M Q s1 s2 → Agree M Q R (x c1 s1) (y c2 s2)

/-- A computation agrees with itself, with equal values. -/
abbrev Sim {α : Type} (cfg : Configuration) (x : PolicyM α) : Prop := SimR M Q cfg Eq x x

variable {M} {Q}

theorem run_bind {α β : Type} (x : PolicyM α) (f : α → PolicyM β) (c : Context) (s : State) :
    (x >>= f) c s = (x c s >>= fun p => f p.1 c p.2) := rfl

theorem simR_pure {α β : Type} {cfg : Configuration} {R : α → β → Prop} {a : α} {b : β}
    (h : R a b) : SimR M Q cfg R (pure a) (pure b) :=
  fun _ _ _ _ _ hs => ⟨h, hs⟩

theorem simR_bind {α β γ δ : Type} {cfg : Configuration} {R : α → β → Prop}
    {R' : γ → δ → Prop} {x : PolicyM α} {y : PolicyM β} {f : α → PolicyM γ} {g : β → PolicyM δ}
    (hxy : SimR M Q cfg R x y) (hfg : ∀ a b, R a b → SimR M Q cfg R' (f a) (g b)) :
    SimR M Q cfg R' (x >>= f) (y >>= g) := by
  intro c1 c2 s1 s2 hc hs
  rw [run_bind, run_bind]
  have h := hxy c1 c2 s1 s2 hc hs
  revert h
  cases x c1 s1 with
  | error e1 =>
    cases y c2 s2 with
    | error e2 => intro _; trivial
    | ok q => intro h; cases h
  | ok p =>
    cases y c2 s2 with
    | error e2 => intro h; cases h
    | ok q =>
      intro h
      exact hfg p.1 q.1 h.1 c1 c2 p.2 q.2 hc h.2

theorem sim_bind {α γ : Type} {cfg : Configuration} {x : PolicyM α} {f : α → PolicyM γ}
    (hx : Sim M Q cfg x) (hf : ∀ a, Sim M Q cfg (f a)) : Sim M Q cfg (x >>= f) :=
  simR_bind hx fun a _ h => h ▸ hf a

theorem sim_pure {α : Type} {cfg : Configuration} (a : α) : Sim M Q cfg (pure a) :=
  simR_pure rfl

theorem simR_get {cfg : Configuration} : SimR M Q cfg (SRel M Q) get get :=
  fun _ _ _ _ _ hs => ⟨hs, hs⟩

theorem simR_read {cfg : Configuration} : SimR M Q cfg (CRel M cfg) read read :=
  fun _ _ _ _ hc hs => ⟨hc, hs⟩

theorem sim_modify {cfg : Configuration} {f : State → State}
    (hf : ∀ s1 s2, SRel M Q s1 s2 → SRel M Q (f s1) (f s2)) : Sim M Q cfg (modify f) :=
  fun _ _ s1 s2 _ hs => ⟨rfl, hf s1 s2 hs⟩

theorem sim_throw {α : Type} {cfg : Configuration} (e : String) :
    Sim M Q cfg (throw e : PolicyM α) :=
  fun _ _ _ _ _ _ => trivial

theorem sim_liftEval {α : Type} {cfg : Configuration} (x : EvalM α) : Sim M Q cfg (liftEval x) := by
  intro c1 c2 s1 s2 _ hs
  cases x with
  | error e => trivial
  | ok a => exact ⟨rfl, hs⟩

theorem simR_liftEval₂ {α : Type} {cfg : Configuration} {x y : EvalM α} (h : x = y) :
    SimR M Q cfg Eq (liftEval x) (liftEval y) := by
  subst h; exact sim_liftEval x

theorem sim_ite {α : Type} {cfg : Configuration} {c : Prop} [Decidable c] {x y : PolicyM α}
    (hx : c → Sim M Q cfg x) (hy : ¬ c → Sim M Q cfg y) : Sim M Q cfg (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem sim_forIn_list {α β : Type} {cfg : Configuration} (l : List α)
    (f : α → β → PolicyM (ForInStep β)) (hf : ∀ a ∈ l, ∀ b, Sim M Q cfg (f a b)) :
    ∀ b, Sim M Q cfg (forIn l b f) := by
  induction l with
  | nil => intro b; exact sim_pure b
  | cons a l ih =>
    intro b
    rw [List.forIn_cons]
    refine sim_bind (hf a (by simp) b) fun r => ?_
    cases r with
    | done b' => exact sim_pure b'
    | yield b' => exact ih (fun a ha => hf a (by simp [ha])) b'

theorem sim_forIn {α β : Type} {cfg : Configuration} (xs : Array α)
    (f : α → β → PolicyM (ForInStep β)) (hf : ∀ a ∈ xs, ∀ b, Sim M Q cfg (f a b)) (b : β) :
    Sim M Q cfg (forIn xs b f) := by
  rw [← Array.forIn_toList]
  exact sim_forIn_list xs.toList f (fun a ha => hf a (Array.mem_toList_iff.mp ha)) b

theorem sim_modify₂ {cfg : Configuration} {f g : State → State}
    (hf : ∀ s1 s2, SRel M Q s1 s2 → SRel M Q (f s1) (g s2)) : SimR M Q cfg Eq (modify f) (modify g) :=
  fun _ _ s1 s2 _ hs => ⟨rfl, hf s1 s2 hs⟩

/-! ## The fragment -/

variable (M)

/-- The static statements of the fragment. -/
def okStatic : StaticStatementType → Bool
  | .returnTrue | .returnFalse | .exitAccept | .exitReject | .returnLocalDefaultAction => true
  | _ => false

/-- Community-set matches that only test communities of `M`. -/
def okM (cfg : Configuration) : Nat → CommunitySetMatchExpr → Bool
  | 0, _ => false
  | _ + 1, .hasCommunity (.is c) => decide (c ∈ M)
  | d + 1, .acl lines => lines.all fun l => okM cfg d l.2
  | d + 1, .reference name =>
    match cfg.communitySetMatchExprs.find? name with
    | some e => okM cfg d e
    | none => false
  | _, _ => false

/-- `union [input, literal L]`: add the communities `L`. -/
def addedLiteral : CommunitySetExpr → Option (Array Community)
  | .union es =>
    match es.toList with
    | [.input, .literal L] => some L
    | _ => none
  | _ => none

mutual

/-- Statements of the fragment. -/
def okS (cfg : Configuration) : Nat → Statement → Bool
  | 0, _ => false
  | _ + 1, .static t => okStatic t
  | d + 1, .ifThen g ts fs => okE cfg d g && ts.all (okS cfg d) && fs.all (okS cfg d)
  | d + 1, .traceable inner => inner.all (okS cfg d)
  | _ + 1, .setMetric (.literal _) => true
  | _ + 1, .setLocalPreference (.literal _) => true
  | _ + 1, .setCommunities e => (addedLiteral e).isSome
  | _, _ => false

/-- Boolean expressions of the fragment. -/
def okE (cfg : Configuration) : Nat → BooleanExpr → Bool
  | 0, _ => false
  | d + 1, .call name =>
    match cfg.routingPolicies.find? name with
    | some p => p.statements.all (okS cfg d)
    | none => true
  | d + 1, .conjunction es => es.all (okE cfg d)
  | _ + 1, .matchCommunities .input me => okM M cfg 16 me
  | _ + 1, .matchPrefixSet (.named _) => true
  | _, _ => false

end

variable {M}

theorem anyM_is (cs : CommunitySet) (ctx : CommunityContext) (f : Nat) (c : Community) :
    cs.toArray.anyM (fun c' => CommunityMatchExpr.eval ctx (f + 1) (.is c) c') =
      (pure (cs.contains c) : EvalM Bool) := by
  simp only [CommunityMatchExpr.eval, CommunitySet.contains]
  rw [Array.anyM_pure]
  congr 1
  rw [Array.contains_eq_any_beq]
  congr; funext x; exact BEq.comm

theorem forIn_congr_list {m : Type → Type} [Monad m] {α β : Type} (l : List α) (f g : α → β → m (ForInStep β))
    (h : ∀ a ∈ l, ∀ b, f a b = g a b) (b : β) : forIn l b f = forIn l b g := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons]
    rw [h a (by simp) b]
    congr 1
    funext r
    cases r with
    | done => rfl
    | yield b' => exact ih (fun a ha => h a (by simp [ha])) b'

theorem forIn_congr_array {m : Type → Type} [Monad m] {α β : Type} (xs : Array α)
    (f g : α → β → m (ForInStep β)) (h : ∀ a ∈ xs, ∀ b, f a b = g a b) (b : β) :
    forIn xs b f = forIn xs b g := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact forIn_congr_list _ f g (fun a ha => h a (Array.mem_toList_iff.mp ha)) b

theorem okM_eval {cfg : Configuration} : ∀ fuel d e, okM M cfg d e = true → d < fuel →
    ∀ (ctx1 ctx2 : CommunityContext), ctx1.config = cfg → ctx2.config = cfg →
    ∀ s1 s2, CommEq M s1 s2 → e.eval ctx1 fuel s1 = e.eval ctx2 fuel s2 := by
  intro fuel
  induction fuel with
  | zero => intro d e _ hd; omega
  | succ f ih =>
    intro d e hok hd ctx1 ctx2 h1 h2 s1 s2 hs
    cases d with
    | zero => simp [okM] at hok
    | succ d =>
      cases e with
      | hasCommunity m =>
        cases m
        case is c =>
          simp only [okM] at hok
          obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          simp only [CommunitySetMatchExpr.eval]
          rw [anyM_is, anyM_is, hs c (by simpa using hok)]
        all_goals simp [okM] at hok
      | acl lines =>
        simp only [okM, Array.all_eq_true'] at hok
        simp only [CommunitySetMatchExpr.eval]
        congr 1
        apply forIn_congr_array
        intro ⟨action, e⟩ hmem b
        simp only
        rw [ih d e (hok _ hmem) (by omega) ctx1 ctx2 h1 h2 s1 s2 hs]
      | reference name =>
        simp only [okM] at hok
        simp only [CommunitySetMatchExpr.eval, h1, h2]
        split
        · rename_i e he
          rw [he] at hok
          exact ih d e hok (by omega) ctx1 ctx2 h1 h2 s1 s2 hs
        · rfl
      | _ => simp [okM] at hok

/-! ## The leaves -/

theorem sim_static {cfg : Configuration} (t : StaticStatementType) (h : okStatic t = true) :
    Sim M Q cfg (staticStatement t) := by
  cases t <;> simp only [okStatic, Bool.false_eq_true] at h <;> simp only [staticStatement]
  all_goals first
    | exact sim_pure _
    | exact simR_bind simR_get (fun s1 s2 h => simR_pure (by rw [h.lda]))

theorem rrel_metric {r1 r2 : Route} (h : RRel M Q r1 r2) (v : Nat) :
    RRel M Q { r1 with metric := v } { r2 with metric := v } :=
  ⟨h.bgp, h.comm, h.nh, h.gen, h.nr, h.ap⟩

theorem srel_write {s1 s2 : State} (h : SRel M Q s1 s2) (f g : Route → Route)
    (hf : ∀ r1 r2, RRel M Q r1 r2 → RRel M Q (f r1) (g r2)) :
    SRel M Q { s1 with output := f s1.output
                       intermediate := if s1.writeToIntermediate then s1.intermediate.map f
                         else s1.intermediate }
      { s2 with output := g s2.output
                intermediate := if s2.writeToIntermediate then s2.intermediate.map g
                  else s2.intermediate } := by
  obtain ⟨ho, hi1, hi2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨hf _ _ ho, by simp [hi1, h10], by simp [hi2, h11], h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14⟩

theorem simR_write {cfg : Configuration} (f g : Route → Route)
    (hf : ∀ r1 r2, RRel M Q r1 r2 → RRel M Q (f r1) (g r2)) : SimR M Q cfg Eq (write f) (write g) :=
  sim_modify₂ fun _ _ h => srel_write h f g hf

theorem asPath_modifyBgp (r : Route) (f : BgpAttrs → BgpAttrs)
    (hf : ∀ a, (f a).asPath = a.asPath) : (r.modifyBgp f).asPath = r.asPath := by
  cases h : r.bgp <;> simp [Route.modifyBgp, Route.asPath, h, hf]

theorem rrel_modifyBgp {r1 r2 : Route} (h : RRel M Q r1 r2) (f : BgpAttrs → BgpAttrs)
    (hf : ∀ a, (f a).communities = a.communities) (hfp : ∀ a, (f a).asPath = a.asPath) :
    RRel M Q (r1.modifyBgp f) (r2.modifyBgp f) := by
  obtain ⟨hb, hc, hn, hg, hr, hap⟩ := h
  refine ⟨by simpa [Route.modifyBgp] using hb, ?_, hn, hg, hr, ?_⟩
  · intro c hcM
    have := hc c hcM
    cases h1 : r1.bgp <;> cases h2 : r2.bgp <;>
      simp_all [Route.modifyBgp, Route.communities]
  · rw [asPath_modifyBgp _ _ hfp, asPath_modifyBgp _ _ hfp]; exact hap

theorem rrel_setComms {r1 r2 : Route} (h : RRel M Q r1 r2) {cs1 cs2 : CommunitySet}
    (hcs : CommEq M cs1 cs2) :
    RRel M Q (r1.modifyBgp ({ · with communities := cs1 }))
      (r2.modifyBgp ({ · with communities := cs2 })) := by
  obtain ⟨hb, hc, hn, hg, hr, hap⟩ := h
  refine ⟨by simpa [Route.modifyBgp] using hb, ?_, hn, hg, hr, ?_⟩
  · intro c hcM
    have := hc c hcM
    have := hcs c hcM
    cases h1 : r1.bgp <;> cases h2 : r2.bgp <;>
      simp_all [Route.modifyBgp, Route.communities]
  · rw [asPath_modifyBgp _ (fun x => { x with communities := cs1 }) (fun _ => rfl),
      asPath_modifyBgp _ (fun x => { x with communities := cs2 }) (fun _ => rfl)]; exact hap

theorem simR_writeBgp {cfg : Configuration} (f g : BgpAttrs → BgpAttrs)
    (hfg : ∀ r1 r2, RRel M Q r1 r2 → RRel M Q (r1.modifyBgp f) (r2.modifyBgp g)) :
    SimR M Q cfg Eq (writeBgp f) (writeBgp g) := by
  unfold writeBgp
  refine simR_bind simR_read fun c1 c2 hc => ?_
  rw [hc.kind1, hc.kind2]
  simp only [OutputKind.hasBgpAttributes, ite_true]
  exact simR_write _ _ hfg

theorem sim_writeBgp {cfg : Configuration} (f : BgpAttrs → BgpAttrs)
    (hf : ∀ a, (f a).communities = a.communities) (hfp : ∀ a, (f a).asPath = a.asPath) :
    Sim M Q cfg (writeBgp f) :=
  simR_writeBgp f f fun _ _ h => rrel_modifyBgp h f hf hfp

/-- What community expressions read, in two related runs. -/
def CCRel (cfg : Configuration) (a b : CommunityContext) : Prop :=
  a.config = cfg ∧ b.config = cfg ∧ CommEq M a.input b.input

theorem simR_readCommunities {cfg : Configuration} :
    SimR M Q cfg (CommEq M) readCommunities readCommunities := by
  unfold readCommunities
  refine simR_bind simR_read fun c1 c2 hc => ?_
  rw [hc.uoa1, hc.uoa2]
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  refine simR_bind simR_get fun s1 s2 hs => ?_
  rw [hs.rfi1, hs.rfi2]
  exact simR_pure hc.comm

theorem simR_communityContext {cfg : Configuration} :
    SimR M Q cfg (CCRel (M := M) cfg) communityContext communityContext := by
  unfold communityContext
  refine simR_bind simR_read fun c1 c2 hc => ?_
  refine simR_bind simR_readCommunities fun i1 i2 hi => ?_
  exact simR_pure ⟨hc.cfg1, hc.cfg2, hi⟩

theorem eval_input (ctx : CommunityContext) (f : Nat) :
    CommunitySetExpr.eval ctx (f + 1) .input = .ok ctx.input := by
  rw [CommunitySetExpr.eval]; rfl

theorem eval_literal (ctx : CommunityContext) (f : Nat) (L : Array Community) :
    CommunitySetExpr.eval ctx (f + 1) (.literal L) = .ok (.ofArray L) := by
  rw [CommunitySetExpr.eval]; rfl

theorem eval_added (ctx : CommunityContext) (L : Array Community) :
    CommunitySetExpr.eval ctx policyFuel (.union ⟨[.input, .literal L]⟩) =
      .ok (CommunitySet.ofArray (#[] ++ ctx.input.toArray ++ (CommunitySet.ofArray L).toArray)) := by
  rw [show policyFuel = 255 + 1 from rfl, CommunitySetExpr.eval]
  simp only [List.mapM_toArray]
  rw [show (255 : Nat) = 254 + 1 from rfl]
  rw [List.mapM_cons, List.mapM_cons, List.mapM_nil, eval_input, eval_literal]
  rfl

theorem addedLiteral_some {e : CommunitySetExpr} {L : Array Community}
    (h : addedLiteral e = some L) : e = .union ⟨[.input, .literal L]⟩ := by
  unfold addedLiteral at h
  split at h
  · rename_i es
    split at h
    · rename_i heq
      cases es; simp_all
    · cases h
  · cases h

theorem sim_setCommunities {cfg : Configuration} (fuel : Nat) (e : CommunitySetExpr)
    (h : (addedLiteral e).isSome = true) : Sim M Q cfg (exec (fuel + 1) (.setCommunities e)) := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp h
  rw [addedLiteral_some hL]
  simp only [exec]
  refine simR_bind simR_read fun c1 c2 hc => ?_
  rw [hc.kind1, hc.kind2]
  simp only [OutputKind.hasBgpAttributes, ite_true]
  refine simR_bind simR_communityContext fun cc1 cc2 hcc => ?_
  refine simR_bind (R := CommEq M) ?_ fun cs1 cs2 hcs =>
    simR_bind (simR_writeBgp _ _ fun _ _ h => rrel_setComms h hcs) fun _ _ _ => simR_pure rfl
  intro c1 c2 s1 s2 _ hs
  rw [eval_added, eval_added]
  refine ⟨?_, hs⟩
  intro c hcM
  simp only [contains_ofArray, Array.contains_append]
  have := hcc.2.2 c hcM
  simp only [CommunitySet.contains] at this
  rw [this]

theorem simR_liftOk {α β : Type} {cfg : Configuration} {R : α → β → Prop} {a : α} {b : β}
    (h : R a b) : SimR M Q cfg R (liftEval (.ok a)) (liftEval (.ok b)) :=
  fun _ _ _ _ _ hs => ⟨h, hs⟩

theorem sim_matchCommunities {cfg : Configuration} (fuel : Nat) (me : CommunitySetMatchExpr)
    (h : okM M cfg 16 me = true) : Sim M Q cfg (eval (fuel + 1) (.matchCommunities .input me)) := by
  simp only [eval]
  refine simR_bind simR_communityContext fun cc1 cc2 hcc => ?_
  rw [show policyFuel = 255 + 1 from rfl, eval_input, eval_input]
  refine simR_bind (simR_liftOk hcc.2.2) fun s1 s2 hs => ?_
  refine simR_bind (simR_liftEval₂ (okM_eval _ 16 me h (by omega) cc1 cc2 hcc.1 hcc.2.1 s1 s2 hs))
    fun v1 v2 hv => simR_pure (by rw [hv])

theorem sim_matchPrefixSet {cfg : Configuration} (fuel : Nat) (name : String) :
    Sim M Q cfg (eval (fuel + 1) (.matchPrefixSet (.named name))) := by
  simp only [eval]
  refine simR_bind simR_read fun c1 c2 hc => ?_
  simp only [hc.cfg1, hc.cfg2]
  split
  · rename_i l hl
    exact simR_pure (by rw [hc.net name l hl])
  · exact simR_bind (sim_modify₂ fun s1 s2 hs => ⟨hs.out, hs.inter1, hs.inter2, hs.da, hs.lda, hs.dp,
      hs.cec, hs.csc, hs.rfi1, hs.rfi2, hs.wti1, hs.wti2, hs.tes, hs.sup, rfl⟩) fun _ _ _ => simR_pure rfl

theorem sim_lookupPolicy {cfg : Configuration} (name : String) :
    SimR M Q cfg (fun a b => a = b ∧ a = cfg.routingPolicies.find? name) (lookupPolicy name)
      (lookupPolicy name) := by
  unfold lookupPolicy
  refine simR_bind simR_read fun c1 c2 hc => ?_
  exact simR_pure (by rw [hc.cfg1, hc.cfg2]; exact ⟨rfl, rfl⟩)

theorem sim_setMetric {cfg : Configuration} (fuel : Nat) (v : Int) :
    Sim M Q cfg (exec (fuel + 1) (.setMetric (.literal v))) := by
  simp only [exec, evalLong]
  refine sim_bind (sim_pure _) fun v => sim_bind (simR_write _ _ fun _ _ h => ?_) fun _ => sim_pure _
  exact ⟨h.bgp, h.comm, h.nh, h.gen, h.nr, h.ap⟩

theorem sim_setLocalPreference {cfg : Configuration} (fuel : Nat) (v : Int) :
    Sim M Q cfg (exec (fuel + 1) (.setLocalPreference (.literal v))) := by
  simp only [exec, evalLong]
  exact sim_bind (sim_pure _) fun v => sim_bind (sim_writeBgp _ (fun _ => rfl) (fun _ => rfl)) fun _ => sim_pure _

/-! ## The interpreter -/

theorem sim_all (cfg : Configuration) : ∀ fuel d,
    (∀ stmts : Array Statement, (∀ st ∈ stmts, okS M cfg d st = true) →
      Sim M Q cfg (execAll fuel stmts)) ∧
    (∀ p : RoutingPolicy, (∀ st ∈ p.statements, okS M cfg d st = true) →
      Sim M Q cfg (callPolicy fuel p)) ∧
    (∀ st, okS M cfg d st = true → Sim M Q cfg (exec fuel st)) ∧
    (∀ e, okE M cfg d e = true → Sim M Q cfg (eval fuel e)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
      simp only [execAll, callPolicy, exec, eval] <;> exact sim_throw _
  | succ fuel ih =>
    intro d
    refine ⟨fun stmts hok => ?_, fun p hok => ?_, fun st hok => ?_, fun e hok => ?_⟩
    · simp only [execAll]
      refine sim_bind (sim_forIn _ _ (fun st hst b => ?_) _) fun s => ?_
      · exact sim_bind ((ih d).2.2.1 st (hok st hst)) fun r => sim_ite (fun _ => sim_pure _)
          (fun _ => sim_pure _)
      · split <;> exact sim_pure _
    · simp only [callPolicy]
      refine sim_bind (sim_forIn _ _ (fun st hst b => ?_) _) fun s => ?_
      · exact sim_bind ((ih d).2.2.1 st (hok st hst)) fun r => sim_ite (fun _ => sim_pure _)
          (fun _ => sim_ite (fun _ => sim_pure _) (fun _ => sim_pure _))
      · split
        · exact sim_pure _
        · exact simR_bind simR_get fun s1 s2 hs => simR_pure (by rw [hs.da])
    · cases d with
      | zero => simp [okS] at hok
      | succ d =>
        cases st with
        | static t =>
          simp only [okS] at hok
          simp only [exec]
          exact sim_static t hok
        | ifThen g ts fs =>
          simp only [okS, Bool.and_eq_true, Array.all_eq_true'] at hok
          obtain ⟨⟨hg, hts⟩, hfs⟩ := hok
          simp only [exec]
          refine sim_bind ((ih d).2.2.2 g hg) fun r => sim_ite (fun _ => sim_pure _) fun _ => ?_
          refine sim_bind ((ih d).1 _ ?_) fun x => ?_
          · split
            · exact hts
            · exact hfs
          · split <;> exact sim_pure _
        | traceable inner =>
          simp only [okS, Array.all_eq_true'] at hok
          simp only [exec]
          exact sim_bind ((ih d).1 _ hok) fun x => by split <;> exact sim_pure _
        | setMetric e =>
          cases e <;> simp only [okS, Bool.false_eq_true] at hok
          exact sim_setMetric fuel _
        | setLocalPreference e =>
          cases e <;> simp only [okS, Bool.false_eq_true] at hok
          exact sim_setLocalPreference fuel _
        | setCommunities e =>
          simp only [okS] at hok
          exact sim_setCommunities fuel e hok
        | _ => simp [okS] at hok
    · cases d with
      | zero => simp [okE] at hok
      | succ d =>
        cases e with
        | call name =>
          simp only [okE] at hok
          simp only [eval]
          refine simR_bind (sim_lookupPolicy name) fun o1 o2 ho => ?_
          obtain ⟨rfl, ho⟩ := ho
          cases o1 with
          | none =>
            exact sim_bind (sim_modify fun s1 s2 hs => ⟨hs.out, hs.inter1, hs.inter2, hs.da, hs.lda,
              hs.dp, hs.cec, hs.csc, hs.rfi1, hs.rfi2, hs.wti1, hs.wti2, hs.tes, hs.sup, rfl⟩)
              fun _ => sim_pure _
          | some p =>
            rw [← ho] at hok
            simp only [Array.all_eq_true'] at hok
            refine simR_bind simR_get fun s1 s2 hs => ?_
            refine simR_bind (sim_modify fun t1 t2 ht => ⟨ht.out, ht.inter1, ht.inter2, ht.da,
              ht.lda, ht.dp, rfl, ht.csc, ht.rfi1, ht.rfi2, ht.wti1, ht.wti2, ht.tes, ht.sup,
              ht.err⟩) fun _ _ _ => ?_
            refine simR_bind ((ih d).2.1 p hok) fun r1 r2 hr => ?_
            refine simR_bind (sim_modify₂ fun t1 t2 ht => ⟨ht.out, ht.inter1, ht.inter2, ht.da,
              hs.lda, ht.dp, hs.cec, ht.csc, ht.rfi1, ht.rfi2, ht.wti1, ht.wti2, ht.tes, ht.sup,
              ht.err⟩) fun _ _ _ => ?_
            exact simR_pure (by rw [hr])
        | conjunction es =>
          simp only [okE, Array.all_eq_true'] at hok
          simp only [eval]
          refine sim_bind (sim_forIn _ _ (fun c hc b => ?_) _) fun s => ?_
          · exact sim_bind ((ih d).2.2.2 c (hok c hc)) fun r => sim_ite (fun _ => sim_pure _)
              (fun _ => sim_ite (fun _ => sim_pure _) (fun _ => sim_pure _))
          · split <;> exact sim_pure _
        | matchCommunities se me =>
          cases se <;> simp only [okE, Bool.false_eq_true] at hok
          exact sim_matchCommunities fuel me hok
        | matchPrefixSet ps =>
          cases ps <;> simp only [okE, Bool.false_eq_true] at hok
          exact sim_matchPrefixSet fuel _
        | _ => simp [okE] at hok

end FatTree.Trial
