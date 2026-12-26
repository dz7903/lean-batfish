import LeanBatfishLib

/-!
# Routing policies that never fail

The interpreter of routing policies fails where Batfish would throw: on undefined names, on
regexes it cannot parse, on expressions it does not support, when a policy chain falls through
before a default policy is set, and on a few attributes of the route (a metric too large to
match, an opaque extended community, a path without the AS asked for). A router's update keeps
its old state when one of its policies fails.

`callOkK` is a check computed on a policy and its configuration that rules all of these out:
it accepts the policy if it uses only constructs that cannot fail on any route, refers only to
defined names, parses its regexes, sets a default policy (from the list `D`) before any chain
can need it, and nests within the fuel. `process_okK` proves that such a policy never fails,
whatever the route.
-/

namespace LeanBatfish.Policy

open Std.Do

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

/-- The evaluation succeeds. -/
def OkK {α : Type} (x : EvalM α) : Prop := ∃ a, x = .ok a

theorem ok_pureK {α : Type} (a : α) : OkK (pure a : EvalM α) := ⟨a, rfl⟩

theorem ok_bindK {α β : Type} {x : EvalM α} {f : α → EvalM β} (hx : OkK x)
    (hf : ∀ a, x = .ok a → OkK (f a)) : OkK (x >>= f) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hf a ha
  exact ⟨b, by simp [ha, bind, Except.bind, hb]⟩

theorem ok_list_anyMK {α : Type} {xs : List α} {f : α → EvalM Bool} (h : ∀ y ∈ xs, OkK (f y)) :
    OkK (xs.anyM f) := by
  induction xs with
  | nil => exact ⟨false, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := h x (by simp)
    simp only [List.anyM, hb, bind, Except.bind]
    cases b
    · exact ih fun y hy => h y (by simp [hy])
    · exact ⟨true, rfl⟩

theorem ok_list_allMK {α : Type} {xs : List α} {f : α → EvalM Bool} (h : ∀ y ∈ xs, OkK (f y)) :
    OkK (xs.allM f) := by
  induction xs with
  | nil => exact ⟨true, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := h x (by simp)
    simp only [List.allM, hb, bind, Except.bind]
    cases b
    · exact ⟨false, rfl⟩
    · exact ih fun y hy => h y (by simp [hy])

theorem ok_list_mapMK {α β : Type} {xs : List α} {f : α → EvalM β} (h : ∀ y ∈ xs, OkK (f y)) :
    OkK (xs.mapM f) := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := h x (by simp)
    obtain ⟨bs, hbs⟩ := ih fun y hy => h y (by simp [hy])
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs, bind, Except.bind, pure, Except.pure]⟩

theorem ok_anyMK {α : Type} {xs : Array α} {f : α → EvalM Bool} (h : ∀ y ∈ xs, OkK (f y)) :
    OkK (xs.anyM f) := by
  rw [← Array.anyM_toList]
  exact ok_list_anyMK fun y hy => h y (Array.mem_toList_iff.mp hy)

theorem ok_allMK {α : Type} {xs : Array α} {f : α → EvalM Bool} (h : ∀ y ∈ xs, OkK (f y)) :
    OkK (xs.allM f) := by
  rw [← Array.allM_toList]
  exact ok_list_allMK fun y hy => h y (Array.mem_toList_iff.mp hy)

theorem ok_mapMK {α β : Type} {xs : Array α} {f : α → EvalM β} (h : ∀ y ∈ xs, OkK (f y)) :
    OkK (xs.mapM f) := by
  rw [Array.mapM_eq_mapM_toList]
  obtain ⟨bs, hbs⟩ := ok_list_mapMK (f := f) fun y hy => h y (Array.mem_toList_iff.mp hy)
  exact ⟨bs.toArray, by simp [hbs, Functor.map, Except.map]⟩

theorem ok_list_foldlMK {α β : Type} {xs : List α} {f : β → α → EvalM β}
    (h : ∀ b, ∀ y ∈ xs, OkK (f b y)) : ∀ init, OkK (xs.foldlM f init) := by
  induction xs with
  | nil => intro init; exact ⟨init, rfl⟩
  | cons x xs ih =>
    intro init
    obtain ⟨b, hb⟩ := h init x (by simp)
    simp only [List.foldlM_cons, hb, bind, Except.bind]
    exact ih (fun b y hy => h b y (by simp [hy])) b

theorem ok_filterMK {α : Type} {xs : Array α} {f : α → EvalM Bool} (h : ∀ y ∈ xs, OkK (f y)) :
    OkK (xs.filterM f) := by
  unfold Array.filterM
  rw [← Array.foldlM_toList]
  refine ok_list_foldlMK (fun b y hy => ?_) _
  exact ok_bindK (h y (Array.mem_toList_iff.mp hy)) fun a _ => by cases a <;> exact ok_pureK _

/-! ## Expressions that never fail -/

/-- The regex parses. -/
def regexOkK (re : String) : Bool :=
  match Regex.parse re with
  | .ok _ => true
  | .error _ => false

theorem regexFind_okK {re : String} (h : regexOkK re = true) (input : String) :
    OkK (regexFind re input) := by
  unfold regexOkK at h
  unfold regexFind
  split at h
  · rename_i r hr; rw [hr]; exact ok_pureK _
  · cases h

/-- A community match expression that cannot fail. -/
def cmOkK (c : Configuration) : Nat → CommunityMatchExpr → Bool
  | 0, _ => false
  | f + 1, e => match e with
    | .is _ | .allStandard | .allExtended | .allLarge | .standardHigh _ | .standardLow _
    | .routeTargetExtended | .siteOfOriginExtended | .vpnDistinguisherExtended
    | .opaqueExtended .. => true
    | .matchAll es | .matchAny es => es.all (cmOkK c f)
    | .not e => cmOkK c f e
    | .regex _ re => regexOkK re
    | .reference name =>
      match c.communityMatchExprs.find? name with
      | some e => cmOkK c f e
      | none => false
    | _ => false

/-- A community set expression that cannot fail. -/
def csOkK (c : Configuration) : Nat → CommunitySetExpr → Bool
  | 0, _ => false
  | f + 1, e => match e with
    | .input | .literal _ => true
    | .union es => es.all (csOkK c f)
    | .difference init crit => csOkK c f init && cmOkK c f crit
    | .exprReference name =>
      match c.communitySetExprs.find? name with
      | some e => csOkK c f e
      | none => false
    | .setReference name => (c.communitySets.find? name).isSome
    | .ofExprs _ => false

/-- A community set match expression that cannot fail. -/
def csmOkK (c : Configuration) : Nat → CommunitySetMatchExpr → Bool
  | 0, _ => false
  | f + 1, e => match e with
    | .hasCommunity m => cmOkK c f m
    | .hasSize _ => true
    | .matchAll es | .matchAny es => es.all (csmOkK c f)
    | .not e => csmOkK c f e
    | .regex _ re => regexOkK re
    | .reference name =>
      match c.communitySetMatchExprs.find? name with
      | some e => csmOkK c f e
      | none => false
    | .acl lines => lines.all fun l => csmOkK c f l.2

/-- An AS-path match expression that cannot fail. -/
def apmOkK (c : Configuration) : Nat → AsPathMatchExpr → Bool
  | 0, _ => false
  | f + 1, e => match e with
    | .regex r => regexOkK r
    | .any es => es.all (apmOkK c f)
    | .hasLength .. | .asSetsMatchingRanges .. => true
    | .reference name =>
      match c.asPathMatchExprs.find? name with
      | some e => apmOkK c f e
      | none => false

theorem community_okK (c : Configuration) : ∀ f,
    (∀ e (ctx : CommunityContext) x, ctx.config = c → cmOkK c f e = true →
      OkK (CommunityMatchExpr.eval ctx f e x)) ∧
    (∀ e (ctx : CommunityContext), ctx.config = c → csOkK c f e = true →
      OkK (CommunitySetExpr.eval ctx f e)) := by
  intro f
  induction f with
  | zero => exact ⟨fun _ _ _ _ h => by simp [cmOkK] at h, fun _ _ _ h => by simp [csOkK] at h⟩
  | succ f ih =>
    obtain ⟨ihm, ihs⟩ := ih
    refine ⟨fun e ctx x hc h => ?_, fun e ctx hc h => ?_⟩
    · cases e <;> simp only [cmOkK, Bool.false_eq_true] at h <;>
        simp only [CommunityMatchExpr.eval]
      all_goals first
        | exact ok_pureK _
        | exact ok_allMK fun y hy => ihm y ctx x hc (by simp only [Array.all_eq_true'] at h; exact h y hy)
        | exact ok_anyMK fun y hy => ihm y ctx x hc (by simp only [Array.all_eq_true'] at h; exact h y hy)
        | exact ok_bindK (ihm _ ctx x hc h) fun _ _ => ok_pureK _
        | exact regexFind_okK h _
        | (split <;> exact ok_pureK _)
        | skip
      · rename_i name
        rw [hc]
        split at h
        · rename_i e' he'; rw [he']; exact ihm e' ctx x hc h
        · cases h
    · cases e <;> simp only [csOkK, Bool.false_eq_true, Bool.and_eq_true] at h <;>
        simp only [CommunitySetExpr.eval]
      · exact ok_pureK _
      · exact ok_pureK _
      · rename_i es
        exact ok_bindK (ok_mapMK fun y hy => ihs y ctx hc
          (by simp only [Array.all_eq_true'] at h; exact h y hy)) fun _ _ => ok_pureK _
      · exact ok_bindK (ihs _ ctx hc h.1) fun s _ =>
          ok_bindK (ok_filterMK fun y _ => ok_bindK (ihm _ ctx y hc h.2) fun _ _ => ok_pureK _)
            fun _ _ => ok_pureK _
      · rw [hc]
        split at h
        · rename_i e' he'; rw [he']; exact ihs e' ctx hc h
        · cases h
      · rw [hc]
        cases hs : c.communitySets.find? _ with
        | none => rw [hs] at h; cases h
        | some cs => exact ok_pureK _

theorem csm_okK (c : Configuration) : ∀ f e (ctx : CommunityContext) s, ctx.config = c →
    csmOkK c f e = true → OkK (CommunitySetMatchExpr.eval ctx f e s) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ h; simp [csmOkK] at h
  | succ f ih =>
    intro e ctx s hc h
    cases e <;> simp only [csmOkK, Bool.false_eq_true] at h <;>
      simp only [CommunitySetMatchExpr.eval]
    all_goals first
      | exact ok_pureK _
      | exact ok_anyMK fun y _ => (community_okK c f).1 _ ctx y hc h
      | exact ok_allMK fun y hy => ih y ctx s hc (by simp only [Array.all_eq_true'] at h; exact h y hy)
      | exact ok_anyMK fun y hy => ih y ctx s hc (by simp only [Array.all_eq_true'] at h; exact h y hy)
      | exact ok_bindK (ih _ ctx s hc h) fun _ _ => ok_pureK _
      | exact regexFind_okK h _
      | skip
    · rw [hc]
      split at h
      · rename_i e' he'; rw [he']; exact ih e' ctx s hc h
      · cases h
    · rename_i lines
      rw [← Array.forIn_toList]
      refine ok_bind (ok_list_forIn (fun x hx b => ?_) _) fun _ _ => ?_
      · simp only [Array.all_eq_true'] at h
        refine ok_bind (ih x.2 ctx s hc (h x (Array.mem_toList_iff.mp hx))) fun v _ => ?_
        split <;> exact ok_pure _
      · split <;> exact ok_pure _

theorem apm_okK (c : Configuration) : ∀ f e p, apmOkK c f e = true →
    OkK (AsPathMatchExpr.eval c f e p) := by
  intro f
  induction f with
  | zero => intro _ _ h; simp [apmOkK] at h
  | succ f ih =>
    intro e p h
    cases e <;> simp only [apmOkK, Bool.false_eq_true] at h <;> simp only [AsPathMatchExpr.eval]
    · exact regexFind_okK h _
    · exact ok_anyMK fun y hy => ih y p (by simp only [Array.all_eq_true'] at h; exact h y hy)
    · exact ok_pureK _
    · split at h
      · rename_i e' he'; rw [he']; exact ih e' p h
      · cases h
    · exact ok_pureK _

/-- An AS-path access list whose regexes all parse. -/
def aplOkK (l : AsPathAccessList) : Bool := l.lines.all fun line => regexOkK line.regex

theorem ok_list_forInK {α β : Type} {xs : List α} {f : α → β → EvalM (ForInStep β)}
    (h : ∀ x ∈ xs, ∀ b, OkK (f x b)) : ∀ init, OkK (forIn xs init f) := by
  induction xs with
  | nil => intro init; exact ⟨init, rfl⟩
  | cons x xs ih =>
    intro init
    rw [List.forIn_cons]
    refine ok_bindK (h x (by simp) init) fun step _ => ?_
    cases step with
    | done b => exact ok_pureK _
    | yield b => exact ih (fun y hy => h y (by simp [hy])) b

theorem permits_okK {l : AsPathAccessList} (h : aplOkK l = true) (p : AsPath) :
    OkK (l.permits p) := by
  unfold AsPathAccessList.permits
  simp only [aplOkK, Array.all_eq_true'] at h
  dsimp only
  rw [← Array.forIn_toList]
  refine ok_bindK (ok_list_forInK (fun line hline b => ?_) _) fun r _ => ?_
  · refine ok_bindK (regexFind_okK (h line (Array.mem_toList_iff.mp hline)) _) fun a _ => ?_
    cases a <;> exact ok_pureK _
  · split <;> exact ok_pureK _

/-! ## Policies that never fail -/

/-- An AS expression that cannot fail. -/
def asOkK : AsExpr → Bool
  | .explicit _ => true
  | _ => false

/-- A number expression that cannot fail. -/
def longOkK : LongExpr → Bool
  | .asnValue e => asOkK e
  | .uint32HighLow .. => false
  | _ => true

def asListOkK : AsPathListExpr → Bool
  | .literal es => es.all asOkK
  | .multiplied e _ => asOkK e

def nextHopOkK : NextHopExpr → Bool
  | .ip ips => ips.size == 1
  | .bgpPeerAddress => false
  | _ => true

/-- Statements that never make the policy read intermediate attributes. -/
def staticOkK : StaticStatementType → Bool
  | .setReadIntermediateBgpAttributes => false
  | _ => true

/-- The statement sets the default policy. -/
def setsDefaultK : Statement → Bool
  | .setDefaultPolicy _ => true
  | _ => false

/-- Check statements in order with `stOk`, knowing after a `SetDefaultPolicy` that a default
policy is set. -/
def seqOkK (stOk : Bool → Statement → Bool) : Bool → List Statement → Bool
  | _, [] => true
  | d, st :: rest => stOk d st && seqOkK stOk (d || setsDefaultK st) rest

mutual

/-- Statements (`execAll`) that cannot fail; `d` says a default policy is set. -/
def stmtsOkK (c : Configuration) (D : Array String) : Nat → Bool → Array Statement → Bool
  | 0, _, _ => false
  | f + 1, d, stmts => seqOkK (execOkK c D f) d stmts.toList

/-- A policy call (`callPolicy`) that cannot fail. -/
def callOkK (c : Configuration) (D : Array String) : Nat → Bool → RoutingPolicy → Bool
  | 0, _, _ => false
  | f + 1, d, p => seqOkK (execOkK c D f) d p.statements.toList

/-- A statement that cannot fail. -/
def execOkK (c : Configuration) (D : Array String) : Nat → Bool → Statement → Bool
  | 0, _, _ => false
  | f + 1, d, st => match st with
    | .static t => staticOkK t
    | .ifThen g ts fs => evalOkK c D f d g && stmtsOkK c D f d ts && stmtsOkK c D f d fs
    | .call name =>
      match c.routingPolicies.find? name with
      | some p => callOkK c D f d p
      | none => true
    | .comment => true
    | .setDefaultPolicy name => D.contains name
    | .setLocalPreference e | .setMetric e | .setTag e | .setDefaultTag e => longOkK e
    | .setWeight _ | .setOrigin _ | .setAdministrativeCost _ | .setOspfMetricType _ => true
    | .setNextHop e => nextHopOkK e
    | .setCommunities e => csOkK c policyFuel e
    | .prependAsPath e | .excludeAsPath e => asListOkK e
    | .traceable inner => stmtsOkK c D f d inner

/-- A boolean expression that cannot fail. -/
def evalOkK (c : Configuration) (D : Array String) : Nat → Bool → BooleanExpr → Bool
  | 0, _, _ => false
  | f + 1, d, e => match e with
    | .static _ => true
    | .call name =>
      match c.routingPolicies.find? name with
      | some p => callOkK c D f d p
      | none => true
    | .conjunction es | .disjunction es => es.all (evalOkK c D f d)
    | .not e => evalOkK c D f d e
    | .conjunctionChain subs | .firstMatchChain subs =>
      subs.all (evalOkK c D f d) && defaultOkK c D f d
    | .withEnvironment .. => false
    | .matchTag _ e | .matchLocalPreference _ e => longOkK e
    | .matchMetric .. => false
    | .matchCommunities se me => csOkK c policyFuel se && csmOkK c policyFuel me
    | .matchAsPath pe me => (match pe with | .input => true | _ => false) && apmOkK c policyFuel me
    | .legacyMatchAsPath name =>
      match c.asPathAccessLists.find? name with
      | some l => aplOkK l
      | none => true
    | _ => true

/-- Calling the default policy (`callDefaultPolicy`) cannot fail: one is set, and every policy
of `D` can be called. -/
def defaultOkK (c : Configuration) (D : Array String) : Nat → Bool → Bool
  | 0, _ => false
  | f + 1, d => d && D.all fun n => evalOkK c D f d (.call n)

end

/-- The policy names that `SetDefaultPolicy` statements of `stmts` set. -/
partial def defaultNamesInK (stmts : Array Statement) : Array String :=
  stmts.foldl (init := #[]) fun acc st => acc ++ match st with
    | .setDefaultPolicy n => #[n]
    | .ifThen _ ts fs => defaultNamesInK ts ++ defaultNamesInK fs
    | .traceable inner => defaultNamesInK inner
    | _ => #[]

/-- The default policies a configuration's policies may set: a choice of `D` for `callOkK`. -/
def defaultNamesK (c : Configuration) : Array String :=
  c.routingPolicies.foldl (init := #[]) fun acc (_, p) =>
    (defaultNamesInK p.statements).foldl (init := acc) fun acc n => if acc.contains n then acc else acc.push n

/-- What holds while a checked policy runs: the configuration is `c`, no intermediate
attributes are read, the default policy is one of `D`, and it is set if `d` says so. -/
abbrev GoodK (c : Configuration) (D : Array String) (d : Bool) (ctx : Context) (s : State) : Prop :=
  ctx.config = c ∧ s.readFromIntermediate = false ∧
    (∀ n, s.defaultPolicy = some n → n ∈ D) ∧ (d = true → s.defaultPolicy.isSome = true)

theorem liftEval_okK {α : Type} (P : Frame) {x : EvalM α} (h : OkK x) :
    ⦃fun ctx s => ⌜P ctx s⌝⦄ liftEval x ⦃⇓ _ ctx s => ⌜P ctx s⌝⦄ := by
  obtain ⟨a, rfl⟩ := h
  mvcgen [liftEval]

theorem asPathInput_okK {cfg : Configuration} {input : AsPath} {fuel : Nat} {pe : AsPathExpr}
    (h : (match pe with | .input => true | _ => false) = true) :
    OkK (AsPathExpr.eval cfg input fuel pe) := by
  cases pe <;> simp_all [AsPathExpr.eval]
  exact ok_pureK _

theorem GoodK.weakenK {c : Configuration} {D : Array String} {d d' : Bool} {ctx : Context}
    {s : State} (h : GoodK c D d ctx s) (hd : d' = true → d = true) : GoodK c D d' ctx s :=
  ⟨h.1, h.2.1, h.2.2.1, fun h' => h.2.2.2 (hd h')⟩

/-- `GoodK` depends on the state only through these two fields. -/
theorem GoodK.congrK {c : Configuration} {D : Array String} {d : Bool} {ctx : Context}
    {s s' : State} (h : GoodK c D d ctx s) (h1 : s'.readFromIntermediate = s.readFromIntermediate)
    (h2 : s'.defaultPolicy = s.defaultPolicy) : GoodK c D d ctx s' := by
  obtain ⟨a, b, e, f⟩ := h
  exact ⟨a, h1 ▸ b, fun n hn => e n (h2 ▸ hn), fun hd => h2 ▸ f hd⟩

/-- Closes `GoodK` goals from a `GoodK` hypothesis about a state with the same two fields. -/
macro "good" : tactic => `(tactic| first
  | exact ‹GoodK _ _ _ _ _ ∧ _›.1
  | exact GoodK.congrK ‹GoodK _ _ _ _ _ ∧ _›.1 rfl rfl
  | exact ‹GoodK _ _ _ _ _›
  | exact GoodK.congrK ‹GoodK _ _ _ _ _› rfl rfl)

/-- Apply a specification of `x` at a goal about `wp⟦x⟧`, choosing its precondition. -/
theorem wp_applyK {α : Type} {x : PolicyM α} {P : Context → State → Prop}
    {Q : α → Context → State → Prop}
    {Q' : PostCond α (.arg Context (.arg State (.except String .pure)))}
    (h : ⦃fun ctx s => ⌜P ctx s⌝⦄ x ⦃⇓ a ctx s => ⌜Q a ctx s⌝⦄)
    (hQ : ∀ a ctx s, Q a ctx s → (Q'.1 a ctx s).down) {ctx : Context} {s : State}
    (hp : P ctx s) : (wp⟦x⟧ Q' ctx s).down :=
  Triple.entails_wp_of_post (Q := Q') h ⟨fun a ctx s hq => hQ a ctx s hq, by simp⟩ ctx s hp

theorem liftEval_specK {α : Type} (P : Frame) (x : EvalM α) :
    ⦃fun ctx s => ⌜P ctx s ∧ OkK x⌝⦄ liftEval x ⦃⇓ _ ctx s => ⌜P ctx s⌝⦄ := by
  intro ctx s ⟨hp, a, ha⟩
  subst ha
  exact (liftEval_okK P ⟨a, rfl⟩) ctx s hp

theorem evalAs_okK (P : Frame) {e : AsExpr} (he : asOkK e = true) :
    ⦃fun ctx s => ⌜P ctx s⌝⦄ evalAs e ⦃⇓ _ ctx s => ⌜P ctx s⌝⦄ := by
  cases e <;> simp only [asOkK, Bool.false_eq_true] at he
  mvcgen [evalAs]

theorem evalLong_okK {c : Configuration} {D : Array String} {d : Bool} {e : LongExpr}
    (he : longOkK e = true) :
    ⦃fun ctx s => ⌜GoodK c D d ctx s⌝⦄ evalLong e ⦃⇓ _ ctx s => ⌜GoodK c D d ctx s⌝⦄ := by
  cases e <;> simp only [longOkK, Bool.false_eq_true] at he
  case asnValue e =>
    have hAs := evalAs_okK (fun ctx s => GoodK c D d ctx s) he
    mvcgen [evalLong, hAs]
  all_goals mvcgen [evalLong, evalLong.oldLocalPreference, intermediate]
  all_goals simp_all

/-- The number of an explicit AS. -/
def asValueK : AsExpr → Nat
  | .explicit n => n
  | _ => 0

theorem mapM_evalAsK (es : List AsExpr) (h : ∀ a ∈ es, asOkK a = true) :
    es.mapM evalAs = pure (es.map asValueK) := by
  induction es with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp only [List.mem_cons, forall_eq_or_imp, asOkK, Bool.false_eq_true,
      false_and] at h
    simp [List.mapM_cons, evalAs, asValueK, ih h.2]

theorem evalAsList_okK (P : Frame) {e : AsPathListExpr} (he : asListOkK e = true) :
    ⦃fun ctx s => ⌜P ctx s⌝⦄ evalAsList e ⦃⇓ _ ctx s => ⌜P ctx s⌝⦄ := by
  cases e with
  | literal es =>
    simp only [asListOkK, Array.all_eq_true'] at he
    have h := mapM_evalAsK es.toList fun a ha => he a (Array.mem_toList_iff.mp ha)
    simp only [evalAsList, Array.mapM_eq_mapM_toList, h, map_pure]
    mvcgen
  | multiplied e n =>
    simp only [asListOkK] at he
    have hAs := evalAs_okK P he
    mvcgen [evalAsList, hAs]

theorem evalNextHop_okK (P : Frame) {e : NextHopExpr} (he : nextHopOkK e = true) :
    ⦃fun ctx s => ⌜P ctx s⌝⦄ evalNextHop e ⦃⇓ _ ctx s => ⌜P ctx s⌝⦄ := by
  cases e <;> simp only [nextHopOkK, Bool.false_eq_true, beq_iff_eq] at he <;>
    mvcgen [evalNextHop] <;> simp_all

theorem evalAdmin_okK (P : Frame) (e : AdminCostExpr) :
    ⦃fun ctx s => ⌜P ctx s⌝⦄ evalAdmin e ⦃⇓ _ ctx s => ⌜P ctx s⌝⦄ := by
  cases e <;> mvcgen [evalAdmin]

/-- **Checked policies never fail.** By induction on the fuel, for every part of the
interpreter: from a state where `GoodK` holds, a checked part runs without failing and keeps
`GoodK` (after a `SetDefaultPolicy`, knowing a default policy is set). -/
theorem ok_soundK (c : Configuration) (D : Array String) : ∀ fuel,
    (∀ d stmts, ⦃fun ctx s => ⌜GoodK c D d ctx s ∧ stmtsOkK c D fuel d stmts = true⌝⦄
      execAll fuel stmts ⦃⇓ _ ctx s => ⌜GoodK c D d ctx s⌝⦄) ∧
    (∀ d p, ⦃fun ctx s => ⌜GoodK c D d ctx s ∧ callOkK c D fuel d p = true⌝⦄
      callPolicy fuel p ⦃⇓ _ ctx s => ⌜GoodK c D d ctx s⌝⦄) ∧
    (∀ d st, ⦃fun ctx s => ⌜GoodK c D d ctx s ∧ execOkK c D fuel d st = true⌝⦄
      exec fuel st ⦃⇓ _ ctx s => ⌜GoodK c D (d || setsDefaultK st) ctx s⌝⦄) ∧
    (∀ d e, ⦃fun ctx s => ⌜GoodK c D d ctx s ∧ evalOkK c D fuel d e = true⌝⦄
      eval fuel e ⦃⇓ _ ctx s => ⌜GoodK c D d ctx s⌝⦄) ∧
    (∀ d, ⦃fun ctx s => ⌜GoodK c D d ctx s ∧ defaultOkK c D fuel d = true⌝⦄
      callDefaultPolicy fuel ⦃⇓ _ ctx s => ⌜GoodK c D d ctx s⌝⦄) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;>
      mvcgen [execAll, callPolicy, exec, eval, callDefaultPolicy] <;>
      simp_all [stmtsOkK, callOkK, execOkK, evalOkK, defaultOkK]
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval, hDef⟩ := ih
    refine ⟨fun d stmts => ?_, fun d p => ?_, fun d st => ?_, fun d e => ?_, fun d => ?_⟩
    · -- Statements in order: the default policy is set after a `SetDefaultPolicy`.
      mvcgen [execAll]
      invariants
      · Invariant.withEarlyReturnNewDo
          (onContinue := fun cur _ ctx s => ⌜GoodK c D (d || cur.prefix.any setsDefaultK) ctx s ∧
            seqOkK (execOkK c D fuel) (d || cur.prefix.any setsDefaultK) cur.suffix = true⌝)
          (onReturn := fun _ _ ctx s => ⌜GoodK c D d ctx s⌝)
          (onExcept := ExceptConds.false)
      case vc1.step pref cur suff _ _ _ _ hinv =>
        rcases hinv with ⟨_, hg, hseq⟩ | ⟨_, _, hnil, _⟩
        · simp only [seqOkK, Bool.and_eq_true] at hseq
          refine wp_applyK (hExec (d || pref.any setsDefaultK) cur) (fun a ctx s hq => ?_) ⟨hg, hseq.1⟩
          simp only []
          split
          · simp [WP.pure]
            exact hq.weakenK (by simp_all)
          · simp only [WP.pure]
            refine Or.inl ⟨by simp, ?_, ?_⟩
            · exact hq.weakenK (by simp [List.any_append, or_assoc])
            · simpa [List.any_append, Bool.or_assoc] using hseq.2
        · cases hnil
      next h =>
        exact Or.inl ⟨trivial, by simpa using h.1, by simpa [stmtsOkK] using h.2⟩
      all_goals
        rename_i h
        rcases h with ⟨_, hg, _⟩ | ⟨_, _, _, hg⟩
        · exact hg.weakenK (by simp_all)
        · exact hg
    · -- A policy's statements, the same way.
      mvcgen [callPolicy]
      invariants
      · Invariant.withEarlyReturnNewDo
          (onContinue := fun cur _ ctx s => ⌜GoodK c D (d || cur.prefix.any setsDefaultK) ctx s ∧
            seqOkK (execOkK c D fuel) (d || cur.prefix.any setsDefaultK) cur.suffix = true⌝)
          (onReturn := fun _ _ ctx s => ⌜GoodK c D d ctx s⌝)
          (onExcept := ExceptConds.false)
      case vc1.step pref cur suff _ _ _ _ hinv =>
        rcases hinv with ⟨_, hg, hseq⟩ | ⟨_, _, hnil, _⟩
        · simp only [seqOkK, Bool.and_eq_true] at hseq
          refine wp_applyK (hExec (d || pref.any setsDefaultK) cur) (fun a ctx s hq => ?_) ⟨hg, hseq.1⟩
          simp only []
          split
          · simp [WP.pure]
            exact hq.weakenK (by simp_all)
          · split
            · simp [WP.pure]
              exact hq.weakenK (by simp_all)
            · simp only [WP.pure]
              refine Or.inl ⟨by simp, ?_, ?_⟩
              · exact hq.weakenK (by simp [List.any_append, or_assoc])
              · simpa [List.any_append, Bool.or_assoc] using hseq.2
        · cases hnil
      next h =>
        exact Or.inl ⟨trivial, by simpa using h.1, by simpa [callOkK] using h.2⟩
      all_goals
        rename_i h
        rcases h with ⟨_, hg, _⟩ | ⟨_, _, _, hg⟩
        · exact hg.weakenK (by simp_all)
        · exact hg
    · -- Each statement.
      have hLong : ∀ e, ⦃fun ctx s => ⌜GoodK c D d ctx s ∧ longOkK e = true⌝⦄ evalLong e
          ⦃⇓ _ ctx s => ⌜GoodK c D d ctx s⌝⦄ := fun e ctx s h => evalLong_okK h.2 ctx s h.1
      have hAsList : ∀ e, ⦃fun ctx s => ⌜GoodK c D d ctx s ∧ asListOkK e = true⌝⦄ evalAsList e
          ⦃⇓ _ ctx s => ⌜GoodK c D d ctx s⌝⦄ := fun e ctx s h =>
        evalAsList_okK (fun ctx s => GoodK c D d ctx s) h.2 ctx s h.1
      have hNextHop : ∀ e, ⦃fun ctx s => ⌜GoodK c D d ctx s ∧ nextHopOkK e = true⌝⦄ evalNextHop e
          ⦃⇓ _ ctx s => ⌜GoodK c D d ctx s⌝⦄ := fun e ctx s h =>
        evalNextHop_okK (fun ctx s => GoodK c D d ctx s) h.2 ctx s h.1
      have hAdmin := evalAdmin_okK (fun ctx s => GoodK c D d ctx s)
      have hLift : ∀ {α : Type} (x : EvalM α), ⦃fun ctx s => ⌜GoodK c D d ctx s ∧ OkK x⌝⦄
          liftEval x ⦃⇓ _ ctx s => ⌜GoodK c D d ctx s⌝⦄ := fun x => liftEval_specK _ x
      cases st
      case static t =>
        clear hLong hAsList hNextHop hAdmin hLift hAll hCall hExec hEval hDef
        cases t <;> mvcgen [exec, staticStatement, startWritingIntermediate]
        all_goals (try simp only [setsDefaultK, Bool.or_false])
        all_goals first
          | good
          | simp_all [execOkK, staticOkK]
      all_goals mvcgen [exec, write, writeBgp, lookupPolicy, hEval, hAll, hCall, hLong, hAsList,
        hNextHop, hAdmin, hLift, communityContext, readCommunities, intermediate]
      all_goals clear hLong hAsList hNextHop hAdmin hLift hAll hCall hExec hEval hDef
      all_goals (try simp only [setsDefaultK, Bool.or_false])
      all_goals first
        | good
        | (refine ⟨by good, ?_⟩; simp_all [execOkK]; done)
        | (exfalso; have hg := ‹GoodK _ _ _ _ _ ∧ _›.1.2.1; simp_all; done)
        | (refine ⟨by good, ?_⟩; split <;> simp_all [execOkK]; done)
        | (have hg := ‹GoodK _ _ _ _ _ ∧ _›
           exact ⟨by good, (community_okK c _).2 _ _ hg.1.1 (by simpa [execOkK] using hg.2)⟩)
        | (have hg := ‹GoodK _ _ _ _ _ ∧ _›
           obtain ⟨⟨h1, h2, _, _⟩, hc⟩ := hg
           simp only [execOkK, Array.contains_iff_mem] at hc
           refine ⟨h1, h2, fun n hn => ?_, fun _ => rfl⟩
           have : n = _ := (Option.some.inj hn).symm
           subst this; exact hc)
    · -- Each boolean expression: `d` does not change inside one.
      have hLong : ∀ e, ⦃fun ctx s => ⌜GoodK c D d ctx s ∧ longOkK e = true⌝⦄ evalLong e
          ⦃⇓ _ ctx s => ⌜GoodK c D d ctx s⌝⦄ := fun e ctx s h => evalLong_okK h.2 ctx s h.1
      have hLift : ∀ {α : Type} (x : EvalM α), ⦃fun ctx s => ⌜GoodK c D d ctx s ∧ OkK x⌝⦄
          liftEval x ⦃⇓ _ ctx s => ⌜GoodK c D d ctx s⌝⦄ := fun x => liftEval_specK _ x
      have hE := hEval d
      have hD := hDef d
      have hC := hCall d
      clear hAll hExec hEval hDef hCall
      cases e
      case conjunction es | disjunction es =>
        mvcgen [eval, hE]
        invariants
        · Invariant.withEarlyReturnNewDo
            (onContinue := fun _ _ ctx s => ⌜GoodK c D d ctx s⌝)
            (onReturn := fun _ _ ctx s => ⌜GoodK c D d ctx s⌝)
            (onExcept := ExceptConds.false)
        all_goals clear hLong hLift hE hD hC
        all_goals first
          | good
          | exact Or.inl ⟨trivial, by good⟩
          | exact Or.inr ⟨_, rfl, trivial, by good⟩
          | (rcases ‹_ ∨ _› with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact h)
          | (rcases ‹_ ∨ _› with ⟨_, h⟩ | ⟨_, _, _, h⟩
             all_goals refine ⟨h, ?_⟩
             all_goals have hc := ‹GoodK _ _ _ _ _ ∧ _›.2
             all_goals simp only [evalOkK, Bool.and_eq_true] at hc
             all_goals exact hc.2)
          | (rcases ‹_ ∨ _› with ⟨_, hg⟩ | ⟨_, _, hnil, _⟩
             · refine ⟨hg, ?_⟩
               have hc := ‹GoodK _ _ _ _ _ ∧ _›.2
               simp only [evalOkK, Bool.and_eq_true, Array.all_eq_true'] at hc
               have hmem : _ ∈ _ := Array.mem_toList_iff.mp (‹Array.toList _ = _ ++ _ :: _› ▸
                 List.mem_append_right _ List.mem_cons_self)
               first | exact hc _ hmem | exact hc.1 _ hmem
             · cases hnil)
      case conjunctionChain subs | firstMatchChain subs =>
        mvcgen [eval, hE, hD]
        invariants
        · Invariant.withEarlyReturnNewDo
            (onContinue := fun _ _ ctx s => ⌜GoodK c D d ctx s⌝)
            (onReturn := fun _ _ ctx s => ⌜GoodK c D d ctx s⌝)
            (onExcept := ExceptConds.false)
        all_goals clear hLong hLift hE hD hC
        all_goals first
          | good
          | exact Or.inl ⟨trivial, by good⟩
          | exact Or.inr ⟨_, rfl, trivial, by good⟩
          | (rcases ‹_ ∨ _› with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact h)
          | (rcases ‹_ ∨ _› with ⟨_, h⟩ | ⟨_, _, _, h⟩
             all_goals refine ⟨h, ?_⟩
             all_goals have hc := ‹GoodK _ _ _ _ _ ∧ _›.2
             all_goals simp only [evalOkK, Bool.and_eq_true] at hc
             all_goals exact hc.2)
          | (rcases ‹_ ∨ _› with ⟨_, hg⟩ | ⟨_, _, hnil, _⟩
             · refine ⟨hg, ?_⟩
               have hc := ‹GoodK _ _ _ _ _ ∧ _›.2
               simp only [evalOkK, Bool.and_eq_true, Array.all_eq_true'] at hc
               have hmem : _ ∈ _ := Array.mem_toList_iff.mp (‹Array.toList _ = _ ++ _ :: _› ▸
                 List.mem_append_right _ List.mem_cons_self)
               first | exact hc _ hmem | exact hc.1 _ hmem
             · cases hnil)
      case withEnvironment | matchMetric =>
        intro ctx s ⟨_, h⟩; simp [evalOkK] at h
      case legacyMatchAsPath name =>
        intro ctx s ⟨hg, h⟩
        have hc : ctx.config = c := hg.1
        simp only [evalOkK] at h
        cases hl : c.asPathAccessLists.find? name with
        | none =>
          mvcgen [eval, intermediate]
          all_goals first
            | good
            | (exfalso; simp_all; done)
        | some l =>
          rw [hl] at h
          have hp : ∀ p, OkK (l.permits p) := permits_okK h
          mvcgen [eval, intermediate, hLift]
          all_goals first
            | good
            | (exfalso; simp_all; done)
            | exact ⟨by good, by simp_all⟩
            | (refine ⟨by good, ?_⟩; simp only [hc, hl, Option.some.injEq] at *; subst_vars; exact hp _)
      all_goals mvcgen [eval, hE, hC, hLong, hLift, lookupPolicy, communityContext, readCommunities,
        readTag, readLocalPreference, readAsPath, intermediate]
      all_goals clear hLong hLift hE hD hC
      all_goals first
        | good
        | (refine ⟨by good, ?_⟩; simp_all [evalOkK]; done)
        | (exfalso; have hg := ‹GoodK _ _ _ _ _ ∧ _›.1.2.1; simp_all; done)
        | (have hg := ‹GoodK _ _ _ _ _ ∧ _›
           simp only [evalOkK, Bool.and_eq_true] at hg
           first
             | exact ⟨by good, (community_okK c _).2 _ _ hg.1.1 hg.2.1⟩
             | exact ⟨by good, csm_okK c _ _ _ _ hg.1.1 hg.2.2⟩
             | exact ⟨by good, asPathInput_okK hg.2.1⟩
             | exact ⟨by good, by simp +zetaDelta only [hg.1.1]; exact apm_okK c _ _ _ hg.2.2⟩)
    · -- The default policy is set and is one of `D`.
      mvcgen [callDefaultPolicy, hEval]
      · rename_i h hnone
        simp only [defaultOkK, Bool.and_eq_true] at h
        have := h.1.2.2.2 h.2.1
        rw [hnone] at this; cases this
      · rename_i h name hname
        refine ⟨h.1, ?_⟩
        have hD := h.1.2.2.1 name hname
        simp only [defaultOkK, Bool.and_eq_true, Array.all_eq_true'] at h
        exact h.2.2 name hD

/-- A run that satisfies a total triple's precondition succeeds. -/
theorem triple_okK {α : Type} {x : PolicyM α} {P : Context → State → Prop}
    {Q : α → Context → State → Prop}
    (h : ⦃fun ctx s => ⌜P ctx s⌝⦄ x ⦃⇓ a ctx s => ⌜Q a ctx s⌝⦄) {ctx : Context} {s : State}
    (hp : P ctx s) : ∃ a s', (x.run ctx).run s = .ok (a, s') ∧ Q a ctx s' := by
  have := h ctx s hp
  simp only [wp, ReaderT.run, StateT.run, PredTrans.apply] at this ⊢
  unfold PredTrans.pushArg at this
  simp only [StateT.run, Functor.map, PredTrans.apply, PredTrans.bind, PredTrans.pure,
    Function.comp_def] at this
  revert this
  cases x ctx s with
  | error e =>
    intro this
    have h' : (wp⟦(throw e : Except String (α × State))⟧
        (fun x => ⌜Q x.1 ctx x.2⌝, ExceptConds.false)).down := this
    simp at h'
  | ok r =>
    intro this
    have h' : (wp⟦(pure r : Except String (α × State))⟧
        (fun x => ⌜Q x.1 ctx x.2⌝, ExceptConds.false)).down := this
    exact ⟨r.1, r.2, rfl, by simpa [WP.pure] using h'⟩

/-- **A checked policy never fails**, whatever the route it runs on: if `callOkK` accepts the
policy in its configuration, with the default policies `D`, processing any route succeeds. -/
theorem process_okK {ctx : Context} {policy : RoutingPolicy} {output : Route} {D : Array String}
    (h : callOkK ctx.config D policyFuel false policy = true) : OkK (process ctx policy output) := by
  obtain ⟨r, s', hrun, _⟩ := triple_okK ((ok_soundK ctx.config D policyFuel).2.1 false policy)
    (ctx := ctx) (s := { output })
    ⟨And.intro rfl (And.intro rfl (And.intro (fun n hn => by simp at hn) (fun h => by simp at h))), h⟩
  exact ⟨_, by simp only [process, bind, Except.bind, hrun, pure, Except.pure]; rfl⟩

end LeanBatfish.Policy
