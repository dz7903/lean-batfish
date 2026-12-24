import LeanBatfishLib

/-!
# Policies that keep the AS path and the communities

A copy of `LeanBatfishLib.Lemmas.Policy.Frames` (the administrative distance) for the AS path
and the communities of the output route: in a configuration none of whose policies contains a
statement that writes them (`prependAsPath`, `excludeAsPath`, `setCommunities`, the static
`removePrivateAs`), a policy keeps the AS path and communities of the route it starts from.
-/

namespace LeanBatfish

def StaticStatementType.keepsAttr : StaticStatementType → Bool
  | .removePrivateAs => false
  | _ => true

mutual

def Statement.keepsAttr : Statement → Bool
  | .static t => t.keepsAttr
  | .setCommunities _ => false
  | .prependAsPath _ => false
  | .excludeAsPath _ => false
  | .setNextHop _ => false
  | .ifThen g ⟨ts⟩ ⟨fs⟩ => g.keepsAttr && Statement.listKeepsAttr ts && Statement.listKeepsAttr fs
  | .traceable ⟨inner⟩ => Statement.listKeepsAttr inner
  | _ => true

def Statement.listKeepsAttr : List Statement → Bool
  | [] => true
  | st :: sts => st.keepsAttr && Statement.listKeepsAttr sts

def BooleanExpr.keepsAttr : BooleanExpr → Bool
  | .conjunction ⟨es⟩ | .disjunction ⟨es⟩ | .conjunctionChain ⟨es⟩ | .firstMatchChain ⟨es⟩ =>
    BooleanExpr.listKeepsAttr es
  | .not e => e.keepsAttr
  | .withEnvironment e ⟨pre⟩ ⟨post⟩ ⟨postTrue⟩ =>
    e.keepsAttr && Statement.listKeepsAttr pre && Statement.listKeepsAttr post &&
      Statement.listKeepsAttr postTrue
  | _ => true

def BooleanExpr.listKeepsAttr : List BooleanExpr → Bool
  | [] => true
  | e :: es => e.keepsAttr && BooleanExpr.listKeepsAttr es

end

theorem Statement.listKeepsAttr_iff {l : List Statement} :
    Statement.listKeepsAttr l = true ↔ ∀ st ∈ l, st.keepsAttr = true := by
  induction l with
  | nil => simp [Statement.listKeepsAttr]
  | cons a l ih => simp [Statement.listKeepsAttr, ih]

theorem BooleanExpr.listKeepsAttr_iff {l : List BooleanExpr} :
    BooleanExpr.listKeepsAttr l = true ↔ ∀ e ∈ l, e.keepsAttr = true := by
  induction l with
  | nil => simp [BooleanExpr.listKeepsAttr]
  | cons a l ih => simp [BooleanExpr.listKeepsAttr, ih]

def Configuration.keepsAttr (c : Configuration) : Bool :=
  c.routingPolicies.all fun (_, p) => p.statements.all (·.keepsAttr)

theorem Configuration.keepsAttr_find {c : Configuration} (h : c.keepsAttr = true) {name : String}
    {p : RoutingPolicy} (hp : c.routingPolicies.find? name = some p) :
    ∀ st ∈ p.statements, st.keepsAttr = true := by
  unfold NameMap.find? at hp
  obtain ⟨⟨n, q⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hm := Array.mem_of_find?_eq_some hq
  exact Array.all_eq_true'.mp (Array.all_eq_true'.mp h _ hm)

end LeanBatfish

namespace LeanBatfish.Policy

open Std.Do

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

/-- The AS path and communities of a route's BGP attributes. -/
abbrev Attr := NextHop × Option (AsPath × CommunitySet × ReceivedFrom)

abbrev attrOf (r : Route) : Attr :=
  (r.nextHop, r.bgp.map fun b => (b.asPath, b.communities, b.receivedFrom))

abbrev keepsAT (a : Attr) : Frame := fun ctx s =>
  attrOf s.output = a ∧ ctx.config.keepsAttr = true

theorem staticStatement_keepsAT (a : Attr) (t : StaticStatementType) :
    ⦃fun ctx s => ⌜keepsAT a ctx s ∧ t.keepsAttr = true⌝⦄ staticStatement t
      ⦃⇓? _ ctx s => ⌜keepsAT a ctx s⌝⦄ := by
  cases t <;> mvcgen [staticStatement, startWritingIntermediate] <;>
    simp_all +zetaDelta [keepsAT, attrOf, Route.modifyBgp, StaticStatementType.keepsAttr, Option.map_map, Function.comp_def]

theorem keepsAttr_ifThen {g : BooleanExpr} {ts fs : Array Statement} :
    (Statement.ifThen g ts fs).keepsAttr = true ↔
      g.keepsAttr = true ∧ (∀ st ∈ ts, st.keepsAttr = true) ∧ ∀ st ∈ fs, st.keepsAttr = true := by
  cases ts; cases fs; simp [Statement.keepsAttr, Statement.listKeepsAttr_iff, and_assoc]

theorem keepsAttr_static {t : StaticStatementType} :
    (Statement.static t).keepsAttr = t.keepsAttr := by
  simp [Statement.keepsAttr]

theorem keepsAttr_setCommunities {e : CommunitySetExpr} :
    (Statement.setCommunities e).keepsAttr = false := by simp [Statement.keepsAttr]

theorem keepsAttr_prepend {e : AsPathListExpr} :
    (Statement.prependAsPath e).keepsAttr = false := by simp [Statement.keepsAttr]

theorem keepsAttr_setNextHop {e : NextHopExpr} :
    (Statement.setNextHop e).keepsAttr = false := by simp [Statement.keepsAttr]

theorem keepsAttr_exclude {e : AsPathListExpr} :
    (Statement.excludeAsPath e).keepsAttr = false := by simp [Statement.keepsAttr]

theorem keepsAttr_traceable {ts : Array Statement} :
    (Statement.traceable ts).keepsAttr = true ↔ ∀ st ∈ ts, st.keepsAttr = true := by
  cases ts; simp [Statement.keepsAttr, Statement.listKeepsAttr_iff]

theorem keepsAttr_conjunction {es : Array BooleanExpr} :
    (BooleanExpr.conjunction es).keepsAttr = true ↔ ∀ e ∈ es, e.keepsAttr = true := by
  cases es; simp [BooleanExpr.keepsAttr, BooleanExpr.listKeepsAttr_iff]

theorem keepsAttr_disjunction {es : Array BooleanExpr} :
    (BooleanExpr.disjunction es).keepsAttr = true ↔ ∀ e ∈ es, e.keepsAttr = true := by
  cases es; simp [BooleanExpr.keepsAttr, BooleanExpr.listKeepsAttr_iff]

theorem keepsAttr_conjunctionChain {es : Array BooleanExpr} :
    (BooleanExpr.conjunctionChain es).keepsAttr = true ↔ ∀ e ∈ es, e.keepsAttr = true := by
  cases es; simp [BooleanExpr.keepsAttr, BooleanExpr.listKeepsAttr_iff]

theorem keepsAttr_firstMatchChain {es : Array BooleanExpr} :
    (BooleanExpr.firstMatchChain es).keepsAttr = true ↔ ∀ e ∈ es, e.keepsAttr = true := by
  cases es; simp [BooleanExpr.keepsAttr, BooleanExpr.listKeepsAttr_iff]

theorem keepsAttr_withEnvironment {e : BooleanExpr} {pre post postTrue : Array Statement} :
    (BooleanExpr.withEnvironment e pre post postTrue).keepsAttr = true ↔
      e.keepsAttr = true ∧ (∀ st ∈ pre, st.keepsAttr = true) ∧
        (∀ st ∈ post, st.keepsAttr = true) ∧ ∀ st ∈ postTrue, st.keepsAttr = true := by
  cases pre; cases post; cases postTrue
  simp [BooleanExpr.keepsAttr, Statement.listKeepsAttr_iff, and_assoc]

theorem keepsAttr_not {e : BooleanExpr} : (BooleanExpr.not e).keepsAttr = e.keepsAttr := by
  simp [BooleanExpr.keepsAttr]

theorem discard_keepsAT {α : Type} (a : Attr) {x : PolicyM α}
    (h : ⦃fun ctx s => ⌜keepsAT a ctx s⌝⦄ x ⦃⇓? _ ctx s => ⌜keepsAT a ctx s⌝⦄) :
    ⦃fun ctx s => ⌜keepsAT a ctx s⌝⦄ discard x ⦃⇓? _ ctx s => ⌜keepsAT a ctx s⌝⦄ := by
  rw [discard_eq]
  mvcgen [h]

set_option maxHeartbeats 8000000 in
theorem keeps_attr (a : Attr) : ∀ fuel,
    (∀ stmts, ⦃fun ctx s => ⌜keepsAT a ctx s ∧ ∀ st ∈ stmts, st.keepsAttr = true⌝⦄
      execAll fuel stmts ⦃⇓? _ ctx s => ⌜keepsAT a ctx s⌝⦄) ∧
    (∀ p, ⦃fun ctx s => ⌜keepsAT a ctx s ∧ ∀ st ∈ p.statements, st.keepsAttr = true⌝⦄
      callPolicy fuel p ⦃⇓? _ ctx s => ⌜keepsAT a ctx s⌝⦄) ∧
    (∀ st, ⦃fun ctx s => ⌜keepsAT a ctx s ∧ st.keepsAttr = true⌝⦄
      exec fuel st ⦃⇓? _ ctx s => ⌜keepsAT a ctx s⌝⦄) ∧
    (∀ e, ⦃fun ctx s => ⌜keepsAT a ctx s ∧ e.keepsAttr = true⌝⦄
      eval fuel e ⦃⇓? _ ctx s => ⌜keepsAT a ctx s⌝⦄) ∧
    ⦃fun ctx s => ⌜keepsAT a ctx s⌝⦄ callDefaultPolicy fuel ⦃⇓? _ ctx s => ⌜keepsAT a ctx s⌝⦄ := by
  have hLong := evalLong_frame (keepsAT a)
  have hAdmin := evalAdmin_frame (keepsAT a)
  have hNextHop := evalNextHop_frame (keepsAT a)
  have hAsList := evalAsList_frame (keepsAT a)
  have hLift : ∀ {α : Type} (x : EvalM α),
      ⦃fun ctx s => ⌜keepsAT a ctx s⌝⦄ liftEval x ⦃⇓? _ ctx s => ⌜keepsAT a ctx s⌝⦄ :=
    fun x => liftEval_frame (keepsAT a) x
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_⟩ <;>
      mvcgen [execAll, callPolicy, exec, eval, callDefaultPolicy]
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval, hDef⟩ := ih
    refine ⟨fun stmts => ?_, fun p => ?_, fun st => ?_, fun e => ?_, ?_⟩
    · mvcgen [execAll, hExec]
      invariants
      · ⇓? _ ctx s => ⌜keepsAT a ctx s ∧ ∀ st ∈ stmts, st.keepsAttr = true⌝
      all_goals first
        | (simp_all +zetaDelta [keepsAT, keepsAttr_ifThen, keepsAttr_traceable]; done)
        | exact ⟨(‹keepsAT _ _ _ ∧ ∀ st ∈ _, Statement.keepsAttr st = true›).1,
            (‹keepsAT _ _ _ ∧ ∀ st ∈ _, Statement.keepsAttr st = true›).2 _ (mem_of_toList_eq ‹_›)⟩
    · mvcgen [callPolicy, hExec]
      invariants
      · ⇓? _ ctx s => ⌜keepsAT a ctx s ∧ ∀ st ∈ p.statements, st.keepsAttr = true⌝
      all_goals first
        | (simp_all +zetaDelta [keepsAT, keepsAttr_ifThen, keepsAttr_traceable]; done)
        | exact ⟨(‹keepsAT _ _ _ ∧ ∀ st ∈ _, Statement.keepsAttr st = true›).1,
            (‹keepsAT _ _ _ ∧ ∀ st ∈ _, Statement.keepsAttr st = true›).2 _ (mem_of_toList_eq ‹_›)⟩
    · cases st <;> mvcgen [exec, hAll, hCall, hEval, staticStatement_keepsAT, write, writeBgp,
        lookupPolicy, hLong, hAdmin, hNextHop, hAsList, communityContext, hLift, readCommunities,
        intermediate]
      all_goals first | exact (⇓? _ ctx s => ⌜keepsAT a ctx s⌝) | skip
      all_goals (try split) <;>
        simp_all +zetaDelta [keepsAT, attrOf, Option.map_map, Function.comp_def, keepsAttr_ifThen, keepsAttr_traceable, Route.modifyBgp,
          keepsAttr_static, keepsAttr_setCommunities, keepsAttr_prepend, keepsAttr_exclude, keepsAttr_setNextHop]
      all_goals first
        | exact Configuration.keepsAttr_find ‹(_ ∧ _) ∧ _›.1.2 ‹_›
        | skip
    · cases e <;> mvcgen [eval, hEval, hCall, hExec, hDef, lookupPolicy, hLong,
        communityContext, hLift, readTag, readMetric, readLocalPreference, readAsPath,
        readCommunities, intermediate, discard_eq]
      all_goals first | exact (⇓? _ ctx s => ⌜keepsAT a ctx s⌝) | skip
      all_goals simp_all +zetaDelta [keepsAT, keepsAttr_conjunction, keepsAttr_disjunction,
        keepsAttr_conjunctionChain, keepsAttr_firstMatchChain,
        keepsAttr_withEnvironment, keepsAttr_not]
      all_goals first
        | exact Configuration.keepsAttr_find ‹(_ ∧ _) ∧ _›.1.2 ‹_›
        | (have hm := mem_of_toList_eq ‹Array.toList _ = _ ++ _ :: _›; simp_all)
    · mvcgen [callDefaultPolicy, hEval]
      all_goals simp_all +zetaDelta

/-- **Policies keep the AS path and communities** of the route they start from, in a
configuration none of whose policies writes them. -/
theorem process_attr {ctx : Context} {policy : RoutingPolicy} {output : Route} {o : Outcome}
    (h : process ctx policy output = .ok o) (hc : ctx.config.keepsAttr = true)
    (hp : ∀ st ∈ policy.statements, st.keepsAttr = true) : attrOf o.output = attrOf output := by
  simp only [process, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i res hres
    cases h
    exact (triple_result ((keeps_attr (attrOf output) policyFuel).2.1 policy)
      (P := fun ctx s => keepsAT (attrOf output) ctx s ∧ ∀ st ∈ policy.statements, st.keepsAttr = true)
      ⟨⟨rfl, hc⟩, hp⟩ hres).1

end LeanBatfish.Policy
