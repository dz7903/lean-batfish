import LeanBatfishLib

/-!
# Policies that keep the AS path

A copy of `process_admin` (`LeanBatfishLib/Lemmas/Policy/Frames.lean`) for the AS path: in a
configuration none of whose policies prepends to, strips or excludes from the AS path
(`Configuration.keepsPath`), a policy's output keeps the AS path it starts with.
-/

namespace LeanBatfish

mutual

def Statement.keepsPath : Statement → Bool
  | .prependAsPath _ => false
  | .excludeAsPath _ => false
  | .setNextHop _ => false
  | .static .removePrivateAs => false
  | .ifThen g ⟨ts⟩ ⟨fs⟩ => g.keepsPath && Statement.listKeepsPath ts && Statement.listKeepsPath fs
  | .traceable ⟨inner⟩ => Statement.listKeepsPath inner
  | _ => true

def Statement.listKeepsPath : List Statement → Bool
  | [] => true
  | st :: sts => st.keepsPath && Statement.listKeepsPath sts

def BooleanExpr.keepsPath : BooleanExpr → Bool
  | .conjunction ⟨es⟩ | .disjunction ⟨es⟩ | .conjunctionChain ⟨es⟩ | .firstMatchChain ⟨es⟩ =>
    BooleanExpr.listKeepsPath es
  | .not e => e.keepsPath
  | .withEnvironment e ⟨pre⟩ ⟨post⟩ ⟨postTrue⟩ =>
    e.keepsPath && Statement.listKeepsPath pre && Statement.listKeepsPath post &&
      Statement.listKeepsPath postTrue
  | _ => true

def BooleanExpr.listKeepsPath : List BooleanExpr → Bool
  | [] => true
  | e :: es => e.keepsPath && BooleanExpr.listKeepsPath es

end

theorem Statement.listKeepsPath_iff {l : List Statement} :
    Statement.listKeepsPath l = true ↔ ∀ st ∈ l, st.keepsPath = true := by
  induction l with
  | nil => simp [Statement.listKeepsPath]
  | cons a l ih => simp [Statement.listKeepsPath, ih]

theorem BooleanExpr.listKeepsPath_iff {l : List BooleanExpr} :
    BooleanExpr.listKeepsPath l = true ↔ ∀ e ∈ l, e.keepsPath = true := by
  induction l with
  | nil => simp [BooleanExpr.listKeepsPath]
  | cons a l ih => simp [BooleanExpr.listKeepsPath, ih]

def Configuration.keepsPath (c : Configuration) : Bool :=
  c.routingPolicies.all fun (_, p) => p.statements.all (·.keepsPath)

theorem Configuration.keepsPath_find {c : Configuration} (h : c.keepsPath = true) {name : String}
    {p : RoutingPolicy} (hp : c.routingPolicies.find? name = some p) :
    ∀ st ∈ p.statements, st.keepsPath = true := by
  unfold NameMap.find? at hp
  obtain ⟨⟨n, q⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hm := Array.mem_of_find?_eq_some hq
  exact Array.all_eq_true'.mp (Array.all_eq_true'.mp h _ hm)

end LeanBatfish

namespace LeanBatfish.Policy

open Std.Do

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

abbrev keepsAP (a : AsPath × NextHop) : Frame := fun ctx s => (s.output.asPath, s.output.nextHop) = a ∧ ctx.config.keepsPath = true

theorem staticStatement_keepsAP (a : AsPath × NextHop) (t : StaticStatementType) :
    ⦃fun ctx s => ⌜keepsAP a ctx s ∧ (Statement.static t).keepsPath = true⌝⦄ staticStatement t ⦃⇓? _ ctx s => ⌜keepsAP a ctx s⌝⦄ := by
  cases t <;> mvcgen [staticStatement, startWritingIntermediate] <;>
    simp_all +zetaDelta [Route.modifyBgp, keepsAP, Statement.keepsPath, Route.asPath]

theorem keepsPath_ifThen {g : BooleanExpr} {ts fs : Array Statement} :
    (Statement.ifThen g ts fs).keepsPath = true ↔
      g.keepsPath = true ∧ (∀ st ∈ ts, st.keepsPath = true) ∧ ∀ st ∈ fs, st.keepsPath = true := by
  cases ts; cases fs; simp [Statement.keepsPath, Statement.listKeepsPath_iff, and_assoc]

theorem keepsPath_prepend {e : AsPathListExpr} :
    (Statement.prependAsPath e).keepsPath = false := rfl

theorem keepsPath_exclude {e : AsPathListExpr} :
    (Statement.excludeAsPath e).keepsPath = false := rfl

theorem keepsPath_nextHop {e : NextHopExpr} :
    (Statement.setNextHop e).keepsPath = false := rfl

theorem keepsPath_traceable {ts : Array Statement} :
    (Statement.traceable ts).keepsPath = true ↔ ∀ st ∈ ts, st.keepsPath = true := by
  cases ts; simp [Statement.keepsPath, Statement.listKeepsPath_iff]

theorem keepsPath_list {es : Array BooleanExpr} :
    BooleanExpr.listKeepsPath es.toList = true ↔ ∀ e ∈ es, e.keepsPath = true := by
  simp [BooleanExpr.listKeepsPath_iff]

theorem keepsPath_conjunction {es : Array BooleanExpr} :
    (BooleanExpr.conjunction es).keepsPath = true ↔ ∀ e ∈ es, e.keepsPath = true := by
  cases es; simp [BooleanExpr.keepsPath, BooleanExpr.listKeepsPath_iff]

theorem keepsPath_disjunction {es : Array BooleanExpr} :
    (BooleanExpr.disjunction es).keepsPath = true ↔ ∀ e ∈ es, e.keepsPath = true := by
  cases es; simp [BooleanExpr.keepsPath, BooleanExpr.listKeepsPath_iff]

theorem keepsPath_conjunctionChain {es : Array BooleanExpr} :
    (BooleanExpr.conjunctionChain es).keepsPath = true ↔ ∀ e ∈ es, e.keepsPath = true := by
  cases es; simp [BooleanExpr.keepsPath, BooleanExpr.listKeepsPath_iff]

theorem keepsPath_firstMatchChain {es : Array BooleanExpr} :
    (BooleanExpr.firstMatchChain es).keepsPath = true ↔ ∀ e ∈ es, e.keepsPath = true := by
  cases es; simp [BooleanExpr.keepsPath, BooleanExpr.listKeepsPath_iff]

theorem keepsPath_not {e : BooleanExpr} : (BooleanExpr.not e).keepsPath = e.keepsPath := rfl

theorem keepsPath_withEnvironment {e : BooleanExpr} {pre post postTrue : Array Statement} :
    (BooleanExpr.withEnvironment e pre post postTrue).keepsPath = true ↔
      e.keepsPath = true ∧ (∀ st ∈ pre, st.keepsPath = true) ∧
        (∀ st ∈ post, st.keepsPath = true) ∧ ∀ st ∈ postTrue, st.keepsPath = true := by
  cases pre; cases post; cases postTrue
  simp [BooleanExpr.keepsPath, Statement.listKeepsPath_iff, and_assoc]



/-- Closes the goals `mvcgen` leaves about `keepsAP`. -/
macro "path_close" : tactic => `(tactic| first
  | (simp_all +zetaDelta [keepsAP, keepsPath_ifThen, keepsPath_traceable]; done)
  | exact ⟨(‹keepsAP _ _ _ ∧ ∀ st ∈ _, Statement.keepsPath st = true›).1,
      (‹keepsAP _ _ _ ∧ ∀ st ∈ _, Statement.keepsPath st = true›).2 _ (mem_of_toList_eq ‹_›)⟩)

set_option maxHeartbeats 4000000 in
/-- Every part of the interpreter keeps the output's administrative distance, when it runs
statements that keep it in a configuration whose policies keep it. -/
theorem keeps_path (a : AsPath × NextHop) : ∀ fuel,
    (∀ stmts, ⦃fun ctx s => ⌜keepsAP a ctx s ∧ ∀ st ∈ stmts, st.keepsPath = true⌝⦄
      execAll fuel stmts ⦃⇓? _ ctx s => ⌜keepsAP a ctx s⌝⦄) ∧
    (∀ p, ⦃fun ctx s => ⌜keepsAP a ctx s ∧ ∀ st ∈ p.statements, st.keepsPath = true⌝⦄
      callPolicy fuel p ⦃⇓? _ ctx s => ⌜keepsAP a ctx s⌝⦄) ∧
    (∀ st, ⦃fun ctx s => ⌜keepsAP a ctx s ∧ st.keepsPath = true⌝⦄
      exec fuel st ⦃⇓? _ ctx s => ⌜keepsAP a ctx s⌝⦄) ∧
    (∀ e, ⦃fun ctx s => ⌜keepsAP a ctx s ∧ e.keepsPath = true⌝⦄
      eval fuel e ⦃⇓? _ ctx s => ⌜keepsAP a ctx s⌝⦄) ∧
    ⦃fun ctx s => ⌜keepsAP a ctx s⌝⦄ callDefaultPolicy fuel ⦃⇓? _ ctx s => ⌜keepsAP a ctx s⌝⦄ := by
  have hLong := evalLong_frame (keepsAP a)
  have hAdmin := evalAdmin_frame (keepsAP a)
  have hNextHop := evalNextHop_frame (keepsAP a)
  have hAsList := evalAsList_frame (keepsAP a)
  have hLift : ∀ {α : Type} (x : EvalM α),
      ⦃fun ctx s => ⌜keepsAP a ctx s⌝⦄ liftEval x ⦃⇓? _ ctx s => ⌜keepsAP a ctx s⌝⦄ :=
    fun x => liftEval_frame (keepsAP a) x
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
      · ⇓? _ ctx s => ⌜keepsAP a ctx s ∧ ∀ st ∈ stmts, st.keepsPath = true⌝
      all_goals path_close
    · mvcgen [callPolicy, hExec]
      invariants
      · ⇓? _ ctx s => ⌜keepsAP a ctx s ∧ ∀ st ∈ p.statements, st.keepsPath = true⌝
      all_goals path_close
    · cases st <;> mvcgen [exec, hAll, hCall, hEval, staticStatement_keepsAP, write, writeBgp,
        lookupPolicy, hLong, hAdmin, hNextHop, hAsList, communityContext, hLift, readCommunities,
        intermediate]
      all_goals first | exact (⇓? _ ctx s => ⌜keepsAP a ctx s⌝) | skip
      all_goals (try split) <;>
        simp_all +zetaDelta [keepsAP, keepsPath_ifThen, keepsPath_traceable, Route.modifyBgp,
          keepsPath_prepend, keepsPath_exclude, keepsPath_nextHop, Route.asPath, Option.map_map, Function.comp_def]
      exact Configuration.keepsPath_find ‹(_ ∧ _) ∧ _›.1.2 ‹_›
    · cases e <;> mvcgen [eval, hEval, hCall, hExec, hDef, lookupPolicy, hLong,
        communityContext, hLift, readTag, readMetric, readLocalPreference, readAsPath,
        readCommunities, intermediate, discard_eq]
      all_goals first | exact (⇓? _ ctx s => ⌜keepsAP a ctx s⌝) | skip
      all_goals simp_all +zetaDelta [keepsAP, keepsPath_conjunction, keepsPath_disjunction,
        keepsPath_conjunctionChain, keepsPath_firstMatchChain,
        keepsPath_withEnvironment]
      all_goals first
        | exact Configuration.keepsPath_find ‹(_ ∧ _) ∧ _›.1.2 ‹_›
        | (have hm := mem_of_toList_eq ‹Array.toList _ = _ ++ _ :: _›; simp_all)
    · mvcgen [callDefaultPolicy, hEval]
      all_goals simp_all +zetaDelta

/-- **Policies keep the AS path and the next hop** of the route they start from, in a
configuration none of whose policies changes them. -/
theorem process_asPath {ctx : Context} {policy : RoutingPolicy} {output : Route} {o : Outcome}
    (h : process ctx policy output = .ok o) (hc : ctx.config.keepsPath = true)
    (hp : ∀ st ∈ policy.statements, st.keepsPath = true) : (o.output.asPath, o.output.nextHop) = (output.asPath, output.nextHop) := by
  simp only [process, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i res hres
    cases h
    exact (triple_result ((keeps_path (output.asPath, output.nextHop) policyFuel).2.1 policy)
      (P := fun ctx s => keepsAP (output.asPath, output.nextHop) ctx s ∧ ∀ st ∈ policy.statements, st.keepsPath = true)
      ⟨⟨rfl, hc⟩, hp⟩ hres).1

end LeanBatfish.Policy
