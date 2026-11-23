import LeanBatfishLib.Lemmas.Policy.Accept

/-!
# What routing policies leave alone

Two attributes of the route a policy writes that most policies never change:

* the protocol and the marks `nonRouting` and `isisAttach`: no statement writes them, so the
  output keeps those of the route the policy starts from (`process_nonRouting`,
  `process_isisAttach`, `process_protocol`);
* the administrative distance: only `setAdministrativeCost` writes it, so in a configuration
  none of whose policies contains that statement (`Configuration.keepsAdmin`), the output
  keeps the distance it starts with (`process_admin`).
-/

namespace LeanBatfish

mutual

/-- The statement contains no `setAdministrativeCost`, at any depth (policies it calls
aside). -/
def Statement.keepsAdmin : Statement → Bool
  | .setAdministrativeCost _ => false
  | .ifThen g ⟨ts⟩ ⟨fs⟩ => g.keepsAdmin && Statement.listKeepsAdmin ts && Statement.listKeepsAdmin fs
  | .traceable ⟨inner⟩ => Statement.listKeepsAdmin inner
  | _ => true

def Statement.listKeepsAdmin : List Statement → Bool
  | [] => true
  | st :: sts => st.keepsAdmin && Statement.listKeepsAdmin sts

/-- The expression contains no `setAdministrativeCost`, at any depth (policies it calls
aside). -/
def BooleanExpr.keepsAdmin : BooleanExpr → Bool
  | .conjunction ⟨es⟩ | .disjunction ⟨es⟩ | .conjunctionChain ⟨es⟩ | .firstMatchChain ⟨es⟩ =>
    BooleanExpr.listKeepsAdmin es
  | .not e => e.keepsAdmin
  | .withEnvironment e ⟨pre⟩ ⟨post⟩ ⟨postTrue⟩ =>
    e.keepsAdmin && Statement.listKeepsAdmin pre && Statement.listKeepsAdmin post &&
      Statement.listKeepsAdmin postTrue
  | _ => true

def BooleanExpr.listKeepsAdmin : List BooleanExpr → Bool
  | [] => true
  | e :: es => e.keepsAdmin && BooleanExpr.listKeepsAdmin es

end

theorem Statement.listKeepsAdmin_iff {l : List Statement} :
    Statement.listKeepsAdmin l = true ↔ ∀ st ∈ l, st.keepsAdmin = true := by
  induction l with
  | nil => simp [Statement.listKeepsAdmin]
  | cons a l ih => simp [Statement.listKeepsAdmin, ih]

theorem BooleanExpr.listKeepsAdmin_iff {l : List BooleanExpr} :
    BooleanExpr.listKeepsAdmin l = true ↔ ∀ e ∈ l, e.keepsAdmin = true := by
  induction l with
  | nil => simp [BooleanExpr.listKeepsAdmin]
  | cons a l ih => simp [BooleanExpr.listKeepsAdmin, ih]

/-- Every statement of every policy of the configuration keeps the administrative distance. -/
def Configuration.keepsAdmin (c : Configuration) : Bool :=
  c.routingPolicies.all fun (_, p) => p.statements.all (·.keepsAdmin)

theorem Configuration.keepsAdmin_find {c : Configuration} (h : c.keepsAdmin = true) {name : String}
    {p : RoutingPolicy} (hp : c.routingPolicies.find? name = some p) :
    ∀ st ∈ p.statements, st.keepsAdmin = true := by
  unfold NameMap.find? at hp
  obtain ⟨⟨n, q⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hm := Array.mem_of_find?_eq_some hq
  exact Array.all_eq_true'.mp (Array.all_eq_true'.mp h _ hm)

end LeanBatfish

namespace LeanBatfish.Policy

open Std.Do

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

/-! ## `nonRouting` and `isisAttach` -/

/-- The fields no statement writes. -/
abbrev unwritten (r : Route) : Bool × Bool × RoutingProtocol := (r.nonRouting, r.isisAttach, r.protocol)

abbrev KeepsNR (b : Bool × Bool × RoutingProtocol) :
    Assertion (.arg Context (.arg State (.except String .pure))) :=
  fun _ s => ⌜unwritten s.output = b⌝

abbrev keepsNR (b : Bool × Bool × RoutingProtocol) : Frame := fun _ s => unwritten s.output = b

theorem staticStatement_keepsNR (b : Bool × Bool × RoutingProtocol) (t : StaticStatementType) :
    ⦃KeepsNR b⦄ staticStatement t ⦃⇓? _ => KeepsNR b⦄ := by
  cases t <;> mvcgen [staticStatement, startWritingIntermediate] <;>
    simp_all +zetaDelta [Route.modifyBgp]

theorem discard_keepsNR {α : Type} (b : Bool × Bool × RoutingProtocol) {x : PolicyM α}
    (h : ⦃KeepsNR b⦄ x ⦃⇓? _ => KeepsNR b⦄) : ⦃KeepsNR b⦄ discard x ⦃⇓? _ => KeepsNR b⦄ := by
  have : discard x = (do let _ ← x; pure ()) := by
    simp [discard, Functor.mapConst]; rfl
  rw [this]
  mvcgen [h]

/-- Every part of the interpreter keeps the output route's protocol and its `nonRouting` and
`isisAttach` marks. -/
theorem keeps_nonRouting (b : Bool × Bool × RoutingProtocol) : ∀ fuel,
    (∀ stmts, ⦃KeepsNR b⦄ execAll fuel stmts ⦃⇓? _ => KeepsNR b⦄) ∧
    (∀ p, ⦃KeepsNR b⦄ callPolicy fuel p ⦃⇓? _ => KeepsNR b⦄) ∧
    (∀ st, ⦃KeepsNR b⦄ exec fuel st ⦃⇓? _ => KeepsNR b⦄) ∧
    (∀ e, ⦃KeepsNR b⦄ eval fuel e ⦃⇓? _ => KeepsNR b⦄) ∧
    ⦃KeepsNR b⦄ callDefaultPolicy fuel ⦃⇓? _ => KeepsNR b⦄ := by
  have hLong := evalLong_frame (keepsNR b)
  have hAdmin := evalAdmin_frame (keepsNR b)
  have hNextHop := evalNextHop_frame (keepsNR b)
  have hAsList := evalAsList_frame (keepsNR b)
  have hLift : ∀ {α : Type} (x : EvalM α),
      ⦃fun ctx s => ⌜keepsNR b ctx s⌝⦄ liftEval x ⦃⇓? _ ctx s => ⌜keepsNR b ctx s⌝⦄ :=
    fun x => liftEval_frame (keepsNR b) x
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_⟩ <;>
      mvcgen [execAll, callPolicy, exec, eval, callDefaultPolicy]
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval, hDef⟩ := ih
    refine ⟨fun stmts => ?_, fun p => ?_, fun st => ?_, fun e => ?_, ?_⟩
    · mvcgen [execAll, hExec]
      all_goals first | exact (⇓? _ => KeepsNR b) | skip
      all_goals simp_all +zetaDelta
    · mvcgen [callPolicy, hExec]
      all_goals first | exact (⇓? _ => KeepsNR b) | skip
      all_goals simp_all +zetaDelta
    · cases st <;> mvcgen [exec, hAll, hCall, hEval, staticStatement_keepsNR, write, writeBgp,
        lookupPolicy, hLong, hAdmin, hNextHop, hAsList, communityContext, hLift, readCommunities,
        intermediate]
      all_goals first | exact (⇓? _ => KeepsNR b) | skip
      all_goals simp_all +zetaDelta [Route.modifyBgp]
    · cases e <;> mvcgen [eval, hEval, hCall, hExec, hDef, lookupPolicy, hLong,
        communityContext, hLift, readTag, readMetric, readLocalPreference, readAsPath,
        readCommunities, intermediate, discard_keepsNR, hExec]
      all_goals first | exact (⇓? _ => KeepsNR b) | skip
      all_goals simp_all +zetaDelta
    · mvcgen [callDefaultPolicy, hEval]
      all_goals simp_all +zetaDelta

theorem process_unwritten {ctx : Context} {policy : RoutingPolicy} {output : Route}
    {o : Outcome} (h : process ctx policy output = .ok o) : unwritten o.output = unwritten output := by
  simp only [process, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i res hres
    cases h
    exact triple_run (P := fun s => unwritten s.output = unwritten output)
      ((keeps_nonRouting (unwritten output) policyFuel).2.1 policy) rfl hres

/-- **Policies never change the `nonRouting` mark** of the route they start from. -/
theorem process_nonRouting {ctx : Context} {policy : RoutingPolicy} {output : Route}
    {o : Outcome} (h : process ctx policy output = .ok o) :
    o.output.nonRouting = output.nonRouting :=
  (Prod.mk.inj (process_unwritten h)).1

/-- **Policies never change the `isisAttach` mark** of the route they start from. -/
theorem process_isisAttach {ctx : Context} {policy : RoutingPolicy} {output : Route}
    {o : Outcome} (h : process ctx policy output = .ok o) :
    o.output.isisAttach = output.isisAttach :=
  (Prod.mk.inj (Prod.mk.inj (process_unwritten h)).2).1

/-- **Policies never change the protocol** of the route they start from. -/
theorem process_protocol {ctx : Context} {policy : RoutingPolicy} {output : Route}
    {o : Outcome} (h : process ctx policy output = .ok o) :
    o.output.protocol = output.protocol :=
  (Prod.mk.inj (Prod.mk.inj (process_unwritten h)).2).2

/-! ## The administrative distance -/

/-- The output keeps distance `a`, in a configuration whose policies keep it. -/
abbrev keepsAD (a : Nat) : Frame := fun ctx s => s.output.admin = a ∧ ctx.config.keepsAdmin = true

theorem staticStatement_keepsAD (a : Nat) (t : StaticStatementType) :
    ⦃fun ctx s => ⌜keepsAD a ctx s⌝⦄ staticStatement t ⦃⇓? _ ctx s => ⌜keepsAD a ctx s⌝⦄ := by
  cases t <;> mvcgen [staticStatement, startWritingIntermediate] <;>
    simp_all +zetaDelta [Route.modifyBgp]

theorem discard_keepsAD {α : Type} (a : Nat) {x : PolicyM α}
    (h : ⦃fun ctx s => ⌜keepsAD a ctx s⌝⦄ x ⦃⇓? _ ctx s => ⌜keepsAD a ctx s⌝⦄) :
    ⦃fun ctx s => ⌜keepsAD a ctx s⌝⦄ discard x ⦃⇓? _ ctx s => ⌜keepsAD a ctx s⌝⦄ := by
  have : discard x = (do let _ ← x; pure ()) := by
    simp [discard, Functor.mapConst]; rfl
  rw [this]
  mvcgen [h]

end LeanBatfish.Policy

namespace LeanBatfish.Policy

open Std.Do

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

theorem keepsAdmin_ifThen {g : BooleanExpr} {ts fs : Array Statement} :
    (Statement.ifThen g ts fs).keepsAdmin = true ↔
      g.keepsAdmin = true ∧ (∀ st ∈ ts, st.keepsAdmin = true) ∧ ∀ st ∈ fs, st.keepsAdmin = true := by
  cases ts; cases fs; simp [Statement.keepsAdmin, Statement.listKeepsAdmin_iff, and_assoc]

theorem keepsAdmin_setAdmin {e : AdminCostExpr} :
    (Statement.setAdministrativeCost e).keepsAdmin = false := rfl

theorem keepsAdmin_traceable {ts : Array Statement} :
    (Statement.traceable ts).keepsAdmin = true ↔ ∀ st ∈ ts, st.keepsAdmin = true := by
  cases ts; simp [Statement.keepsAdmin, Statement.listKeepsAdmin_iff]

theorem keepsAdmin_list {es : Array BooleanExpr} :
    BooleanExpr.listKeepsAdmin es.toList = true ↔ ∀ e ∈ es, e.keepsAdmin = true := by
  simp [BooleanExpr.listKeepsAdmin_iff]

theorem keepsAdmin_conjunction {es : Array BooleanExpr} :
    (BooleanExpr.conjunction es).keepsAdmin = true ↔ ∀ e ∈ es, e.keepsAdmin = true := by
  cases es; simp [BooleanExpr.keepsAdmin, BooleanExpr.listKeepsAdmin_iff]

theorem keepsAdmin_disjunction {es : Array BooleanExpr} :
    (BooleanExpr.disjunction es).keepsAdmin = true ↔ ∀ e ∈ es, e.keepsAdmin = true := by
  cases es; simp [BooleanExpr.keepsAdmin, BooleanExpr.listKeepsAdmin_iff]

theorem keepsAdmin_conjunctionChain {es : Array BooleanExpr} :
    (BooleanExpr.conjunctionChain es).keepsAdmin = true ↔ ∀ e ∈ es, e.keepsAdmin = true := by
  cases es; simp [BooleanExpr.keepsAdmin, BooleanExpr.listKeepsAdmin_iff]

theorem keepsAdmin_firstMatchChain {es : Array BooleanExpr} :
    (BooleanExpr.firstMatchChain es).keepsAdmin = true ↔ ∀ e ∈ es, e.keepsAdmin = true := by
  cases es; simp [BooleanExpr.keepsAdmin, BooleanExpr.listKeepsAdmin_iff]

theorem keepsAdmin_not {e : BooleanExpr} : (BooleanExpr.not e).keepsAdmin = e.keepsAdmin := rfl

theorem keepsAdmin_withEnvironment {e : BooleanExpr} {pre post postTrue : Array Statement} :
    (BooleanExpr.withEnvironment e pre post postTrue).keepsAdmin = true ↔
      e.keepsAdmin = true ∧ (∀ st ∈ pre, st.keepsAdmin = true) ∧
        (∀ st ∈ post, st.keepsAdmin = true) ∧ ∀ st ∈ postTrue, st.keepsAdmin = true := by
  cases pre; cases post; cases postTrue
  simp [BooleanExpr.keepsAdmin, Statement.listKeepsAdmin_iff, and_assoc]

theorem discard_eq {α : Type} (x : PolicyM α) : discard x = (do let _ ← x; pure ()) := by
  simp [discard, Functor.mapConst]; rfl

theorem mem_of_toList_eq {α : Type} {xs : Array α} {pre suf : List α} {c : α}
    (h : xs.toList = pre ++ c :: suf) : c ∈ xs := by
  rw [← Array.mem_toList_iff, h]; simp

/-- Closes the goals `mvcgen` leaves about `keepsAD`. -/
macro "admin_close" : tactic => `(tactic| first
  | (simp_all +zetaDelta [keepsAD, keepsAdmin_ifThen, keepsAdmin_traceable]; done)
  | exact ⟨(‹keepsAD _ _ _ ∧ ∀ st ∈ _, Statement.keepsAdmin st = true›).1,
      (‹keepsAD _ _ _ ∧ ∀ st ∈ _, Statement.keepsAdmin st = true›).2 _ (mem_of_toList_eq ‹_›)⟩)

set_option maxHeartbeats 4000000 in
/-- Every part of the interpreter keeps the output's administrative distance, when it runs
statements that keep it in a configuration whose policies keep it. -/
theorem keeps_admin (a : Nat) : ∀ fuel,
    (∀ stmts, ⦃fun ctx s => ⌜keepsAD a ctx s ∧ ∀ st ∈ stmts, st.keepsAdmin = true⌝⦄
      execAll fuel stmts ⦃⇓? _ ctx s => ⌜keepsAD a ctx s⌝⦄) ∧
    (∀ p, ⦃fun ctx s => ⌜keepsAD a ctx s ∧ ∀ st ∈ p.statements, st.keepsAdmin = true⌝⦄
      callPolicy fuel p ⦃⇓? _ ctx s => ⌜keepsAD a ctx s⌝⦄) ∧
    (∀ st, ⦃fun ctx s => ⌜keepsAD a ctx s ∧ st.keepsAdmin = true⌝⦄
      exec fuel st ⦃⇓? _ ctx s => ⌜keepsAD a ctx s⌝⦄) ∧
    (∀ e, ⦃fun ctx s => ⌜keepsAD a ctx s ∧ e.keepsAdmin = true⌝⦄
      eval fuel e ⦃⇓? _ ctx s => ⌜keepsAD a ctx s⌝⦄) ∧
    ⦃fun ctx s => ⌜keepsAD a ctx s⌝⦄ callDefaultPolicy fuel ⦃⇓? _ ctx s => ⌜keepsAD a ctx s⌝⦄ := by
  have hLong := evalLong_frame (keepsAD a)
  have hAdmin := evalAdmin_frame (keepsAD a)
  have hNextHop := evalNextHop_frame (keepsAD a)
  have hAsList := evalAsList_frame (keepsAD a)
  have hLift : ∀ {α : Type} (x : EvalM α),
      ⦃fun ctx s => ⌜keepsAD a ctx s⌝⦄ liftEval x ⦃⇓? _ ctx s => ⌜keepsAD a ctx s⌝⦄ :=
    fun x => liftEval_frame (keepsAD a) x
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
      · ⇓? _ ctx s => ⌜keepsAD a ctx s ∧ ∀ st ∈ stmts, st.keepsAdmin = true⌝
      all_goals admin_close
    · mvcgen [callPolicy, hExec]
      invariants
      · ⇓? _ ctx s => ⌜keepsAD a ctx s ∧ ∀ st ∈ p.statements, st.keepsAdmin = true⌝
      all_goals admin_close
    · cases st <;> mvcgen [exec, hAll, hCall, hEval, staticStatement_keepsAD, write, writeBgp,
        lookupPolicy, hLong, hAdmin, hNextHop, hAsList, communityContext, hLift, readCommunities,
        intermediate]
      all_goals first | exact (⇓? _ ctx s => ⌜keepsAD a ctx s⌝) | skip
      all_goals (try split) <;>
        simp_all +zetaDelta [keepsAD, keepsAdmin_ifThen, keepsAdmin_traceable, Route.modifyBgp,
          keepsAdmin_setAdmin]
      exact Configuration.keepsAdmin_find ‹(_ ∧ _) ∧ _›.1.2 ‹_›
    · cases e <;> mvcgen [eval, hEval, hCall, hExec, hDef, lookupPolicy, hLong,
        communityContext, hLift, readTag, readMetric, readLocalPreference, readAsPath,
        readCommunities, intermediate, discard_eq]
      all_goals first | exact (⇓? _ ctx s => ⌜keepsAD a ctx s⌝) | skip
      all_goals simp_all +zetaDelta [keepsAD, keepsAdmin_conjunction, keepsAdmin_disjunction,
        keepsAdmin_conjunctionChain, keepsAdmin_firstMatchChain,
        keepsAdmin_withEnvironment]
      all_goals first
        | exact Configuration.keepsAdmin_find ‹(_ ∧ _) ∧ _›.1.2 ‹_›
        | (have hm := mem_of_toList_eq ‹Array.toList _ = _ ++ _ :: _›; simp_all)
    · mvcgen [callDefaultPolicy, hEval]
      all_goals simp_all +zetaDelta

/-- **Policies keep the administrative distance** of the route they start from, in a
configuration none of whose policies sets it. -/
theorem process_admin {ctx : Context} {policy : RoutingPolicy} {output : Route} {o : Outcome}
    (h : process ctx policy output = .ok o) (hc : ctx.config.keepsAdmin = true)
    (hp : ∀ st ∈ policy.statements, st.keepsAdmin = true) : o.output.admin = output.admin := by
  simp only [process, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i res hres
    cases h
    exact (triple_result ((keeps_admin output.admin policyFuel).2.1 policy)
      (P := fun ctx s => keepsAD output.admin ctx s ∧ ∀ st ∈ policy.statements, st.keepsAdmin = true)
      ⟨⟨rfl, hc⟩, hp⟩ hres).1

end LeanBatfish.Policy
