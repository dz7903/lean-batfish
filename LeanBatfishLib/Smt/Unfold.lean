import LeanBatfish
import LeanBatfishLib.Smt.Attr

/-!
# Unfolding the policy interpreter on a concrete policy

The equations of `exec`, `eval`, `execAll`, `callPolicy` and `callDefaultPolicy` at positive
fuel, one per constructor, so that they rewrite only statements and expressions that are
constructor applications; loops over literal arrays unroll. After `simp only [policy_unfold]`
a call of the interpreter on a literal policy is a straight-line program of the policy monad,
up to the calls of other policies by name, which depend on the configuration in the context.
-/

namespace LeanBatfish.Policy

theorem execAll_ite (n : Nat) (c : Bool) (a b : Array Statement) :
    execAll n (if c = true then a else b) = if c = true then execAll n a else execAll n b := by
  split <;> rfl

theorem forIn_ite {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c]
    (a b : Array α) (init : β) (f : α → β → m (ForInStep β)) :
    forIn (if c then a else b) init f = if c then forIn a init f else forIn b init f := by
  split <;> rfl

/-- Distributing a bind over a conditional lets the branches fold the flags of the results
they return, which are mostly constants. -/
theorem ite_bind' {m : Type → Type} [Monad m] {α β : Type} (c : Prop) [Decidable c]
    (a b : m α) (f : α → m β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

attribute [policy_unfold] execAll_ite ite_bind' pure_bind bind_assoc Bool.or_true Bool.true_or
  Bool.or_false Bool.false_or Bool.false_eq_true Bool.true_eq_false Bool.not_true Bool.not_false
  if_true if_false forIn_ite List.forIn_toArray List.forIn_cons List.forIn_nil
  callPolicy.eq_2 execAll.eq_2 callDefaultPolicy.eq_2 staticStatement
  exec.eq_2 exec.eq_3 exec.eq_4 exec.eq_5 exec.eq_6 exec.eq_7 exec.eq_8 exec.eq_9 exec.eq_10
  exec.eq_11 exec.eq_12 exec.eq_13 exec.eq_14 exec.eq_15 exec.eq_16 exec.eq_17 exec.eq_18
  exec.eq_19
  eval.eq_2 eval.eq_3 eval.eq_4 eval.eq_5 eval.eq_6 eval.eq_7 eval.eq_8 eval.eq_9 eval.eq_10
  eval.eq_11 eval.eq_12 eval.eq_13 eval.eq_14 eval.eq_15 eval.eq_16 eval.eq_17 eval.eq_18
  eval.eq_19 eval.eq_20 eval.eq_21 eval.eq_22 eval.eq_23 eval.eq_24 eval.eq_25

/-! ## Running in a given context

`ReaderT.run` pushed through the policy monad's operations: with a literal context, reads
of the configuration become closed terms (for `LeanBatfish.Smt.reduceClosed`), and what is left is
a program of `StateT State EvalM`. -/

theorem run_read' (c : Context) : (read : PolicyM Context).run c = pure c := rfl
theorem run_get' (c : Context) : (get : PolicyM State).run c = get := rfl
theorem run_set' (s : State) (c : Context) : (set s : PolicyM PUnit).run c = set s := rfl
theorem run_modify' (f : State → State) (c : Context) :
    (modify f : PolicyM Unit).run c = modify f := rfl
theorem run_liftEval {α : Type} (x : EvalM α) (c : Context) :
    (liftEval x).run c = (liftM x : StateT State EvalM α) := rfl
theorem run_throw' {α : Type} (e : String) (c : Context) :
    (throw e : PolicyM α).run c = throw e := rfl
theorem run_ite' {α : Type} (p : Prop) [Decidable p] (a b : PolicyM α) (c : Context) :
    (if p then a else b).run c = if p then a.run c else b.run c := by
  split <;> rfl

theorem srun_liftM {α : Type} (x : EvalM α) (s : State) :
    (liftM x : StateT State EvalM α).run s = (do let a ← x; pure (a, s)) := rfl
theorem srun_ite {α : Type} (p : Prop) [Decidable p] (a b : StateT State EvalM α) (s : State) :
    (if p then a else b).run s = if p then a.run s else b.run s := by
  split <;> rfl
theorem srun_throw {α : Type} (e : String) (s : State) :
    (throw e : StateT State EvalM α).run s = throw e := rfl
theorem except_bind_ite {α β : Type} (p : Prop) [Decidable p] (a b : EvalM α) (f : α → EvalM β) :
    ((if p then a else b) >>= f) = if p then a >>= f else b >>= f := by
  split <;> rfl

/-- `process`, with its runs pushed in by the lemmas above. -/
theorem process_eq (ctx : Context) (policy : RoutingPolicy) (output : Route) :
    process ctx policy output =
      (((callPolicy policyFuel policy).run ctx).run { output }) >>= fun p =>
        pure { accepted := p.1.value && p.2.suppressed != some true, output := p.2.output } := rfl

attribute [policy_unfold] StateT.run_bind StateT.run_pure StateT.run_get StateT.run_set
  StateT.run_modify srun_liftM srun_ite srun_throw except_bind_ite process_eq policyFuel ReaderT.run_map StateT.run_map

attribute [policy_unfold] ReaderT.run_bind ReaderT.run_pure run_read' run_get' run_set'
  run_modify' run_liftEval run_throw' run_ite'
  readTag readMetric readLocalPreference readCommunities readAsPath intermediate session
  communityContext lookupPolicy write writeBgp evalLong evalAs evalAsList evalNextHop evalAdmin
  startWritingIntermediate

end LeanBatfish.Policy
