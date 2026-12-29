import experiments.fattree.runs.trial.Policy

/-!
# The guards of the route maps

The values of the guards on a route (`gvReal`), which the interpreter computes without changing
its state (`guards_ok`), and how community guards depend on the membership of a few
communities (`cmAbs_sound`).
-/

namespace FT

open LeanBatfish LeanBatfish.Policy

attribute [local simp] ReaderT.run StateT.run bind ReaderT.bind StateT.bind Except.bind pure
  ReaderT.pure StateT.pure Except.pure read readThe MonadReaderOf.read ReaderT.read modify modifyGet
  MonadStateOf.modifyGet StateT.modifyGet get getThe MonadStateOf.get StateT.get set
  MonadStateOf.set StateT.set Functor.map StateT.map Except.map liftM monadLift
  MonadLift.monadLift StateT.lift liftEval

def gvReal (c : Configuration) (o : Route) : BooleanExpr → Option Bool
  | .legacyMatchAsPath name => match c.asPathAccessLists.find? name with
    | some l => match l.permits o.asPath with
      | .ok b => some b
      | .error _ => none
    | none => none
  | .matchCommunities .input (.reference name) =>
    match CommunitySetMatchExpr.eval ⟨c, o.communities⟩ 256 (.reference name) o.communities with
    | .ok b => some b
    | .error _ => none
  | .matchPrefixSet (.named name) => (c.routeFilterLists.find? name).map (·.permits o.network)
  | _ => none

theorem guards_ok (ctx : Context) : GuardsOk ctx (gvReal ctx.config ctx.original) := by
  intro g b hgb f st hg
  unfold gvReal at hgb
  split at hgb
  · rename_i name
    split at hgb
    · rename_i l hl
      split at hgb
      · rename_i b' hb'
        simp only [Option.some.injEq] at hgb; subst hgb
        simp [runP, eval, hl, hg.uoa, hg.rfi, hb']
      · cases hgb
    · cases hgb
  · rename_i name
    split at hgb
    · rename_i b' hb'
      simp only [Option.some.injEq] at hgb; subst hgb
      have hin : CommunitySetExpr.eval { config := ctx.config, input := ctx.original.communities } 256 .input
          = .ok ctx.original.communities := by
        unfold CommunitySetExpr.eval; rfl
      simp [runP, eval, communityContext, readCommunities, hg.uoa, hg.rfi, show policyFuel = 256 from rfl,
        hin, hb']
    · cases hgb
  · rename_i name
    simp only [Option.map_eq_some_iff] at hgb
    obtain ⟨l, hl, rfl⟩ := hgb
    simp [runP, eval, hl]
  · cases hgb

end FT
