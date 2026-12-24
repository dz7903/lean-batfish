import LeanBatfishLib

namespace LeanBatfish.Policy

/-- A policy that calls `common` and accepts if it returns true. -/
def StdExport (pol : RoutingPolicy) (common : String) : Prop :=
  pol.statements = #[.ifThen (.call common) #[.static .exitAccept] #[.static .exitReject]]

macro "msimp" : tactic => `(tactic| simp [bind, StateT.bind, ReaderT.bind, pure, StateT.pure, ReaderT.pure, Except.pure,
      Except.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, read, ReaderT.read, MonadReaderOf.read, ReaderT.run, StateT.run, forIn,
      ForIn.forIn, lookupPolicy, staticStatement, liftM, monadLift, MonadLift.monadLift, StateT.lift, readThe])

theorem process_std {ctx : Context} {pol cp : RoutingPolicy} {common : String} {out : Route}
    (hs : StdExport pol common) (hc : ctx.config.routingPolicies.find? common = some cp)
    (hcp : cp.statements = #[.static .returnTrue]) :
    ∃ o, process ctx pol out = .ok o ∧ o.accepted = true := by
  unfold StdExport at hs
  obtain ⟨k, hk⟩ : ∃ k, policyFuel = k + 5 :=
    ⟨policyFuel - 5, by unfold policyFuel; omega⟩
  unfold process
  rw [hk, show k + 5 = (k + 4).succ from rfl]
  simp only [callPolicy.eq_2, hs]
  msimp
  rw [show k + 4 = (k+3).succ from rfl]
  simp only [exec.eq_3]
  msimp
  rw [show k + 3 = (k+2).succ from rfl]
  simp only [eval.eq_3, execAll.eq_2, hc]
  msimp
  rw [hc]
  msimp
  rw [show k + 2 = (k+1).succ from rfl]
  simp only [callPolicy.eq_2, hcp, exec.eq_2]
  msimp
  rw [show k + 1 = k.succ from rfl]
  simp only [exec.eq_2]
  msimp
  rw [show k + 1 + 1 = (k+1).succ from rfl]
  simp only [exec.eq_2]
  msimp

end LeanBatfish.Policy
