import LeanBatfishLib

/-! Evaluation of the two shapes of routing policy that the `plain` fat trees use. -/

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000 in
theorem redist_process (ctx : Context) (b : Route) (pol : RoutingPolicy) (w : IntExpr) (space : PrefixSpace)
    (ps : Array RoutingProtocol) (og : OriginType)
    (hp : pol.statements = #[.setWeight w, .ifThen (.conjunction #[.matchPrefixSet (.explicit space), .not (.matchProtocol ps)]) #[.setOrigin og, .static .exitAccept] #[], .static .exitReject])
    (o : Outcome) (h : process ctx pol b = .ok o) :
    (o.accepted = true → space.containsPrefix ctx.original.network = true ∧ ps.contains ctx.original.protocol = false) ∧
    ((space.containsPrefix ctx.original.network = true ∧ ps.contains ctx.original.protocol = false) → o.accepted = true) ∧
    o.output.asPath = b.asPath ∧ o.output.communities = b.communities ∧ o.output.bgp.isSome = b.bgp.isSome := by
  unfold process at h
  rw [show policyFuel = 250 + 6 from rfl] at h
  generalize 250 = f at h
  simp only [callPolicy, exec, eval, execAll, hp] at h
  simp [staticStatement, ReaderT.run, read, readThe, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, StateT.run, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Functor.map, StateT.map, liftM, monadLift, MonadLift.monadLift, StateT.lift, writeBgp, write] at h
  by_cases h1 : ctx.outputKind.hasBgpAttributes = true <;> by_cases h2 : space.containsPrefix ctx.original.network = true <;> by_cases h3 : ctx.original.protocol ∈ ps <;>
  simp [h1, h2, h3, staticStatement, ReaderT.bind, ReaderT.pure, StateT.pure, Except.pure, StateT.bind, Except.bind, bind, pure, ReaderT.run, StateT.run, writeBgp, write, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, read, readThe, MonadReaderOf.read, ReaderT.read, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift] at h <;> subst h <;> (cases hbg : b.bgp <;> simp_all [Route.modifyBgp, Route.asPath, Route.communities])

set_option maxRecDepth 100000 in
/-- The peer export policy `If (Call common) then ExitAccept else ExitReject`, with `common`
returning true, accepts every route unchanged. -/
theorem exportPol_process (ctx : Context) (r : Route) (cname : String) (common pol : RoutingPolicy)
    (hc : ctx.config.routingPolicies.find? cname = some common)
    (hcs : common.statements = #[.static .returnTrue])
    (hp : pol.statements = #[.ifThen (.call cname) #[.static .exitAccept] #[.static .exitReject]]) :
    process ctx pol r = .ok ⟨true, r⟩ := by
  unfold process
  rw [show policyFuel = 250 + 6 from rfl]
  generalize 250 = f
  simp only [callPolicy, exec, eval, execAll, hp]
  simp [lookupPolicy, hc, hcs, staticStatement, ReaderT.run, read, readThe, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, StateT.run, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Functor.map, StateT.map, exec, liftM, monadLift, MonadLift.monadLift, StateT.lift]

end FatTree.Plain.K20.Sol

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy
set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem redist2_process (ctx : Context) (b : Route) (pol : RoutingPolicy) (w : IntExpr)
    (space1 space2 : PrefixSpace) (ps1 ps2 : Array RoutingProtocol) (og1 og2 : OriginType)
    (hp : pol.statements = #[.setWeight w,
      .ifThen (.conjunction #[.matchPrefixSet (.explicit space1), .not (.matchProtocol ps1)]) #[.setOrigin og1, .static .exitAccept] #[],
      .ifThen (.conjunction #[.matchPrefixSet (.explicit space2), .not (.matchProtocol ps2)]) #[.setOrigin og2, .static .exitAccept] #[],
      .static .exitReject])
    (o : Outcome) (h : process ctx pol b = .ok o) :
    (o.accepted = true → space1.containsPrefix ctx.original.network = true ∨
      space2.containsPrefix ctx.original.network = true) ∧
    ((space2.containsPrefix ctx.original.network = true ∧ ps2.contains ctx.original.protocol = false) → o.accepted = true) ∧
    o.output.asPath = b.asPath ∧ o.output.communities = b.communities ∧ o.output.bgp.isSome = b.bgp.isSome := by
  unfold process at h
  rw [show policyFuel = 250 + 6 from rfl] at h
  generalize 250 = f at h
  simp only [callPolicy, exec, eval, execAll, hp] at h
  simp [staticStatement, ReaderT.run, read, readThe, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, StateT.run, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Functor.map, StateT.map, liftM, monadLift, MonadLift.monadLift, StateT.lift, writeBgp, write] at h
  by_cases h1 : ctx.outputKind.hasBgpAttributes = true <;> by_cases h2 : space1.containsPrefix ctx.original.network = true <;> by_cases h3 : ctx.original.protocol ∈ ps1 <;>
  by_cases h4 : space2.containsPrefix ctx.original.network = true <;> by_cases h5 : ctx.original.protocol ∈ ps2 <;>
  simp [h1, h2, h3, h4, h5, staticStatement, ReaderT.bind, ReaderT.pure, StateT.pure, Except.pure, StateT.bind, Except.bind, bind, pure, ReaderT.run, StateT.run, writeBgp, write, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, read, readThe, MonadReaderOf.read, ReaderT.read, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift] at h <;> subst h <;> (cases hbg : b.bgp <;> simp_all [Route.modifyBgp, Route.asPath, Route.communities])

end FatTree.Plain.K20.Sol
