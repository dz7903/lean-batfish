import LeanBatfishLib

/-!
# The export policies of the fat tree under `plain`

Batfish's export policy of a Cisco neighbor without a route map calls the common export policy,
which returns true: it accepts every route and writes nothing.
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The shape of an export policy that accepts everything, through the policy `common`. -/
def acceptAllShape (c : Configuration) (pol : RoutingPolicy) : Bool :=
  match pol.statements.toList with
  | [.ifThen (.call common) ts fs] =>
    match ts.toList, fs.toList, c.routingPolicies.find? common with
    | [.static .exitAccept], [.static .exitReject], some q =>
      match q.statements.toList with
      | [.static .returnTrue] => true
      | _ => false
    | _, _, _ => false
  | _ => false

theorem process_acceptAll {ctx : Context} {pol : RoutingPolicy} {r : Route}
    (h : acceptAllShape ctx.config pol = true) :
    process ctx pol r = .ok { accepted := true, output := r } := by
  unfold acceptAllShape at h
  split at h
  · rename_i common ts fs hst
    split at h
    · rename_i q hts hfs hfind
      split at h
      · rename_i hq
        have hp : pol.statements = #[.ifThen (.call common) ts fs] := by
          apply Array.toList_inj.mp; simp [hst]
        have hts' : ts = #[.static .exitAccept] := by apply Array.toList_inj.mp; simp [hts]
        have hfs' : fs = #[.static .exitReject] := by apply Array.toList_inj.mp; simp [hfs]
        have hq' : q.statements = #[.static .returnTrue] := by apply Array.toList_inj.mp; simp [hq]
        subst hts' hfs'
        simp only [process, policyFuel]
        simp only [callPolicy, hp, List.forIn_toArray, List.forIn_cons, List.forIn_nil]
        simp only [exec, eval, lookupPolicy]
        simp only [callPolicy, execAll, List.forIn_toArray, List.forIn_cons, List.forIn_nil]
        simp only [exec, staticStatement]
        simp [hq', List.forIn_toArray, List.forIn_cons, List.forIn_nil, liftM, monadLift,
          MonadLift.monadLift, MonadLiftT.monadLift, ReaderT.run, StateT.run, bind, ReaderT.bind,
          StateT.bind, read, ReaderT.read, readThe, MonadReaderOf.read, get, getThe,
          MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure, hfind]
      · cases h
    · cases h
  · cases h

end FatTree.Plain.K20.Proof
