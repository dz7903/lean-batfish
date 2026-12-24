import LeanBatfishLib

/-!
# Policies that accept every route unchanged

Batfish's peer export policy for a Cisco neighbor without a route map:
`if (call common) then exitAccept else exitReject`, where the common export policy is
`returnTrue`. Running it accepts the route and leaves the output route unchanged.
-/

namespace Trial

open LeanBatfish LeanBatfish.Policy

/-- The common policy `cn` is just `returnTrue`. -/
def isReturnTrue (c : Configuration) (cn : String) : Bool :=
  match c.routingPolicies.find? cn with
  | some cp => match cp.statements.toList with
    | [.static .returnTrue] => true
    | _ => false
  | none => false

/-- The policy `name` is `if (call cn) then exitAccept else exitReject`, with `cn` returning
true. -/
def acceptAllB (c : Configuration) (name : String) : Bool :=
  match c.routingPolicies.find? name with
  | some pol => match pol.statements.toList with
    | [.ifThen (.call cn) ts fs] =>
      (match ts.toList, fs.toList with
        | [.static .exitAccept], [.static .exitReject] => true
        | _, _ => false) && isReturnTrue c cn
    | _ => false
  | none => false

set_option linter.unusedSimpArgs false

theorem accA (f : Nat) (ctx : Context) (cp : RoutingPolicy)
  (e4 : cp.statements = #[.static .returnTrue]) (s : State) :
  callPolicy (f+2) cp ctx s = .ok ({ value := true }, s) := by
  obtain ⟨nm, sts⟩ := cp
  subst e4
  rfl

theorem accB (f : Nat) (ctx : Context) (cn : String) (cp : RoutingPolicy) (hcp : ctx.config.routingPolicies.find? cn = some cp)
  (e4 : cp.statements = #[.static .returnTrue]) (s : State) :
  eval (f+3) (.call cn) ctx s = .ok ({ value := true }, s) := by
  have hl : lookupPolicy cn ctx s = .ok (some cp, s) := by
    show Except.ok (ctx.config.routingPolicies.find? cn, s) = _
    rw [hcp]
  simp only [eval, bind, ReaderT.bind, StateT.bind, Except.bind, hl]
  simp [accA f ctx cp e4, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, ReaderT.read, read, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure, StateT.pure, Except.pure, bind, ReaderT.bind, StateT.bind, Except.bind]

theorem accC (f : Nat) (ctx : Context) (cn : String) (cp : RoutingPolicy) (hcp : ctx.config.routingPolicies.find? cn = some cp)
  (e4 : cp.statements = #[.static .returnTrue]) (s : State) (pol : RoutingPolicy)
  (e1 : pol.statements = #[.ifThen (.call cn) #[.static .exitAccept] #[.static .exitReject]]) :
  callPolicy (f+5) pol ctx s = .ok ({ value := true, exit := true }, s) := by
  have hB : eval (f+3) (.call cn) ctx s = .ok ({ value := true }, s) := accB f ctx cn cp hcp e4 s
  obtain ⟨nm, sts⟩ := pol
  subst e1
  have hX : exec (f+4) (.ifThen (.call cn) #[.static .exitAccept] #[.static .exitReject]) ctx s = .ok ({ value := true, exit := true }, s) := by
    simp only [exec, bind, ReaderT.bind, StateT.bind, Except.bind, hB]
    rfl
  simp only [callPolicy, bind, ReaderT.bind, StateT.bind, Except.bind]
  simp [hX, pure, ReaderT.pure, StateT.pure, Except.pure, bind, ReaderT.bind, StateT.bind, Except.bind]

theorem accD (ctx : Context) (cn : String) (cp : RoutingPolicy) (hcp : ctx.config.routingPolicies.find? cn = some cp)
  (e4 : cp.statements = #[.static .returnTrue]) (r : Route) (pol : RoutingPolicy)
  (e1 : pol.statements = #[.ifThen (.call cn) #[.static .exitAccept] #[.static .exitReject]]) :
  process ctx pol r = .ok ⟨true, r⟩ := by
  have := accC 251 ctx cn cp hcp e4 { output := r } pol e1
  simp only [process, policyFuel]
  simp only [StateT.run, ReaderT.run, bind, Except.bind]
  rw [this]
  rfl

theorem acceptAll_process {c : Configuration} {name : String} (h : acceptAllB c name = true)
    (ctx : Context) (hctx : ctx.config = c) (r : Route) :
    ∃ pol, c.routingPolicies.find? name = some pol ∧ process ctx pol r = .ok ⟨true, r⟩ := by
  unfold acceptAllB at h
  split at h
  · rename_i pol hpol
    refine ⟨pol, hpol, ?_⟩
    split at h
    · rename_i cn ts fs hst
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h1
      · rename_i hts hfs
        unfold isReturnTrue at h2
        split at h2
        · rename_i cp hcp
          split at h2
          · rename_i hcs
            have e1 : pol.statements = #[.ifThen (.call cn) ts fs] := by
              cases hp : pol.statements; simp_all
            have e2 : ts = #[.static .exitAccept] := by cases ts; simp_all
            have e3 : fs = #[.static .exitReject] := by cases fs; simp_all
            have e4 : cp.statements = #[.static .returnTrue] := by
              cases hp : cp.statements; simp_all
            subst e2 e3 hctx
            exact accD ctx cn cp hcp e4 r pol e1
          · simp at h2
        · simp at h2
      · simp at h1
    · simp at h
  · simp at h

end Trial
