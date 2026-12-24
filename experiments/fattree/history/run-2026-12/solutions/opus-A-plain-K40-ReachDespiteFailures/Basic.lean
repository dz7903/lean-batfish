import LeanBatfishLib

/-! Generic lemmas about BGP export/import used by the proof. -/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The export policy `name` of configuration `c` is Batfish's plain peer-export policy:
`if (call common) then exitAccept else exitReject`, with `common` returning true. -/
def exportShapeB (c : Configuration) (name : String) : Bool :=
  match c.routingPolicies.find? name with
  | none => false
  | some pol =>
    match pol.statements.toList with
    | [.ifThen (.call n) ts fs] =>
      (match ts.toList, fs.toList with
        | [.static .exitAccept], [.static .exitReject] => true
        | _, _ => false) &&
      (match c.routingPolicies.find? n with
        | some q => (match q.statements.toList with
          | [.static .returnTrue] => true
          | _ => false)
        | none => false)
    | _ => false

theorem exportShape_spec {c : Configuration} {name : String} (h : exportShapeB c name = true) :
    ∃ pol n q, c.routingPolicies.find? name = some pol ∧
      pol.statements = #[.ifThen (.call n) #[.static .exitAccept] #[.static .exitReject]] ∧
      c.routingPolicies.find? n = some q ∧ q.statements = #[.static .returnTrue] := by
  unfold exportShapeB at h
  split at h
  · cases h
  rename_i pol hpol
  split at h
  · rename_i n ts fs hst
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i hts hfs
      split at h2
      · rename_i q hq
        split at h2
        · rename_i hqs
          refine ⟨pol, n, q, hpol, ?_, hq, ?_⟩
          · cases pol with | mk nm st => cases st; simp_all; cases ts; cases fs; simp_all
          · cases q with | mk nm st => cases st; simp_all
        · cases h2
      · cases h2
    · cases h1
  · cases h

theorem callPolicy_export {ctx : Context} {pol q : RoutingPolicy} {n : String} {out : Route}
    (hpol : pol.statements = #[.ifThen (.call n) #[.static .exitAccept] #[.static .exitReject]])
    (hq : ctx.config.routingPolicies.find? n = some q) (hqs : q.statements = #[.static .returnTrue]) (f : Nat) :
    ((callPolicy (f + 5) pol).run ctx).run { output := out } =
      .ok ({ value := true, exit := true }, { output := out }) := by
  have e1 : ∀ s : State, callPolicy (f+2) q ctx s = .ok ({ value := true }, s) := by
    intro s
    rw [callPolicy, hqs]
    rfl
  have e2 : ∀ s : State, eval (f+3) (.call n) ctx s = .ok ({ value := true }, s) := by
    intro s
    rw [eval]
    simp only [lookupPolicy, bind, ReaderT.bind, StateT.bind, read, readThe, MonadReaderOf.read,
      ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, hq]
    simp only [e1]
    rfl
  have e3 : ∀ s : State, exec (f+4) (.ifThen (.call n) #[.static .exitAccept]
      #[.static .exitReject]) ctx s = .ok ({ value := true, exit := true }, s) := by
    intro s
    rw [exec]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [e2]
    rfl
  rw [callPolicy, hpol]
  simp only [ReaderT.run, StateT.run]
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [e3]
  rfl

theorem process_export {ctx : Context} {pol q : RoutingPolicy} {n : String} {out : Route}
    (hpol : pol.statements = #[.ifThen (.call n) #[.static .exitAccept] #[.static .exitReject]])
    (hq : ctx.config.routingPolicies.find? n = some q) (hqs : q.statements = #[.static .returnTrue]) :
    process ctx pol out = .ok ⟨true, out⟩ := by
  unfold process
  rw [show policyFuel = 251 + 5 from rfl, callPolicy_export hpol hq hqs]
  rfl

end FatTreeProof
