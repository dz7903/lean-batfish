import LeanBatfishLib
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

namespace FatTree.Plain.K20.Proof

/-- The shape of the export policies: call `n` and accept if it returns true. -/
def exportShape (c : Configuration) (pol : RoutingPolicy) : Bool :=
  match pol.statements.toList with
  | [.ifThen (.call n) ts fs] =>
    (match ts.toList, fs.toList with
     | [.static .exitAccept], [.static .exitReject] => true
     | _, _ => false) &&
    (match c.routingPolicies.find? n with
     | some cp => match cp.statements.toList with
       | [.static .returnTrue] => true
       | _ => false
     | none => false)
  | _ => false

theorem process_exportShape {ctx : Context} {pol : RoutingPolicy} (h : exportShape ctx.config pol = true)
    (out : Route) : Policy.process ctx pol out = .ok { accepted := true, output := out } := by
  unfold exportShape at h
  split at h <;> try cases h
  rename_i n ts fs hst
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h1 <;> try cases h1
  rename_i hts hfs
  split at h2 <;> try cases h2
  rename_i cp hcp
  split at h2 <;> try cases h2
  rename_i hcs
  have e1 : pol.statements = #[.ifThen (.call n) ts fs] := by
    cases hp : pol.statements; simp_all
  have e2 : ts = #[.static .exitAccept] := by cases ts; simp_all
  have e3 : fs = #[.static .exitReject] := by cases fs; simp_all
  have e4 : cp.statements = #[.static .returnTrue] := by cases hq : cp.statements; simp_all
  subst e2 e3
  unfold Policy.process
  rw [show policyFuel = 255 + 1 from rfl, Policy.callPolicy, e1]
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, List.toList_toArray]
  rw [show (255:Nat) = 254 + 1 from rfl, Policy.exec]
  rw [show (254:Nat) = 253 + 1 from rfl, Policy.eval]
  simp only [Policy.lookupPolicy, ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  simp only [StateT.run, readThe, MonadReaderOf.read, ReaderT.read, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, Except.bind, Except.pure]
  simp only [pure, StateT.pure, Except.pure, bind, StateT.bind, Except.bind, ReaderT.bind, ReaderT.pure, hcp]
  rw [show (253:Nat) = 252 + 1 from rfl, Policy.callPolicy, e4]
  rfl

end FatTree.Plain.K20.Proof
