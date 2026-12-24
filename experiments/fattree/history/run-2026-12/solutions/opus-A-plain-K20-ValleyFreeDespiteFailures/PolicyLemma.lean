import LeanBatfish

set_option linter.unusedSimpArgs false
namespace FatTree.Plain.K20.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The policy is `if (call n) then exitAccept else exitReject`, and `n` returns true. -/
def acceptAllB (c : Configuration) (P : RoutingPolicy) : Bool :=
  match P.statements.toList with
  | [Statement.ifThen (BooleanExpr.call n) ts fs] =>
    (match ts.toList, fs.toList with
     | [Statement.static .exitAccept], [Statement.static .exitReject] => true
     | _, _ => false) &&
    (match c.routingPolicies.find? n with
     | some Q => (match Q.statements.toList with
        | [Statement.static .returnTrue] => true
        | _ => false)
     | none => false)
  | _ => false

theorem arr_of_toList {xs : Array Statement} {l : List Statement} (h : xs.toList = l) :
    xs = l.toArray := by
  cases xs; simp_all

theorem process_acceptAll (ctx : Context) (P : RoutingPolicy) (h : acceptAllB ctx.config P = true)
    (r : Route) : Policy.process ctx P r = .ok { accepted := true, output := r } := by
  unfold acceptAllB at h
  split at h
  next n ts fs hP =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1 <;> try cases h1
    next hts hfs =>
    split at h2 <;> try cases h2
    next Q hQ =>
    split at h2 <;> try cases h2
    next hQs =>
    have hP' := arr_of_toList hP
    have hQ' := arr_of_toList hQs
    have hts' := arr_of_toList hts
    have hfs' := arr_of_toList hfs
    simp only [Policy.process, policyFuel]
    rw [show (256:Nat) = 255 + 1 from rfl, callPolicy, hP']
    simp only [Array.forIn'_eq_forIn', List.forIn'_toArray, List.forIn'_cons, List.forIn'_nil, forIn'_eq_forIn, List.forIn_toArray, List.forIn_cons, List.forIn_nil]
    rw [show (255:Nat) = 254 + 1 from rfl, exec]
    rw [show (254:Nat) = 253 + 1 from rfl, eval]
    simp [lookupPolicy, hQ, hQ', hts', hfs', callPolicy.eq_2, exec.eq_2, execAll.eq_2, staticStatement, StateT.run, ReaderT.run, bind, pure, StateT.bind, ReaderT.bind, StateT.pure, ReaderT.pure, Except.bind, Except.pure, get, set, modify, modifyGet, getThe, MonadStateOf.get, StateT.get, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, StateT.set, MonadStateOf.set, StateT.modifyGet, MonadStateOf.modifyGet, liftM, monadLift, MonadLift.monadLift, StateT.lift, readThe, MonadReaderOf.read, ReaderT.read]
  · cases h

end FatTree.Plain.K20.Proof
