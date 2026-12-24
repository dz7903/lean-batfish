import LeanBatfishLib

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The policy starts with a clause that rejects every network the route-filter list `n`
permits, and `n` permits `p`. -/
def firstDenies (c : Configuration) (pol : RoutingPolicy) (p : Prefix) : Bool :=
  match pol.statements.toList with
  | .ifThen (.matchPrefixSet (.named n)) ts _ :: _ =>
      (match ts.toList with
       | [.traceable inner] => (match inner.toList with
          | [.static .returnFalse] => true
          | _ => false)
       | _ => false) &&
      (match c.routeFilterLists.find? n with
       | some l => l.permits p
       | none => false)
  | _ => false

theorem execAll_returnFalse (n : Nat) (ctx : Context) (s : State) :
    execAll (n + 4) #[.traceable #[.static .returnFalse]] ctx s =
      .ok (some { ret := true, value := false }, s) := by
  simp [execAll, exec, staticStatement, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, bind, pure, Except.bind, Except.pure, forIn, ForIn.forIn, ForInStep]

theorem process_firstDenies {ctx : Context} {pol : RoutingPolicy} {out : Route} {o : Outcome}
    (hc : firstDenies ctx.config pol ctx.original.network = true)
    (h : Policy.process ctx pol out = .ok o) : o.accepted = false := by
  unfold firstDenies at hc
  split at hc
  · rename_i n ts fs rest hst
    simp only [Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    split at h1 <;> try contradiction
    rename_i inner hts
    split at h1 <;> try contradiction
    rename_i hinner
    split at h2 <;> try contradiction
    rename_i l hl
    have hts : ts = #[.traceable inner] := by
      rw [show ts = ts.toList.toArray by simp, hts]
    have hinner : inner = #[.static .returnFalse] := by
      rw [show inner = inner.toList.toArray by simp, hinner]
    subst hts hinner
    unfold Policy.process at h
    rw [show policyFuel = 255 + 1 from rfl, callPolicy, ← Array.forIn_toList, hst, List.forIn_cons] at h
    rw [show (255:Nat) = 254 + 1 from rfl, exec] at h
    simp only [] at h
    rw [show (254:Nat) = 253 + 1 from rfl, eval] at h
    simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, read, ReaderT.read, MonadReaderOf.read, pure, ReaderT.pure, StateT.pure, Except.pure, hl, h2] at h
    simp only [readThe, MonadReaderOf.read, ReaderT.read, ReaderT.pure, StateT.pure, pure, Except.pure, hl, h2, ite_true, ite_false, Bool.false_eq_true] at h
    rw [show (253 + 1 : Nat) = 250 + 4 from rfl] at h
    simp only [ReaderT.bind, StateT.bind, bind, Except.bind] at h
    simp [execAll_returnFalse, ReaderT.pure, ReaderT.bind, StateT.pure, pure, Except.pure, bind, Except.bind] at h
    rw [← h]
  · contradiction


/-- A session whose import policy starts by rejecting the route's network imports nothing. -/
theorem importRoute_firstDenies {c : Configuration} {s : Bgp.Session} {r z : Route}
    {pol : RoutingPolicy} (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (hc : firstDenies c pol r.network = true) (h : Bgp.importRoute c s r = .ok (some z)) : False := by
  unfold Bgp.importRoute at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  rotate_left
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rw [hpol] at h
        simp only [] at h
        cases hp : Policy.process (Bgp.policyContext c s .in r) pol _ with
        | error e => rw [hp] at h; simp at h
        | ok o =>
          rw [hp] at h
          have := process_firstDenies (ctx := Bgp.policyContext c s .in r) hc hp
          simp [this] at h
      · simp [throw, throwThe, MonadExceptOf.throw, Except.bind] at h

end FatTree.Open.K4.Trial
