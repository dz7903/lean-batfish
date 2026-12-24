import LeanBatfishLib

/-!
# A route map whose first clause denies a prefix list rejects every route in it

Used for the cores' import policy `FROM-WAN`, which starts by denying the prefix list
`INTERNAL`: whatever the WAN announces for a fabric prefix, the core takes nothing.
-/

namespace FatTree.Open.K4.Wan

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The policy's first statement is `if <prefix list nm> then return false else ...`, and the
prefix list permits `n`. -/
def rejectsFirst (c : Configuration) (P : RoutingPolicy) (n : Prefix) : Bool :=
  match P.statements.toList with
  | .ifThen (.matchPrefixSet (.named nm)) ts _ :: _ =>
    (match ts.toList with
      | [.traceable inner] => (match inner.toList with
        | [.static .returnFalse] => true
        | _ => false)
      | _ => false) &&
    (match c.routeFilterLists.find? nm with
      | some l => l.permits n
      | none => false)
  | _ => false

theorem exec_rf (n : Nat) : exec (n+3) (.traceable #[.static .returnFalse]) =
    (pure {ret := true, value := false} : PolicyM Result) := by
  rw [exec, execAll]
  simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil]
  rw [exec]
  funext ctx s
  simp [staticStatement, bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure,
    Except.bind, Except.pure]

theorem execAll_rf (n : Nat) : execAll (n+4) #[.traceable #[.static .returnFalse]] =
    (pure (some {ret := true, value := false}) : PolicyM (Option Result)) := by
  rw [execAll]
  simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil, exec_rf]
  funext ctx s
  simp [bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure]

theorem execAll_rf254 : execAll 254 #[.traceable #[.static .returnFalse]] =
    (pure (some {ret := true, value := false}) : PolicyM (Option Result)) := execAll_rf 250

theorem process_rejects' {ctx : Context} {P : RoutingPolicy} {b : Route} (nm : String)
    (fs : Array Statement) (rest : List Statement) (l : RouteFilterList)
    (hl : ctx.config.routeFilterLists.find? nm = some l) (h2 : l.permits ctx.original.network = true)
    (hP : P.statements = (Statement.ifThen (BooleanExpr.matchPrefixSet (PrefixSetExpr.named nm))
      #[Statement.traceable #[Statement.static StaticStatementType.returnFalse]] fs :: rest).toArray) :
    ∃ o, Policy.process ctx P b = .ok o ∧ o.accepted = false := by
  unfold Policy.process
  simp only [policyFuel, callPolicy, hP]
  simp only [List.forIn_toArray, List.forIn_cons]
  rw [show (255:Nat) = 254+1 from rfl, exec]
  rw [show (254:Nat) = 253+1 from rfl, eval]
  simp only [read, ReaderT.read, MonadReader.read, MonadReaderOf.read, readThe, bind, ReaderT.bind,
    StateT.bind, pure, ReaderT.pure, StateT.pure, ReaderT.run, StateT.run, Except.bind, Except.pure,
    hl, h2, Nat.reduceAdd, ite_true]
  simp only [execAll_rf254]
  simp [bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure]

theorem process_rejects {ctx : Context} {P : RoutingPolicy} {b : Route}
    (h : rejectsFirst ctx.config P ctx.original.network = true) :
    ∃ o, Policy.process ctx P b = .ok o ∧ o.accepted = false := by
  unfold rejectsFirst at h
  split at h
  · rename_i nm ts fs rest hst
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i inner hts
      split at h1
      · rename_i hinner
        split at h2
        · rename_i l hl
          have hP : P.statements = (.ifThen (.matchPrefixSet (.named nm)) ts fs :: rest).toArray := by
            rw [← Array.toArray_toList (xs := P.statements), hst]
          have hts' : ts = #[.traceable inner] := by rw [← Array.toArray_toList (xs := ts), hts]
          have hin' : inner = #[.static .returnFalse] := by
            rw [← Array.toArray_toList (xs := inner), hinner]
          subst hts' hin'
          exact process_rejects' nm fs rest l hl h2 hP
        · cases h2
      · cases h1
    · cases h1
  · cases h

/-- The import policy of session `s` rejects routes for network `n`. -/
def importRejects (c : Configuration) (s : Bgp.Session) (n : Prefix) : Bool :=
  match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | some P => rejectsFirst c P n
  | none => false

/-- A route with a next-hop address, for a network the import policy rejects, is not imported. -/
theorem importRoute_none {c : Configuration} {s : Bgp.Session} {r : Route}
    (h : importRejects c s r.network = true) (hnh : r.nextHopIp?.isSome = true) :
    Bgp.importRoute c s r = .ok none := by
  unfold importRejects at h
  split at h
  · rename_i P hP
    unfold Bgp.importRoute
    cases hb : r.bgp with
    | none => rfl
    | some attrs =>
      obtain ⟨ip, hip⟩ := Option.isSome_iff_exists.mp hnh
      obtain ⟨o, ho, hacc⟩ := process_rejects (ctx := Bgp.policyContext c s .in r)
        (P := P) (b := { r with
          admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp),
          nextHop := .ip ip, protocol := if s.isEbgp then .bgp else .ibgp
          bgp := some { attrs with
            receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
            originMechanism := .learned
            receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } })
        h
      simp only [bind, Except.bind, pure, Except.pure, hip, hP]
      split
      · rfl
      · simp only [ho, hacc]
        rfl
  · cases h

end FatTree.Open.K4.Wan
