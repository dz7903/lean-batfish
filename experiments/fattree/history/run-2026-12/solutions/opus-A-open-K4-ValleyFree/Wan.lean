import LeanBatfishLib

/-!
# Policies whose first clause rejects a network

A routing policy whose first statement is `if <network in prefix list> then return false`
rejects every route whose network the list permits, whatever its other attributes.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Policy

set_option linter.unusedSimpArgs false

/-- The first statement of `p` rejects the routes for network `n`. -/
def firstRejects (c : Configuration) (p : RoutingPolicy) (n : Prefix) : Bool :=
  match p.statements.toList with
  | Statement.ifThen (BooleanExpr.matchPrefixSet (PrefixSetExpr.named name)) ts _ :: _ =>
    (match c.routeFilterLists.find? name with | some l => l.permits n | none => false) &&
    (match ts.toList with
      | [Statement.traceable inner] =>
        (match inner.toList with | [Statement.static .returnFalse] => true | _ => false)
      | _ => false)
  | _ => false

theorem exec_first (n : Nat) (ctx : Context) (s : State) (pname : String) (fs : Array Statement)
    (l : RouteFilterList) (hfind : ctx.config.routeFilterLists.find? pname = some l)
    (hl : l.permits ctx.original.network = true) :
    exec (n + 6) (Statement.ifThen (BooleanExpr.matchPrefixSet (PrefixSetExpr.named pname))
        #[Statement.traceable #[Statement.static StaticStatementType.returnFalse]] fs) ctx s
      = .ok ({ value := false, ret := true }, s) := by
  simp only [exec, eval, execAll, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil, staticStatement]
  simp [hfind, hl, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, read, ReaderT.read, MonadReaderOf.read, readThe]

theorem process_rejects {ctx : Context} {p : RoutingPolicy} {out : Route}
    (h : firstRejects ctx.config p ctx.original.network = true) :
    ∃ o, process ctx p out = .ok o ∧ o.accepted = false := by
  obtain ⟨name, ⟨stmts⟩⟩ := p
  unfold firstRejects at h
  simp only at h
  split at h
  · rename_i lst pname ts fs rest
    simp only [Bool.and_eq_true] at h
    obtain ⟨hl, ht⟩ := h
    split at hl
    · rename_i l hfind
      split at ht
      · rename_i inner hts
        split at ht
        · rename_i hinner
          obtain ⟨ts⟩ := ts
          obtain ⟨inner⟩ := inner
          simp only at hts hinner
          subst hts hinner
          unfold process
          rw [show policyFuel = 255 + 1 from rfl]
          simp only [callPolicy, ← Array.forIn_toList, List.forIn_cons]
          simp [exec_first 249 ctx _ pname fs l hfind hl, ReaderT.run, StateT.run, bind, ReaderT.bind,
            StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
        · simp at ht
      · simp at ht
    · simp at hl
  · simp at h

/-- The import policy of session `s` (seen from the receiver), if any. -/
def importPolicyOf (c : Configuration) (s : Bgp.Session) : Option RoutingPolicy :=
  s.localEnd.af.importPolicy.bind c.routingPolicies.find?

theorem importRoute_rejects {c : Configuration} {s : Bgp.Session} {x : Route}
    (hnh : x.nextHopIp?.isSome = true) {p : RoutingPolicy} (hp : importPolicyOf c s = some p)
    (hrej : firstRejects c p x.network = true) : Bgp.importRoute c s x = .ok none := by
  unfold Bgp.importRoute
  unfold importPolicyOf at hp
  cases hb : x.bgp with
  | none => rfl
  | some attrs =>
    simp only
    split
    · rfl
    · cases hn : x.nextHopIp? with
      | none => rw [hn] at hnh; cases hnh
      | some nh =>
        simp only [hp]
        obtain ⟨o, ho, hacc⟩ := process_rejects (ctx := Bgp.policyContext c s .in x)
          (p := p) (out := { x with
            admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp)
            nextHop := .ip nh, protocol := if s.isEbgp then .bgp else .ibgp
            bgp := some { attrs with
              receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp)
              originMechanism := .learned
              receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } })
          hrej
        simp [ho, hacc, bind, Except.bind, pure, Except.pure]

end FatTree.Trial
