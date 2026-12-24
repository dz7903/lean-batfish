import LeanBatfishLib

/-!
# Policies that surely reject a network

A small analysis: a chain of route-map clauses `if match prefix-list L then return false else …`
rejects every route whose network a clause's list permits, when the earlier lists do not.
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Policy

/-- The statement returns *false* (a clause body `traceable [returnFalse]`). -/
def retFalse : Nat → Statement → Bool
  | _ + 3, .traceable inner => match inner.toList with
    | [.static .returnFalse] => true
    | _ => false
  | _, _ => false

/-- The statement surely returns *false* for routes of network `n`. -/
def rejStmt (c : Configuration) (n : Prefix) : Nat → Statement → Bool
  | f + 2, .ifThen (.matchPrefixSet (.named name)) ts fs =>
    match c.routeFilterLists.find? name with
    | some l =>
      if l.permits n then (match ts.toList with | [t] => retFalse f t | _ => false)
      else (match fs.toList with | st :: _ => rejStmt c n f st | [] => false)
    | none => false
  | _, _ => false

/-- The outcome of a statement that returns false. -/
def RetF (r : Result) : Prop := r.exit = false ∧ r.ret = true ∧ r.value = false

theorem retFalse_spec : ∀ (f : Nat) (st : Statement), retFalse f st = true →
    ∀ (ctx : Context) (s : State), ∃ r s', exec f st ctx s = .ok (r, s') ∧ RetF r := by
  intro f st h ctx s
  match f, st, h with
  | f + 3, .traceable inner, h =>
    simp only [retFalse] at h
    split at h
    · rename_i hin
      have : inner = #[.static .returnFalse] := by
        cases inner; simp_all
      subst this
      refine ⟨{ ret := true, value := false }, s, ?_, ?_⟩
      · simp [exec, execAll, staticStatement]
        rfl
      · simp [RetF]
    · cases h

theorem rejStmt_spec (c : Configuration) (n : Prefix) : ∀ (f : Nat) (st : Statement),
    rejStmt c n f st = true →
    ∀ (ctx : Context) (s : State), ctx.config = c → ctx.original.network = n →
      ∃ r s', exec f st ctx s = .ok (r, s') ∧ RetF r := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
  intro st h ctx s hc hn
  match f, st, h with
  | f + 2, .ifThen (.matchPrefixSet (.named name)) ts fs, h =>
    simp only [rejStmt] at h
    split at h
    · rename_i l hl
      split at h
      · rename_i hp
        split at h
        · rename_i t ht
          obtain ⟨r, s', he, hr⟩ := retFalse_spec f t h ctx s
          have hts : ts = #[t] := by cases ts; simp_all
          subst hts
          refine ⟨r, s', ?_, hr⟩
          obtain ⟨h1, h2, h3⟩ := hr
          simp [exec, eval, execAll, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read,
            StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, hc, hn, hl, hp, he, h1, h2]
        · cases h
      · rename_i hp
        split at h
        · rename_i st rest hfs
          obtain ⟨r, s', he, hr⟩ := ih f (by omega) st h ctx s hc hn
          have hfs' : fs = (st :: rest).toArray := by cases fs; simp_all
          subst hfs'
          refine ⟨r, s', ?_, hr⟩
          obtain ⟨h1, h2, h3⟩ := hr
          simp [exec, eval, execAll, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read,
            StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, hc, hn, hl, hp, he, h1, h2]
        · cases h
    · cases h

theorem process_reject {ctx : Context} {P : RoutingPolicy} {out : Route} {st : Statement}
    {rest : List Statement} (hst : P.statements.toList = st :: rest)
    (hrej : rejStmt ctx.config ctx.original.network 255 st = true) :
    ∃ o, Policy.process ctx P out = .ok o ∧ o.accepted = false := by
  obtain ⟨r, s', he, h1, h2, h3⟩ := rejStmt_spec _ _ 255 st hrej ctx { output := out } rfl rfl
  have hP : P = { name := P.name, statements := (st :: rest).toArray } := by
    cases P; simp only at hst ⊢; rw [← hst]
  rw [hP]
  refine ⟨{ accepted := false, output := s'.output }, ?_, rfl⟩
  simp [Policy.process, callPolicy, policyFuel, bind, ReaderT.bind, StateT.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, Except.bind, ReaderT.run, StateT.run, he, h1, h2, h3]

theorem importRoute_reject {c : Configuration} {s : Bgp.Session} {x : Route} {P : RoutingPolicy}
    {st : Statement} {rest : List Statement}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    (hst : P.statements.toList = st :: rest) (hrej : rejStmt c x.network 255 st = true)
    (hnh : x.nextHopIp?.isSome = true) :
    Bgp.importRoute c s x = .ok none := by
  unfold Bgp.importRoute
  cases hb : x.bgp with
  | none => rfl
  | some attrs =>
    simp only []
    split
    · rfl
    · obtain ⟨nh, hnh'⟩ := Option.isSome_iff_exists.mp hnh
      simp only [hnh', hpol]
      obtain ⟨o, ho, hacc⟩ := process_reject (out := { x with
          admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp),
          nextHop := .ip nh, protocol := if s.isEbgp then .bgp else .ibgp
          bgp := some { attrs with
            receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
            originMechanism := .learned
            receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } })
        (ctx := Bgp.policyContext c s .in x) hst hrej
      simp [ho, hacc, bind, Except.bind, pure, Except.pure]

open LeanBatfish.Model in
theorem collect_filter {α β : Type} (xs : List α) (f : α → EvalM (Array β)) (q : α → Bool)
    (h : ∀ a ∈ xs, q a = false → f a = pure #[]) :
    Router.collect xs f = Router.collect (xs.filter q) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    cases hq : q x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hq]), ← ih', Router.collect, h x (by simp) hq]
      simp only [bind, Except.bind, pure, Except.pure]
      cases Router.collect xs f <;> simp
    | true =>
      rw [List.filter_cons_of_pos (by simp [hq]), Router.collect, Router.collect, ih']

open LeanBatfish.Model in
theorem step_filter (net : Array Router) (r : Router) (X : Nat → RouterState) (input : Input)
    (q : Ip × Route → Bool)
    (h : ∀ a ∈ input, q a = false → ∀ e, r.externalPeers.find? (·.1 == a.1) = some e →
      Bgp.importRoute r.config e.2 a.2 = .ok none) :
    r.step net X input = r.step net X (input.filter q) := by
  simp only [Router.step, Router.bgpStep]
  rw [collect_filter input.toList _ q, Array.toList_filter]
  intro a ha hq
  split
  · rfl
  · rename_i e he
    rw [h a (Array.mem_toList_iff.mp ha) hq _ he]
    rfl

end FatTree.Open.K20.Trial
