import experiments.fattree.runs.trial.PG

/-!
# A route crossing a session

`exportRoute` then `importRoute`, with route-map policies, in terms of `rmSem`.
-/

namespace FT

open LeanBatfish LeanBatfish.Policy

theorem exportRoute_inv {c : Configuration} {s : Bgp.Session} {r x : Route}
    (h : Bgp.exportRoute c s r = .ok (some x)) :
    ∃ pre W o, Bgp.preExport s r = some pre ∧ c.routingPolicies.find? s.localEnd.af.exportPolicy = some W ∧
      process (Bgp.policyContext c s .out r) W pre = .ok o ∧ o.accepted = true ∧
      x = Bgp.postExport s r.nextHopIp? o.output := by
  unfold Bgp.exportRoute at h
  split at h
  · rename_i pre hpre
    simp only at h
    split at h
    · rename_i W hW
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i o ho
        split at h
        · simp [pure, Except.pure] at h
        · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
          rename_i hacc
          exact ⟨pre, W, o, hpre, hW, ho, by simpa using hacc, h.symm⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [pure, Except.pure] at h

theorem exportRoute_of {c : Configuration} {s : Bgp.Session} {r pre : Route} {W : RoutingPolicy}
    {out : Route} (hpre : Bgp.preExport s r = some pre)
    (hW : c.routingPolicies.find? s.localEnd.af.exportPolicy = some W)
    (hp : process (Bgp.policyContext c s .out r) W pre = .ok ⟨true, out⟩) :
    Bgp.exportRoute c s r = .ok (some (Bgp.postExport s r.nextHopIp? out)) := by
  unfold Bgp.exportRoute
  simp [hpre, hW, hp, bind, Except.bind, pure, Except.pure]

def impBase (s : Bgp.Session) (x : Route) (attrs : BgpAttrs) (nhip : Ip) : Route :=
  { x with
    admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp), nextHop := .ip nhip,
    protocol := if s.isEbgp then .bgp else .ibgp
    bgp := some { attrs with
      receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
      originMechanism := .learned
      receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }

theorem importRoute_inv {c : Configuration} {s : Bgp.Session} {x y : Route} {P : RoutingPolicy}
    (hP : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    (h : Bgp.importRoute c s x = .ok (some y)) :
    ∃ attrs nhip o, x.bgp = some attrs ∧ x.nextHopIp? = some nhip ∧
      process (Bgp.policyContext c s .in x) P (impBase s x attrs nhip) = .ok o ∧ o.accepted = true ∧
      y = o.output := by
  unfold Bgp.importRoute at h
  rw [hP] at h
  split at h
  · rename_i attrs hattrs
    simp only at h
    split at h
    · simp [pure, Except.pure] at h
    · split at h
      · rename_i nhip hnh
        change (process (Bgp.policyContext c s .in x) P (impBase s x attrs nhip) >>=
          fun o => pure (if o.accepted = true then some o.output else none)) = _ at h
        cases ho : process (Bgp.policyContext c s .in x) P (impBase s x attrs nhip) with
        | error e => rw [ho] at h; cases h
        | ok o =>
          rw [ho] at h
          simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          split at h
          · rename_i hacc
            simp only [Option.some.injEq] at h
            exact ⟨attrs, nhip, o, hattrs, hnh, ho, by simpa using hacc, h.symm⟩
          · cases h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
  · simp [pure, Except.pure] at h

theorem importRoute_of {c : Configuration} {s : Bgp.Session} {x : Route} {P : RoutingPolicy}
    {attrs : BgpAttrs} {nhip : Ip} {out : Route}
    (hP : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    (hb : x.bgp = some attrs) (hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = false)
    (hnh : x.nextHopIp? = some nhip)
    (hp : process (Bgp.policyContext c s .in x) P (impBase s x attrs nhip) = .ok ⟨true, out⟩) :
    Bgp.importRoute c s x = .ok (some out) := by
  unfold Bgp.importRoute
  rw [hP]
  simp only [hb, hloop, hnh]
  change (process (Bgp.policyContext c s .in x) P (impBase s x attrs nhip) >>=
    fun o => pure (if o.accepted = true then some o.output else none)) = _
  rw [hp]
  rfl

/-! ## Setters -/

def isSetterB (s : Statement) : Bool := (applySet default default s).isSome

theorem applySet_some (s : Statement) (h : isSetterB s = true) (o out : Route) :
    ∃ out', applySet o out s = some out' := by
  unfold isSetterB at h
  unfold applySet at h ⊢
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · rename_i es _ hne
      simp at h
  · first | (simp at h) | (split at h <;> simp_all)

theorem applySets_some (o : Route) : ∀ (sets : List Statement), sets.all isSetterB = true →
    ∀ out, ∃ out', applySets o out sets = some out' := by
  intro sets
  induction sets with
  | nil => intro _ out; exact ⟨out, rfl⟩
  | cons s ss ih =>
    intro h out
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨o1, h1⟩ := applySet_some s h.1 o out
    obtain ⟨o2, h2⟩ := ih h.2 o1
    exact ⟨o2, by simp [applySets, h1, h2]⟩

end FT
