import experiments.fattree.runs.trial.OracleSound

/-!
# What a link does to a route of the sender's interface
-/

namespace Company.Regions.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-! ## Policies -/

theorem process_sound {c : Configuration} {O : Oracle} {ctx : Context} {orig out0 : Route}
    {pol : RoutingPolicy} {o : Outcome} (hG : Good c O ctx orig) (h : process ctx pol out0 = .ok o)
    {outs : List (Policy.Result × AS)} (ha : acallList c O 255 pol.statements.toList {} = some outs) :
    ∃ r a, (r, a) ∈ outs ∧ o.accepted = r.value ∧ o.output = applyWs orig a.writes out0 := by
  simp only [process, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    obtain ⟨r, s⟩ := v
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hs : (({} : AS).toState orig out0) = ({ output := out0 } : State) := rfl
    rw [policyFuel, show (256 : Nat) = 255 + 1 from rfl, callPolicy_eq] at hv
    have hv' : callL 255 pol.statements.toList ctx (({} : AS).toState orig out0) = .ok (r, s) := hv
    obtain ⟨a, hm, rfl⟩ := sound_callL ((sound_all (out0 := out0) hG) 255) _ {} outs ha r _ hv'
    exact ⟨r, a, hm, by simp [AS.toState], rfl⟩

/-! ## Writes -/

theorem applyWs_append' (orig : Route) (ws : List W) (w : W) (r : Route) :
    applyWs orig (ws ++ [w]) r = w.apply orig (applyWs orig ws r) := by
  simp [applyWs, List.foldl_append]

theorem lastComms_append (ws : List W) (w : W) :
    lastComms (ws ++ [w]) = match w with | .comms lit => some lit | _ => lastComms ws := by
  simp only [lastComms, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases w <;> rfl

def lcStep (acc : Option (Array Community)) (w : W) : Option (Array Community) :=
  match w with | .comms lit => some lit | _ => acc

theorem lastComms_eq (ws : List W) : lastComms ws = ws.foldl lcStep none := rfl

/-- The attributes the writes keep. -/
theorem applyWs_keeps (orig : Route) : ∀ (ws : List W) (r : Route),
    (applyWs orig ws r).network = r.network ∧ (applyWs orig ws r).generated = r.generated ∧
    (applyWs orig ws r).nonRouting = r.nonRouting ∧ (applyWs orig ws r).nextHop = r.nextHop ∧
    (applyWs orig ws r).bgp.isSome = r.bgp.isSome ∧ (applyWs orig ws r).asPath = r.asPath
  | [], r => by simp [applyWs]
  | w :: ws, r => by
    have := applyWs_keeps orig ws (w.apply orig r)
    simp only [applyWs, List.foldl_cons] at this ⊢
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
    cases w <;> cases hb : r.bgp <;> simp [W.apply, Route.modifyBgp, Route.asPath, hb]

theorem applyWs_comms (orig : Route) : ∀ (ws : List W) (r : Route) (acc : Option (Array Community)) (base : CommunitySet),
    r.bgp.isSome = true →
    r.communities = (match acc with | some lit => unionComms orig.communities lit | none => base) →
    (applyWs orig ws r).communities =
      (match ws.foldl lcStep acc with | some lit => unionComms orig.communities lit | none => base)
  | [], r, acc, base, _, h => by simpa [applyWs] using h
  | w :: ws, r, acc, base, hb, h => by
    simp only [applyWs, List.foldl_cons] at *
    apply applyWs_comms orig ws (w.apply orig r) (lcStep acc w) base
    · cases w <;> cases hr : r.bgp <;> simp_all [W.apply, Route.modifyBgp]
    · cases w <;> cases hr : r.bgp <;> simp_all [W.apply, Route.modifyBgp, lcStep, Route.communities]

/-! ## Export and import -/

theorem exportRoute_some {c : Configuration} {s : Bgp.Session} {r e : Route}
    (h : Bgp.exportRoute c s r = .ok (some e)) :
    ∃ pre pol o, Bgp.preExport s r = some pre ∧ c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol ∧
      process (Bgp.policyContext c s .out r) pol pre = .ok o ∧ o.accepted = true ∧
      e = Bgp.postExport s r.nextHopIp? o.output := by
  unfold Bgp.exportRoute at h
  cases hpre : Bgp.preExport s r with
  | none => simp [hpre, pure, Except.pure] at h
  | some pre =>
    simp only [hpre] at h
    cases hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => simp [hpol, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
    | some pol =>
      simp only [hpol, bind, Except.bind] at h
      cases ho : process (Bgp.policyContext c s .out r) pol pre with
      | error err => simp [ho] at h
      | ok o =>
        simp only [ho] at h
        cases hacc : o.accepted
        · simp [hacc, pure, Except.pure] at h
        · simp only [hacc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
            Except.ok.injEq, Option.some.injEq] at h
          exact ⟨pre, pol, o, rfl, rfl, ho, hacc, h.symm⟩

theorem preExport_some {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    pre.network = r.network ∧ pre.generated = r.generated ∧ pre.nonRouting = false ∧
    pre.nextHop = .discard ∧ pre.bgp.isSome = true ∧ pre.asPath = r.asPath ∧ pre.communities = r.communities := by
  simp only [Bgp.preExport, bind, Option.bind_eq_some_iff] at h
  obtain ⟨attrs, hattrs, h⟩ := h
  simp only [guard, failure, Option.pure_def] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, cl, _, h⟩ := h
  simp only [Option.some.injEq] at h
  subst h
  simp [Route.asPath, Route.communities, hattrs]

theorem contains_filter (s : CommunitySet) (p : Community → Bool) (c : Community) :
    (s.filter p).contains c = (s.contains c && p c) := by
  simp only [CommunitySet.filter, CommunitySet.contains]
  rw [Bool.eq_iff_iff, Array.contains_iff, Bool.and_eq_true, Array.contains_iff, Array.mem_filter]

theorem postExport_facts (s : Bgp.Session) (nh : Option Ip) (o : Route) (hb : o.bgp.isSome = true)
    (heb : s.isEbgp = true) (hsc : s.localEnd.af.capabilities.sendCommunity = true)
    (hse : s.localEnd.af.capabilities.sendExtendedCommunity = false) (hnh : o.nextHopIp? = none) :
    (Bgp.postExport s nh o).network = o.network ∧ (Bgp.postExport s nh o).generated = o.generated ∧
    (Bgp.postExport s nh o).nonRouting = o.nonRouting ∧ (Bgp.postExport s nh o).bgp.isSome = true ∧
    (Bgp.postExport s nh o).asPath = #[AsSet.single s.localAs] ++ o.asPath ∧
    (Bgp.postExport s nh o).nextHop = .ip s.localIp ∧
    (∀ c, (Bgp.postExport s nh o).communities.contains c =
      (o.communities.contains c && c.isStandard && c.isTransitive)) := by
  obtain ⟨attrs, ha⟩ := Option.isSome_iff_exists.mp hb
  simp only [Bgp.postExport, ha, Option.getD_some, heb, hsc, hse, hnh, ↓reduceIte, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, Route.asPath, Route.communities, Option.map_some, Option.getD_some,
    Option.isSome_some, true_and, Bgp.dropNonTransitive]
  intro c
  simp [contains_filter, Bool.and_assoc]

/-- The route an import starts from. -/
def importBase (s : Bgp.Session) (e : Route) (attrs : BgpAttrs) (nhip : Ip) : Route :=
  { e with
    admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp), nextHop := .ip nhip
    protocol := if s.isEbgp then .bgp else .ibgp
    bgp := some { attrs with
      receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp)
      originMechanism := .learned
      receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }

theorem importRoute_some {c : Configuration} {s : Bgp.Session} {e z : Route}
    (h : Bgp.importRoute c s e = .ok (some z)) :
    ∃ attrs nhip, e.bgp = some attrs ∧ Bgp.AsPath.containsAs attrs.asPath s.localAs = false ∧
      e.nextHopIp? = some nhip ∧
        ((s.localEnd.af.importPolicy.bind c.routingPolicies.find? = none ∧ z = importBase s e attrs nhip) ∨
         ∃ pol o, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol ∧
           process (Bgp.policyContext c s .in e) pol (importBase s e attrs nhip) = .ok o ∧
           o.accepted = true ∧ z = o.output) := by
  unfold Bgp.importRoute at h
  cases hb : e.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hn : e.nextHopIp? with
      | none => simp [hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | some nhip =>
        simp only [hn] at h
        refine ⟨attrs, nhip, rfl, hc, rfl, ?_⟩
        cases hp : s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
        | none =>
          simp only [hp, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
          exact Or.inl ⟨rfl, h.symm⟩
        | some pol =>
          simp only [hp, bind, Except.bind] at h
          split at h
          · cases h
          · rename_i o ho
            simp only [pure, Except.pure, Except.ok.injEq] at h
            split at h
            · rename_i hacc; cases h; exact Or.inr ⟨pol, o, rfl, ho, hacc, rfl⟩
            · cases h
    · simp [hc, pure, Except.pure] at h

theorem importBase_facts (s : Bgp.Session) (e : Route) (attrs : BgpAttrs) (nhip : Ip) (hb : e.bgp = some attrs) :
    (importBase s e attrs nhip).network = e.network ∧ (importBase s e attrs nhip).generated = e.generated ∧
    (importBase s e attrs nhip).nonRouting = e.nonRouting ∧ (importBase s e attrs nhip).bgp.isSome = true ∧
    (importBase s e attrs nhip).asPath = e.asPath ∧ (importBase s e attrs nhip).communities = e.communities ∧
    (importBase s e attrs nhip).nextHop = .ip nhip := by
  simp [importBase, Route.asPath, Route.communities, hb]

end Company.Regions.K4.Trial
