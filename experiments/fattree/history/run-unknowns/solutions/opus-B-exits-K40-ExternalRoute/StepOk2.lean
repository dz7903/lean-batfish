import experiments.fattree.runs.trial.Tot
import experiments.fattree.runs.trial.Step

/-!
# Updates succeed

The library's `step_ok` needs every policy to pass `Policy.callOk`, which rejects the fabric's
community lists. `step_succeeds` follows its proof with a weaker condition on the policies a
step runs (`polOk`): each passes `callOk` or the fragment check `totCall` (`process_ok_tot`).
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- A policy that never fails. -/
def polOk (c : Configuration) (pol : RoutingPolicy) : Bool :=
  callOk c (defaultNames c) policyFuel false pol || totCall c policyFuel pol

theorem polOk_process {c : Configuration} {pol : RoutingPolicy} (h : polOk c pol = true)
    {ctx : Context} (hcfg : ctx.config = c) (huse : ctx.useOutputAttributes = false)
    (hkind : ctx.outputKind = .bgp) (o : Route) : Policy.Ok (Policy.process ctx pol o) := by
  unfold polOk at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · subst hcfg; exact process_ok (D := defaultNames ctx.config) h
  · subst hcfg; exact process_ok_tot huse hkind h o

/-- The policies an update runs never fail, and the export policies exist. -/
def stepPolOk (N : Network) (v : Fin N.size) : Bool :=
  (match N.routers[v].bgp with
    | some p =>
      [p.redistributionPolicy, p.independentNetworkPolicy].all fun name =>
        match name.bind N.routers[v].config.routingPolicies.find? with
        | some pol => polOk N.routers[v].config pol
        | none => true
    | none => true) &&
  N.routers[v].bgpLinks.all (fun l =>
    (match N.routers[l.sender]? with
      | some k => match k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy with
        | some pol => polOk k.config pol && !Policy.useOutputAttributesFor k.config
        | none => false
      | none => false) &&
    (match l.session.localEnd.af.importPolicy.bind N.routers[v].config.routingPolicies.find? with
      | some pol => polOk N.routers[v].config pol
      | none => true)) &&
  N.routers[v].externalPeers.all (fun e =>
    match e.2.localEnd.af.importPolicy.bind N.routers[v].config.routingPolicies.find? with
    | some pol => polOk N.routers[v].config pol
    | none => true) &&
  N.routers[v].addPathSessions.isEmpty

def stepsOk (N : Network) : Bool := (List.finRange N.size).all (stepPolOk N)

theorem forIn_ok {α β : Type} (xs : List α) (init : β) (f : α → β → EvalM (ForInStep β))
    (h : ∀ a b, Policy.Ok (f a b)) : Policy.Ok (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact Policy.ok_pure _
  | cons a rest ih =>
    simp only [List.forIn_cons]
    refine Policy.ok_bind (h a init) fun r _ => ?_
    cases r with
    | done b => exact Policy.ok_pure _
    | yield b => exact ih b

theorem aggregateRoutes_ok_empty {c : Configuration} {p : BgpProcess} (h : p.aggregates = #[])
    (cur : Array Route) (main : Rib) : Policy.Ok (Bgp.aggregateRoutes c p cur main) := by
  unfold Bgp.aggregateRoutes
  simp [h]
  refine Policy.ok_bind (x := forIn cur _ _) ?_ fun _ _ => Policy.ok_pure _
  rw [← Array.forIn_toList]
  refine forIn_ok _ _ _ fun r acc => ?_
  split
  · exact Policy.ok_pure _
  · split <;> exact Policy.ok_pure _

theorem exportRoute_ok2 {c : Configuration} {s : Bgp.Session} {pol : RoutingPolicy}
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol) (hok : polOk c pol = true)
    (huse : Policy.useOutputAttributesFor c = false) (r : Route) : Policy.Ok (Bgp.exportRoute c s r) := by
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => exact Policy.ok_pure _
  | some pre =>
    simp only [hpol]
    refine Policy.ok_bind (polOk_process hok rfl huse rfl pre) fun o _ => ?_
    split <;> exact Policy.ok_pure _

theorem importRoute_ok2 {c : Configuration} {s : Bgp.Session}
    (hpol : ∀ pol, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol → polOk c pol = true)
    (huse : Policy.useOutputAttributesFor c = false) {r : Route} (hnh : r.nextHopIp?.isSome = true) :
    Policy.Ok (Bgp.importRoute c s r) := by
  unfold Bgp.importRoute
  cases hb : r.bgp with
  | none => exact Policy.ok_pure _
  | some attrs =>
    simp only []
    split
    · exact Policy.ok_pure _
    · cases hn : r.nextHopIp? with
      | none => rw [hn] at hnh; cases hnh
      | some nhip =>
        simp only []
        split
        · exact Policy.ok_pure _
        · rename_i pol hp
          exact Policy.ok_bind (polOk_process (hpol pol hp) rfl huse rfl _) fun _ _ => Policy.ok_pure _

theorem redistribute_ok2 {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    (hok : polOk c pol = true) (huse : Policy.useOutputAttributesFor c = false)
    (mech : OriginMechanism) (x : Route) : Policy.Ok (Bgp.redistribute c p pol mech x) := by
  unfold Bgp.redistribute
  split
  · exact Policy.ok_pure _
  · exact Policy.ok_bind (polOk_process hok rfl huse rfl _) fun _ _ => Policy.ok_pure _

theorem exports_ok2 {k : Router} {s : Bgp.Session} {pol : RoutingPolicy}
    (hpol : k.config.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hok : polOk k.config pol = true) (huse : Policy.useOutputAttributesFor k.config = false)
    (hexp : k.config.exportBgpFromBgpRib = true) (hadd : s.additionalPaths = false)
    (hgen : s.localEnd.peer.generatedRoutes = #[]) (ks : RouterState) : Policy.Ok (k.exports ks s) := by
  unfold Router.exports
  split
  · rename_i p _
    have hpairs : Policy.Ok (k.exportPairs ks s) := by
      unfold Router.exportPairs
      simp only [*]
      refine Policy.ok_bind (collect_ok fun r _ => ?_) fun fromRib _ => ?_
      · split
        · exact Policy.ok_bind (exportRoute_ok2 hpol hok huse r) fun _ _ => Policy.ok_pure _
        · exact Policy.ok_pure _
      · simp only [hexp, ↓reduceIte]
        exact Policy.ok_bind (Policy.ok_pure _) fun _ _ => Policy.ok_pure _
    refine Policy.ok_bind hpairs fun pairs _ => ?_
    refine Policy.ok_bind (collect_ok fun q _ => ?_) fun sent _ => ?_
    · simp only [hadd, Bool.false_eq_true, ↓reduceIte]
      exact Policy.ok_bind (Policy.ok_pure _) fun _ _ => Policy.ok_pure _
    · rw [hgen]
      exact Policy.ok_bind (Policy.ok_pure _) fun _ _ => Policy.ok_pure _
  · exact Policy.ok_pure _


theorem stepPolOk_facts {N : Network} {v : Fin N.size} (h : stepPolOk N v = true) :
    (∀ p, N.routers[v].bgp = some p → ∀ name ∈ [p.redistributionPolicy, p.independentNetworkPolicy],
      ∀ pol, name.bind N.routers[v].config.routingPolicies.find? = some pol →
        polOk N.routers[v].config pol = true) ∧
    (∀ l ∈ N.routers[v].bgpLinks, ∃ k, N.routers[l.sender]? = some k ∧ ∃ pol,
      k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy = some pol ∧
      polOk k.config pol = true ∧ Policy.useOutputAttributesFor k.config = false) ∧
    (∀ l ∈ N.routers[v].bgpLinks, ∀ pol,
      l.session.localEnd.af.importPolicy.bind N.routers[v].config.routingPolicies.find? = some pol →
        polOk N.routers[v].config pol = true) ∧
    (∀ e ∈ N.routers[v].externalPeers, ∀ pol,
      e.2.localEnd.af.importPolicy.bind N.routers[v].config.routingPolicies.find? = some pol →
        polOk N.routers[v].config pol = true) ∧
    N.routers[v].addPathSessions = #[] := by
  simp only [stepPolOk, Bool.and_eq_true, Array.all_eq_true', Array.isEmpty_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun p hp name hn pol hpol => ?_, fun l hl => ?_, fun l hl pol hpol => ?_,
    fun e he pol hpol => ?_, h4⟩
  · rw [hp] at h1
    simp only [List.all_eq_true] at h1
    have := h1 name hn
    rw [hpol] at this; exact this
  · have := (h2 l hl).1
    split at this
    · rename_i k hk
      split at this
      · rename_i pol hpol
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        exact ⟨k, hk, pol, hpol, this.1, this.2⟩
      · cases this
    · cases this
  · have := (h2 l hl).2
    rw [hpol] at this; exact this
  · have := h3 e he
    rw [hpol] at this; exact this

theorem bgpStep_ok2 {N : Network} (hnet : netOk N = true) (hsteps : stepsOk N = true)
    (v : Fin N.size) (X : Nat → RouterState) (old : RouterState) (oldMain : Rib)
    {input : Input} (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    Policy.Ok (N.routers[v].bgpStep N.routers X old oldMain input) := by
  have hf := netOk_facts hnet
  have hr := hf v
  have hs : stepPolOk N v = true := by
    simp only [stepsOk, List.all_eq_true] at hsteps
    exact hsteps v (List.mem_finRange v)
  obtain ⟨hred, hexp, himp, hext, -⟩ := stepPolOk_facts hs
  unfold Router.bgpStep
  split
  · rename_i p hp
    refine Policy.ok_bind (collect_ok ?_) fun _ _ => ?_
    · intro nm hnm
      obtain ⟨name, mech⟩ := nm
      simp only []
      cases hpol : name.bind N.routers[v].config.routingPolicies.find? with
      | none => exact Policy.ok_pure _
      | some pol =>
        have hname : name ∈ [p.redistributionPolicy, p.independentNetworkPolicy] := by
          simp only [hr.exportRib, ↓reduceIte, List.mem_cons, List.mem_singleton,
            Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
          rcases hnm with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1]
        exact collect_ok fun x _ =>
          ok_ret_toArray (redistribute_ok2 (hred p hp name hname pol hpol) hr.use _ x)
    refine Policy.ok_bind (collect_ok fun a ha => ?_) fun _ _ => ?_
    · rw [hr.ann] at ha; simp at ha
    refine Policy.ok_bind (collect_ok fun l hl => ?_) fun _ _ => ?_
    · have hl' := Array.mem_toList_iff.mp hl
      obtain ⟨k, hk, pol, hpol, hok, huse⟩ := hexp l hl'
      obtain ⟨hsl, hadd, hgen, -⟩ := hr.links l hl'
      have hk' := getElem?_router hsl hk
      rw [hk]
      simp only []
      have hkexp : k.config.exportBgpFromBgpRib = true := by
        rw [hk']; exact (hf ⟨l.sender, hsl⟩).exportRib
      refine Policy.ok_bind (exports_ok2 hpol hok huse hkexp hadd hgen _) fun xs hxs => ?_
      refine collect_ok fun x hx => ok_ret_toArray (importRoute_ok2 (himp l hl') hr.use ?_)
      exact exports_nextHop hxs hadd x (Array.mem_toList_iff.mp hx)
    refine Policy.ok_bind (collect_ok ?_) fun _ _ => ?_
    · intro a ha
      obtain ⟨ip, x⟩ := a
      have hx := hin (ip, x) (Array.mem_toList_iff.mp ha)
      simp only []
      split
      · exact Policy.ok_pure _
      · rename_i e he
        exact ok_ret_toArray (importRoute_ok2 (hext _ (Array.mem_of_find?_eq_some he)) hr.use hx)
    obtain ⟨p', hp', hagg, -⟩ := hr.bgp
    rw [hp] at hp'; cases hp'
    refine Policy.ok_bind (aggregateRoutes_ok_empty hagg _ _) fun _ _ => ?_
    exact ⟨_, rfl⟩
  · exact Policy.ok_pure _

/-- **Updates succeed.** -/
theorem step_succeeds {N : Network} (hnet : netOk N = true) (hsteps : stepsOk N = true)
    {p : Prefix} {S : List Nat} (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Announced N p S [] v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st := by
  have hr := netOk_facts hnet v
  have hs : stepPolOk N v = true := by
    simp only [stepsOk, List.all_eq_true] at hsteps
    exact hsteps v (List.mem_finRange v)
  obtain ⟨-, -, -, -, hadd⟩ := stepPolOk_facts hs
  have hin : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := fun a ha => by
    simp [(input_shape hx ha).1]
  show Policy.Ok _
  unfold Router.step
  refine Policy.ok_bind (by simp only [Router.ospfStep, hr.ospf]; exact Policy.ok_pure _)
    fun _ _ => ?_
  refine Policy.ok_bind (by simp only [Router.isisStep, hr.isis]; exact Policy.ok_pure _)
    fun _ _ => ?_
  refine Policy.ok_bind (bgpStep_ok2 hnet hsteps v _ _ _ hin) fun _ _ => ?_
  refine Policy.ok_bind (by
    simp only [Router.activeStatics, hr.statics, Array.toList_empty, Router.collect]
    exact Policy.ok_pure _) fun _ _ => ?_
  refine Policy.ok_bind (by
    simp only [Router.generated, hr.gens, Array.isEmpty_empty, ↓reduceIte]
    exact Policy.ok_pure _) fun _ _ => ?_
  refine Policy.ok_bind (by rw [hadd]; exact Policy.ok_pure _) fun _ _ => ?_
  refine Policy.ok_bind ?_ fun _ _ => Policy.ok_pure _
  rename_i hcol
  rw [hadd] at hcol
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hcol
  subst hcol
  unfold Router.assignPathIds
  simp [dedup, Array.mapM_eq_mapM_toList]
  exact ⟨_, rfl⟩

end FatTree.Exits.K40.Sol
