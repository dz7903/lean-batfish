import experiments.fattree.runs.trial.Lemmas

/-!
# Router updates that never fail, with policies checked one by one

`LeanBatfishLib.Lemmas.Model.StepOk` proves that updates never fail from `PoliciesOk`, a check of
every policy of a configuration by `Policy.callOk`, which does not handle community lists of
several lines (`CommunitySetMatchExpr.acl`). Two configurations of the fat tree have one such
list. Here the same proofs take `PolOk`: every policy of the configuration runs without failing
on every route, which `callOk` gives for most policies and `eval_acl_pair` for the others.
The networks considered run only BGP, originate only by redistribution, and have no
aggregates, generated or conditional static routes, announcements or add-path.
-/

namespace FatTree.Tenants.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning Std.Do

/-- Every policy of the configuration runs without failing. -/
def PolOk (c : Configuration) : Prop :=
  ∀ name p, c.routingPolicies.find? name = some p → ∀ ctx out, ctx.config = c →
    Ok (Policy.process ctx p out)

theorem polOk_of_policiesOk {c : Configuration} {D : Array String} (h : PoliciesOk c D) :
    PolOk c := fun _ _ hp _ out hctx => process_named_ok h hp hctx out

theorem exportRoute_ok' {c : Configuration} (hc : PolOk c)
    {s : Bgp.Session} (hdef : (c.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true)
    (r : Route) : Ok (Bgp.exportRoute c s r) := by
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => exact ok_pure _
  | some pre =>
    simp only []
    cases hp : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => rw [hp] at hdef; cases hdef
    | some pol =>
      simp only []
      exact ok_bind (hc _ _ hp _ _ rfl) fun o _ => by split <;> exact ok_pure _

theorem importRoute_ok' {c : Configuration} (hc : PolOk c)
    {s : Bgp.Session} {r : Route} (hnh : r.nextHopIp?.isSome = true) :
    Ok (Bgp.importRoute c s r) := by
  unfold Bgp.importRoute
  cases hb : r.bgp with
  | none => exact ok_pure _
  | some attrs =>
    simp only []
    split
    · exact ok_pure _
    · cases hn : r.nextHopIp? with
      | none => rw [hn] at hnh; cases hnh
      | some nhip =>
        simp only []
        split
        · exact ok_pure _
        · rename_i pol hpol
          simp only [Option.bind_eq_some_iff] at hpol
          obtain ⟨name, _, hpol⟩ := hpol
          exact ok_bind (hc _ _ hpol _ _ rfl) fun _ _ => ok_pure _

theorem redistribute_ok' {c : Configuration} (hc : PolOk c) {p : BgpProcess}
    {pol : RoutingPolicy} {name : String} (hpol : c.routingPolicies.find? name = some pol)
    (mech : OriginMechanism) (r : Route) : Ok (Bgp.redistribute c p pol mech r) := by
  unfold Bgp.redistribute
  split
  · exact ok_pure _
  · exact ok_bind (hc _ _ hpol _ _ rfl) fun _ _ => ok_pure _

/-- What a router needs for its exports over session `s` not to fail. -/
structure ExportsOk' (k : Router) (s : Bgp.Session) : Prop where
  policies : PolOk k.config
  exportDefined : (k.config.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true
  noAddPath : s.additionalPaths = false
  fromRib : k.config.exportBgpFromBgpRib = true
  noGenerated : s.localEnd.peer.generatedRoutes = #[]

theorem exportPairs_ok' {k : Router} {s : Bgp.Session} (h : ExportsOk' k s)
    (ks : RouterState) : Ok (k.exportPairs ks s) := by
  unfold Router.exportPairs
  split
  · rename_i p _
    refine ok_bind (collect_ok fun r _ => ?_) fun fromRib _ => ?_
    · split
      · exact ok_bind (exportRoute_ok' h.policies h.exportDefined r) fun _ _ => ok_pure _
      · exact ok_pure _
    · dsimp only
      rw [h.fromRib]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
  · exact ok_pure _

theorem exports_ok' {k : Router} {s : Bgp.Session} (h : ExportsOk' k s)
    (ks : RouterState) : Ok (k.exports ks s) := by
  unfold Router.exports
  split
  · rename_i p _
    refine ok_bind (exportPairs_ok' h ks) fun pairs _ => ?_
    refine ok_bind (collect_ok fun q _ => ?_) fun sent _ => ?_
    · simp only [h.noAddPath, Bool.false_eq_true, ↓reduceIte]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
    · rw [h.noGenerated]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
  · exact ok_pure _

theorem aggregateRoutes_ok' {c : Configuration} (p : BgpProcess) (hagg : p.aggregates = #[])
    (cur : Array Route) (main : Rib) : Ok (Bgp.aggregateRoutes c p cur main) := by
  have hP := process_total (#[] : Array String)
  have hA := accepts_total (#[] : Array String)
  refine ok_of_triple ?_
  mvcgen [Bgp.aggregateRoutes, hP, hA]
  invariants
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  all_goals (try simp +zetaDelta only [])
  all_goals first | (simp_all; done) | (simp_all +zetaDelta; done)

/-- What a router needs for its update not to fail. -/
structure RouterOk' (net : Array Router) (r : Router) : Prop where
  policies : PolOk r.config
  noOspf : r.ospf = none
  noIsis : r.isis = none
  bgpLinks : ∀ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ExportsOk' k l.session.reverse
  noAnnouncements : r.announcements = #[]
  noAggregates : ∀ p, r.bgp = some p → p.aggregates = #[]
  noStatics : r.conditionalStatics = #[]
  noGenerated : r.vrf.generatedRoutes = #[]
  noAddPath : r.addPathSessions = #[]

theorem bgpStep_ok' {net : Array Router} {r : Router}
    (h : RouterOk' net r) (X : Nat → RouterState) (old : RouterState) (oldMain : Rib)
    {input : Input} (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    Ok (r.bgpStep net X old oldMain input) := by
  unfold Router.bgpStep
  split
  · rename_i p hp
    refine ok_bind (collect_ok ?_) fun _ _ => ?_
    · intro nm _
      obtain ⟨name, mech⟩ := nm
      simp only []
      cases hpol : name.bind r.config.routingPolicies.find? with
      | none => exact ok_pure _
      | some pol =>
        simp only [Option.bind_eq_some_iff] at hpol
        obtain ⟨n, _, hn⟩ := hpol
        exact collect_ok fun x _ => ok_ret_toArray (redistribute_ok' h.policies hn _ x)
    rw [h.noAnnouncements]
    refine ok_bind (ok_pure _) fun _ _ => ?_
    refine ok_bind (collect_ok fun l hl => ?_) fun _ _ => ?_
    · obtain ⟨k, hk, hke⟩ := h.bgpLinks l (Array.mem_toList_iff.mp hl)
      rw [hk]
      simp only []
      refine ok_bind (exports_ok' hke _) fun xs hxs => ?_
      refine collect_ok fun x hx => ok_ret_toArray (importRoute_ok' h.policies ?_)
      exact exports_nextHop hxs hke.noAddPath x (Array.mem_toList_iff.mp hx)
    refine ok_bind (collect_ok ?_) fun _ _ => ?_
    · intro a ha
      obtain ⟨ip, x⟩ := a
      have hx := hin (ip, x) (Array.mem_toList_iff.mp ha)
      simp only []
      split
      all_goals first
        | exact ok_pure _
        | exact ok_ret_toArray (importRoute_ok' h.policies hx)
    refine ok_bind (aggregateRoutes_ok' p (h.noAggregates p hp) _ _) fun _ _ => ?_
    exact ⟨_, rfl⟩
  · exact ok_pure _

/-- **A router's update never fails.** -/
theorem step_ok' {net : Array Router} {r : Router} (h : RouterOk' net r) (X : Nat → RouterState)
    {input : Input} (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    Ok (r.step net X input) := by
  unfold Router.step
  refine ok_bind (by simp only [Router.ospfStep, h.noOspf]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by simp only [Router.isisStep, h.noIsis]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (bgpStep_ok' h X _ _ hin) fun _ _ => ?_
  refine ok_bind (by simp only [Router.activeStatics, h.noStatics]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by simp only [Router.generated, h.noGenerated]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by rw [h.noAddPath]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind ?_ fun _ _ => ok_pure _
  rename_i hcol
  rw [h.noAddPath] at hcol
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hcol
  subst hcol
  unfold Router.assignPathIds
  simp [dedup, Array.mapM_eq_mapM_toList]
  exact ⟨_, rfl⟩

end FatTree.Tenants.K4.Sol
