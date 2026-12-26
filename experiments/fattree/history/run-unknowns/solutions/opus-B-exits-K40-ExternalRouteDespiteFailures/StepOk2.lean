import experiments.fattree.runs.trial.PolicyAb

/-!
# Updates never fail, for the routers of the fat tree

The library's `step_ok` needs every policy to pass `callOk`, which does not accept community
ACLs, and the fat tree's policies use them. This file proves the same for the simpler routers
of the fat tree (no OSPF, IS-IS, static or generated routes, aggregates, announcements or
add-path; BGP RIB exports only), from the fragment check `fr` on their policies, whose
evaluation never fails (`process_ok_frag`).
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- Every policy of the configuration is in the fragment, and the configuration is read like
Cisco's. -/
def FragOk (c : Configuration) : Prop :=
  useOutputAttributesFor c = false ∧
  ∀ name p, c.routingPolicies.find? name = some p → (fr c policyFuel).call p = true

def fragOkB (c : Configuration) : Bool :=
  !useOutputAttributesFor c && (let f := fr c policyFuel; c.routingPolicies.all fun (_, p) => f.call p)

theorem fragOk_of {c : Configuration} (h : fragOkB c = true) : FragOk c := by
  simp only [fragOkB, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at h
  refine ⟨h.1, fun name p hp => ?_⟩
  simp only [NameMap.find?, Option.map_eq_some_iff] at hp
  obtain ⟨⟨n, p'⟩, hfind, rfl⟩ := hp
  exact h.2 _ (Array.mem_of_find?_eq_some hfind)

theorem process_ok' {c : Configuration} (hc : FragOk c) {name : String} {p : RoutingPolicy}
    (hp : c.routingPolicies.find? name = some p) {ctx : Context} (hcfg : ctx.config = c)
    (hu : ctx.useOutputAttributes = useOutputAttributesFor c) (hk : ctx.outputKind = .bgp)
    (out : Route) : Ok (Policy.process ctx p out) :=
  process_ok_frag hcfg (hu.trans hc.1) hk (hc.2 name p hp) out

theorem process_ok_bind {c : Configuration} (hc : FragOk c) {o : Option String}
    {p : RoutingPolicy} (hp : o.bind c.routingPolicies.find? = some p) {ctx : Context}
    (hcfg : ctx.config = c) (hu : ctx.useOutputAttributes = useOutputAttributesFor c)
    (hk : ctx.outputKind = .bgp) (out : Route) : Ok (Policy.process ctx p out) := by
  simp only [Option.bind_eq_some_iff] at hp
  obtain ⟨name, _, hp⟩ := hp
  exact process_ok' hc hp hcfg hu hk out

theorem exportRoute_ok' {c : Configuration} (hc : FragOk c) {s : Bgp.Session}
    (hdef : (c.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true) (r : Route) :
    Ok (Bgp.exportRoute c s r) := by
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => exact ok_pure _
  | some pre =>
    simp only []
    cases hp : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => rw [hp] at hdef; cases hdef
    | some pol =>
      simp only []
      exact ok_bind (process_ok' hc hp rfl rfl rfl _) fun o _ => by split <;> exact ok_pure _

theorem importRoute_ok' {c : Configuration} (hc : FragOk c) {s : Bgp.Session} {r : Route}
    (hnh : r.nextHopIp?.isSome = true) : Ok (Bgp.importRoute c s r) := by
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
          exact ok_bind (process_ok_bind hc hpol rfl rfl rfl _) fun _ _ => ok_pure _

/-- What the exports of router `k` over session `s` need not to fail. -/
structure ExportsOk' (k : Router) (s : Bgp.Session) : Prop where
  frag : FragOk k.config
  exportDefined : (k.config.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true
  noAddPath : s.additionalPaths = false
  noGenerated : s.localEnd.peer.generatedRoutes = #[]
  fromRib : k.config.exportBgpFromBgpRib = true

theorem exportPairs_ok' {k : Router} {s : Bgp.Session} (h : ExportsOk' k s)
    (ks : RouterState) : Ok (k.exportPairs ks s) := by
  unfold Router.exportPairs
  split
  · rename_i p _
    refine ok_bind (collect_ok fun r _ => ?_) fun fromRib _ => ?_
    · split
      · exact ok_bind (exportRoute_ok' h.frag h.exportDefined r) fun _ _ => ok_pure _
      · exact ok_pure _
    · dsimp only
      simp only [h.fromRib, ↓reduceIte]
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

/-- What a router of the fat tree needs for its update not to fail. -/
structure RouterOk' (net : Array Router) (r : Router) : Prop where
  frag : FragOk r.config
  noOspf : r.ospf = none
  noIsis : r.isis = none
  noAnn : r.announcements = #[]
  noStatics : r.conditionalStatics = #[]
  noGenerated : r.vrf.generatedRoutes = #[]
  noAggregates : ∀ p, r.bgp = some p → p.aggregates = #[]
  bgpLinks : ∀ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ExportsOk' k l.session.reverse
  noAddPath : r.addPathSessions = #[]

theorem forIn_ok {α β : Type} (l : List α) (init : β) (f : α → β → EvalM (ForInStep β))
    (h : ∀ a b, Ok (f a b)) : Ok (forIn l init f) := by
  induction l generalizing init with
  | nil => exact ok_pure _
  | cons a l ih =>
    simp only [List.forIn_cons]
    exact ok_bind (h a init) fun s _ => by
      cases s with
      | done b => exact ok_pure _
      | yield b => exact ih b

theorem aggregateRoutes_empty (c : Configuration) (p : BgpProcess) (hp : p.aggregates = #[])
    (cur : Array Route) (main : Rib) : Ok (Bgp.aggregateRoutes c p cur main) := by
  unfold Bgp.aggregateRoutes
  simp only [hp]
  refine ok_bind ?_ fun _ _ => ?_
  · rw [← Array.forIn_toList]
    exact forIn_ok _ _ _ fun a b => by
      split
      · exact ok_pure _
      · split <;> exact ok_pure _
  · simp only [List.mergeSort_nil, List.forIn_nil]
    exact ok_bind (ok_pure _) fun _ _ => ok_pure _

theorem redistribute_ok' {c : Configuration} (hc : FragOk c) {p : BgpProcess}
    {o : Option String} {pol : RoutingPolicy} (hpol : o.bind c.routingPolicies.find? = some pol)
    (mech : OriginMechanism) (r : Route) : Ok (Bgp.redistribute c p pol mech r) := by
  unfold Bgp.redistribute
  split
  · exact ok_pure _
  · exact ok_bind (process_ok_bind hc hpol rfl rfl rfl _) fun _ _ => ok_pure _

theorem bgpStep_ok' {net : Array Router} {r : Router} (h : RouterOk' net r)
    (X : Nat → RouterState) (old : RouterState) (oldMain : Rib)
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
        exact collect_ok fun x _ => ok_ret_toArray (redistribute_ok' h.frag hpol _ x)
    rw [h.noAnn]
    refine ok_bind (ok_pure _) fun _ _ => ?_
    refine ok_bind (collect_ok fun l hl => ?_) fun _ _ => ?_
    · obtain ⟨k, hk, hke⟩ := h.bgpLinks l (Array.mem_toList_iff.mp hl)
      rw [hk]
      simp only []
      refine ok_bind (exports_ok' hke _) fun xs hxs => ?_
      refine collect_ok fun x hx => ok_ret_toArray (importRoute_ok' h.frag ?_)
      exact exports_nextHop hxs hke.noAddPath x (Array.mem_toList_iff.mp hx)
    refine ok_bind (collect_ok ?_) fun _ _ => ?_
    · intro a ha
      obtain ⟨ip, x⟩ := a
      have hx := hin (ip, x) (Array.mem_toList_iff.mp ha)
      simp only []
      split
      all_goals first
        | exact ok_pure _
        | exact ok_ret_toArray (importRoute_ok' h.frag hx)
    refine ok_bind (aggregateRoutes_empty _ _ (h.noAggregates p hp) _ _) fun _ _ => ?_
    exact ⟨_, rfl⟩
  · exact ok_pure _

theorem step_ok' {net : Array Router} {r : Router} (h : RouterOk' net r)
    (X : Nat → RouterState) {input : Input}
    (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) : Ok (r.step net X input) := by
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

def exportsOkB' (k : Router) (s : Bgp.Session) : Bool :=
  (k.config.routingPolicies.find? s.localEnd.af.exportPolicy).isSome &&
    !s.additionalPaths && s.localEnd.peer.generatedRoutes.isEmpty && k.config.exportBgpFromBgpRib

theorem exportsOk'_of {k : Router} {s : Bgp.Session} (hf : fragOkB k.config = true)
    (h : exportsOkB' k s = true) : ExportsOk' k s := by
  simp only [exportsOkB', Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h
  obtain ⟨⟨⟨hd, ha⟩, hg⟩, hr⟩ := h
  exact ⟨fragOk_of hf, hd, ha, hg, hr⟩

def routerOkB' (N : Network) (r : Router) : Bool :=
  r.ospf.isNone && r.isis.isNone && r.announcements.isEmpty &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  (match r.bgp with | some p => p.aggregates.isEmpty | none => true) &&
  r.bgpLinks.all (fun l => match N.routers[l.sender]? with
    | some k => exportsOkB' k l.session.reverse
    | none => false) &&
  r.addPathSessions.isEmpty

theorem routerOk'_of {N : Network} {r : Router} (hfrag : ∀ k ∈ N.routers, fragOkB k.config = true)
    (hr : r ∈ N.routers) (h : routerOkB' N r = true) :
    RouterOk' N.routers r := by
  simp only [routerOkB', Bool.and_eq_true, Array.all_eq_true', Option.isNone_iff_eq_none,
    Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ho, hi⟩, ha⟩, hs⟩, hg⟩, hag⟩, hbl⟩, hadd⟩ := h
  refine ⟨fragOk_of (hfrag r hr), ho, hi, ha, hs, hg, ?_, ?_, hadd⟩
  · intro p hp; rw [hp] at hag; simpa using hag
  · intro l hl
    have := hbl l hl
    split at this
    · rename_i k hk
      exact ⟨_, hk, exportsOk'_of (hfrag k (Array.mem_of_getElem? hk)) this⟩
    · cases this

def stepCheck' (N : Network) : Bool :=
  N.routers.all (fun r => fragOkB r.config) && N.routers.all (routerOkB' N)

theorem update_ok' (N : Network) (hc : stepCheck' N = true) (i : Fin N.size) (Y : N.system.States)
    (x : Input) (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) :
    ∃ st, N.routers[i].step N.routers (N.states Y) x = .ok st ∧ N.system.update i Y x = st := by
  have hr : routerOkB' N N.routers[i] = true := by
    simp only [stepCheck', Bool.and_eq_true, Array.all_eq_true'] at hc
    exact hc.2 _ (Array.getElem_mem _)
  have hf : ∀ k ∈ N.routers, fragOkB k.config = true := by
    simp only [stepCheck', Bool.and_eq_true, Array.all_eq_true'] at hc
    exact hc.1
  have hmem : N.routers[i] ∈ N.routers := Array.getElem_mem _
  obtain ⟨st, hst⟩ := step_ok' (routerOk'_of hf hmem hr) (N.states Y) hx
  refine ⟨st, hst, ?_⟩
  show N.routers[i].update N.routers (N.states Y) x = st
  unfold Router.update
  rw [hst]

theorem routerOk'_at (N : Network) (hc : stepCheck' N = true) (i : Fin N.size) :
    RouterOk' N.routers N.routers[i] := by
  have hr : routerOkB' N N.routers[i] = true := by
    simp only [stepCheck', Bool.and_eq_true, Array.all_eq_true'] at hc
    exact hc.2 _ (Array.getElem_mem _)
  have hf : ∀ k ∈ N.routers, fragOkB k.config = true := by
    simp only [stepCheck', Bool.and_eq_true, Array.all_eq_true'] at hc
    exact hc.1
  have hmem : N.routers[i] ∈ N.routers := Array.getElem_mem _
  exact routerOk'_of hf hmem hr

end FatTree.Exits.K40.Trial
