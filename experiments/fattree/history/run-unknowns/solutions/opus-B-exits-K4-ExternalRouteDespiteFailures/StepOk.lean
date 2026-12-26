import experiments.fattree.runs.trial.InvUpdate

/-!
# Router updates never fail

The library's `step_ok` asks every policy to pass `Policy.callOk`, which the cores' `FROM-WAN`
does not (it tests a community list with several lines). `POk` asks instead that every policy
runs without failing, which `callOk` or the totality of the pure evaluator (`tCall`) gives, and
`step_ok'` follows the library's proof with it.
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning Std.Do

set_option linter.unusedSimpArgs false
set_option mvcgen.warning false

/-- Every policy of the configuration runs without failing in the contexts BGP uses. -/
def POk (c : Configuration) : Prop :=
  ∀ name pol, c.routingPolicies.find? name = some pol → ∀ ctx o, ctx.config = c →
    ctx.useOutputAttributes = false → ctx.outputKind = .bgp → Ok (process ctx pol o)

theorem pok_of {c : Configuration}
    (h : c.routingPolicies.all (fun x => callOk c (defaultNames c) policyFuel false x.2 ||
      tCall c policyFuel x.2) = true) : POk c := by
  intro name pol hpol ctx o hcfg huo hkind
  simp only [NameMap.find?, Option.map_eq_some_iff] at hpol
  obtain ⟨⟨nm, pol'⟩, hf, rfl⟩ := hpol
  have := Array.all_eq_true'.mp h _ (Array.mem_of_find?_eq_some hf)
  simp only [Bool.or_eq_true] at this
  rcases this with hc | ht
  · exact process_ok (D := defaultNames c) (by rw [hcfg]; exact hc)
  · let mem : Community → Option Bool := fun c' => some (ctx.original.communities.contains c')
    let pm : String → Bool := fun n => match c.routeFilterLists.find? n with
      | some l => l.permits ctx.original.network
      | none => false
    obtain ⟨⟨r, es⟩, hp⟩ := Option.isSome_iff_exists.mp
      ((total c mem (fun _ => rfl) pm false false policyFuel).2.1 _ ht)
    refine ⟨_, process_eq hp hcfg huo hkind ?_ ?_⟩
    · intro c' b hb; simp only [mem, Option.some.injEq] at hb; exact hb.symm
    · intro n l hl; simp only [pm, hl]

def polB (i : Fin N.size) : Bool :=
  let c := N.routers[i].config
  c.routingPolicies.all (fun x => callOk c (defaultNames c) policyFuel false x.2 || tCall c policyFuel x.2) &&
  N.routers[i].bgpLinks.all fun l => match N.routers[l.sender]? with
    | some k => (k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy).isSome
    | none => false

theorem polB_all : ∀ i : Fin N.size, polB i = true := by
  have : allFin.all polB = true := by native_decide
  intro i
  exact List.all_eq_true.mp this i (List.mem_finRange i)

theorem pok (i : Fin N.size) : POk N.routers[i].config := by
  have h := polB_all i
  simp only [polB, Bool.and_eq_true] at h
  exact pok_of h.1

theorem pok' (k : Nat) (hk : k < N.size) : POk N.routers[k].config := pok ⟨k, hk⟩

theorem expDef (i : Fin N.size) : ∀ l ∈ N.routers[i].bgpLinks, ∃ k, N.routers[l.sender]? = some k ∧
    (k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy).isSome = true := by
  have h := polB_all i
  simp only [polB, Bool.and_eq_true, Array.all_eq_true'] at h
  intro l hl
  have := h.2 l hl
  split at this
  · exact ⟨_, ‹_›, this⟩
  · cases this

/-! ## Moving routes -/

theorem exportRoute_ok' {c : Configuration} (hc : POk c) (hfmt : useOutputAttributesFor c = false)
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
      exact ok_bind (hc _ pol hp _ _ rfl hfmt rfl) fun o _ => by split <;> exact ok_pure _

theorem importRoute_ok' {c : Configuration} (hc : POk c) (hfmt : useOutputAttributesFor c = false)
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
          exact ok_bind (hc _ pol hpol _ _ rfl hfmt rfl) fun _ _ => ok_pure _

theorem exports_ok' {k : Router} (hc : POk k.config) (hfmt : useOutputAttributesFor k.config = false)
    (hebr : k.config.exportBgpFromBgpRib = true) {s : Bgp.Session}
    (hdef : (k.config.routingPolicies.find? s.localEnd.af.exportPolicy).isSome = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    (ks : RouterState) : Ok (k.exports ks s) := by
  unfold Router.exports
  split
  · rename_i p _
    refine ok_bind ?_ fun pairs _ => ?_
    · unfold Router.exportPairs
      split
      · refine ok_bind (collect_ok fun r _ => ?_) fun fromRib _ => ?_
        · split
          · exact ok_bind (exportRoute_ok' hc hfmt hdef r) fun _ _ => ok_pure _
          · exact ok_pure _
        · dsimp only
          simp only [hebr, if_true]
          exact ok_bind (ok_pure _) fun _ _ => ok_pure _
      · exact ok_pure _
    refine ok_bind (collect_ok fun q _ => ?_) fun sent _ => ?_
    · simp only [hadd, Bool.false_eq_true, ↓reduceIte]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
    · rw [hgen]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
  · exact ok_pure _

theorem aggregateRoutes_ok' (c : Configuration) {p : BgpProcess} (hagg : p.aggregates = #[])
    (cur : Array Route) (main : Rib) : Ok (Bgp.aggregateRoutes c p cur main) := by
  have hP := process_total (defaultNames c)
  have hA := accepts_total (defaultNames c)
  refine ok_of_triple ?_
  mvcgen [Bgp.aggregateRoutes, hP, hA]
  invariants
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  · ⇓ _ => ⌜True⌝
  all_goals (try simp +zetaDelta only [])
  all_goals simp_all +zetaDelta

theorem redistribute_ok' {c : Configuration} (hc : POk c) (hfmt : useOutputAttributesFor c = false)
    {p : BgpProcess} {name : String} {pol : RoutingPolicy}
    (hpol : c.routingPolicies.find? name = some pol) (mech : OriginMechanism) (r : Route) :
    Ok (Bgp.redistribute c p pol mech r) := by
  unfold Bgp.redistribute
  split
  · exact ok_pure _
  · exact ok_bind (hc _ pol hpol _ _ rfl hfmt rfl) fun _ _ => ok_pure _

theorem bgpStep_ok' (v : Fin N.size) (X : Nat → RouterState) (old : RouterState) (oldMain : Rib)
    {input : Input} (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    Ok (N.routers[v].bgpStep N.routers X old oldMain input) := by
  have hc := pok v
  have hfmt := (rf v).fmt
  obtain ⟨bp, hbp, hagg, _⟩ := (rf v).bp
  unfold Router.bgpStep
  rw [hbp]
  simp only []
  refine ok_bind (collect_ok ?_) fun _ _ => ?_
  · intro nm _
    obtain ⟨name, mech⟩ := nm
    simp only []
    cases hpol : name.bind N.routers[v].config.routingPolicies.find? with
    | none => exact ok_pure _
    | some pol =>
      simp only [Option.bind_eq_some_iff] at hpol
      obtain ⟨n, _, hpol⟩ := hpol
      exact collect_ok fun x _ => ok_ret_toArray (redistribute_ok' hc hfmt hpol _ x)
  refine ok_bind (by rw [(rf v).ann]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (collect_ok fun l hl => ?_) fun _ _ => ?_
  · have hl' := Array.mem_toList_iff.mp hl
    obtain ⟨hs, hss, hsr, hadd, hgen, k, hk, _, hkfmt, _⟩ := (rf v).links l hl'
    obtain ⟨k', hk', hdef⟩ := expDef v l hl'
    rw [hk] at hk'; cases hk'
    rw [hk]
    simp only []
    have hkk : k = N.routers[l.sender] := by
      rw [Array.getElem?_eq_getElem hs] at hk; exact (Option.some.inj hk).symm
    have hkc : POk k.config := by rw [hkk]; exact pok' l.sender hs
    have hkebr : k.config.exportBgpFromBgpRib = true := by
      rw [hkk]; exact (rf ⟨l.sender, hs⟩).ebr
    refine ok_bind (exports_ok' hkc hkfmt hkebr hdef hadd hgen _) fun xs hxs => ?_
    refine collect_ok fun x hx => ok_ret_toArray (importRoute_ok' hc hfmt ?_)
    exact exports_nextHop hxs hadd x (Array.mem_toList_iff.mp hx)
  refine ok_bind (collect_ok ?_) fun _ _ => ?_
  · intro a ha
    obtain ⟨ip, x⟩ := a
    have hx := hin (ip, x) (Array.mem_toList_iff.mp ha)
    simp only []
    split
    all_goals first
      | exact ok_pure _
      | exact ok_ret_toArray (importRoute_ok' hc hfmt hx)
  refine ok_bind (aggregateRoutes_ok' _ hagg _ _) fun _ _ => ?_
  exact ⟨_, rfl⟩

theorem step_ok' (v : Fin N.size) (X : Nat → RouterState) {input : Input}
    (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    Ok (N.routers[v].step N.routers X input) := by
  have hosp := (rf v).ospf
  have hisp := (rf v).isis
  have hcst := (rf v).cst
  have hgen := (rf v).gen
  have hadd := (rf v).addp
  unfold Router.step
  refine ok_bind (by simp only [Router.ospfStep, hosp]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by simp only [Router.isisStep, hisp]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (bgpStep_ok' v X _ _ hin) fun _ _ => ?_
  refine ok_bind (by unfold Router.activeStatics; rw [hcst]; exact ok_pure _) fun _ _ => ?_
  have hgen' := hgen; simp only [Fin.getElem_fin] at hgen'
  refine ok_bind (by unfold Router.generated; simp [hgen, hgen']; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by rw [hadd]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind ?_ fun _ _ => ok_pure _
  rename_i hcol
  rw [hadd] at hcol
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hcol
  subst hcol
  unfold Router.assignPathIds
  simp [dedup, Array.mapM_eq_mapM_toList]
  exact ⟨_, rfl⟩

/-- The update of router `v` is the result of its step. -/
theorem update_eq (v : Fin N.size) (Y : Fin N.size → RouterState) {x : Input}
    (hin : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st := by
  obtain ⟨st, hst⟩ := step_ok' v (N.states Y) hin
  refine ⟨st, hst, ?_⟩
  show N.routers[v].update N.routers (N.states Y) x = st
  unfold Router.update
  rw [hst]

end FatTree.Sol
