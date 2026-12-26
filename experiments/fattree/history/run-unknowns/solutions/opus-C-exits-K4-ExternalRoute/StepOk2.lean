import LeanBatfishLib

/-!
# Router updates that never fail, checking only the policies that are used

`LeanBatfish.Model.step_ok` asks every policy of a configuration to pass `callOk`. The cores'
`FROM-WAN` does not (it matches community-list ACLs, which `callOk` does not cover), although it
never fails. This is the same proof with the conditions narrowed to what an update runs:
the export policy of each session a neighbor sends on, the import policy of each session, the
redistribution policy, and the import of what peers outside the network announce, which is
given as a hypothesis (`RouterOk2.ext`) and proved elsewhere by the solver.
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Std.Do

set_option mvcgen.warning false

/-- What a router needs for its exports over session `s` not to fail. -/
structure ExportsOk2 (k : Router) (D : Array String) (s : Bgp.Session) : Prop where
  exportPol : ∃ pol, k.config.routingPolicies.find? s.localEnd.af.exportPolicy = some pol ∧
    callOk k.config D policyFuel false pol = true
  fromRib : k.config.exportBgpFromBgpRib = true
  noAddPath : s.additionalPaths = false
  noGen : s.localEnd.peer.generatedRoutes = #[]

theorem exportRoute_ok2 {k : Router} {D : Array String} {s : Bgp.Session} (h : ExportsOk2 k D s)
    (r : Route) : Ok (Bgp.exportRoute k.config s r) := by
  obtain ⟨pol, hp, hc⟩ := h.exportPol
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => exact ok_pure _
  | some pre =>
    simp only [hp]
    exact ok_bind (process_ok (D := D) hc) fun o _ => by split <;> exact ok_pure _

theorem exportPairs_ok2 {k : Router} {D : Array String} {s : Bgp.Session} (h : ExportsOk2 k D s)
    (ks : RouterState) : Ok (k.exportPairs ks s) := by
  unfold Router.exportPairs
  split
  · refine ok_bind (Model.collect_ok fun r _ => ?_) fun fromRib _ => ?_
    · split
      · exact ok_bind (exportRoute_ok2 h r) fun _ _ => ok_pure _
      · exact ok_pure _
    · simp only [h.fromRib, ↓reduceIte]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
  · exact ok_pure _

theorem exports_ok2 {k : Router} {D : Array String} {s : Bgp.Session} (h : ExportsOk2 k D s)
    (ks : RouterState) : Ok (k.exports ks s) := by
  unfold Router.exports
  split
  · refine ok_bind (exportPairs_ok2 h ks) fun pairs _ => ?_
    refine ok_bind (Model.collect_ok fun q _ => ?_) fun sent _ => ?_
    · simp only [h.noAddPath, Bool.false_eq_true, ↓reduceIte]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
    · simp only [h.noGen, Array.toList_empty, Router.collect]
      exact ok_bind (ok_pure _) fun _ _ => ok_pure _
  · exact ok_pure _

theorem importRoute_ok2 {c : Configuration} {D : Array String} {s : Bgp.Session} {r : Route}
    (hpol : ∀ pol, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol →
      callOk c D policyFuel false pol = true)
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
        · rename_i pol hp
          exact ok_bind (process_ok (D := D) (hpol pol hp)) fun _ _ => ok_pure _

theorem aggregateRoutes_ok2 (c : Configuration) (p : BgpProcess) (hagg : p.aggregates = #[])
    (cur : Array Route) (main : Rib) : Ok (Bgp.aggregateRoutes c p cur main) := by
  refine ok_of_triple ?_
  unfold Bgp.aggregateRoutes
  simp only [hagg, Array.toList_empty, List.mergeSort_nil, List.forIn_nil]
  mvcgen
  invariants
  · ⇓ _ => ⌜True⌝
  all_goals (try simp +zetaDelta only [])
  all_goals simp_all

/-- What a router needs for its update not to fail; `Ext ip x` says what a peer outside the
network at `ip` may announce. -/
structure RouterOk2 (net : Array Router) (Dof : Configuration → Array String) (r : Router)
    (Ext : Ip → Route → Prop) : Prop where
  redist : ∀ p, r.bgp = some p → (∀ pol, p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol →
    callOk r.config (Dof r.config) policyFuel false pol = true) ∧ p.independentNetworkPolicy = none ∧
    p.aggregates = #[]
  noAnn : r.announcements = #[]
  links : ∀ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ExportsOk2 k (Dof k.config) l.session.reverse ∧
    ∀ pol, l.session.localEnd.af.importPolicy.bind r.config.routingPolicies.find? = some pol →
      callOk r.config (Dof r.config) policyFuel false pol = true
  ext : ∀ e ∈ r.externalPeers, ∀ x, Ext e.1 x → Ok (Bgp.importRoute r.config e.2 x)
  noOspf : r.ospf = none
  noIsis : r.isis = none
  noStatics : r.conditionalStatics = #[]
  noGen : r.vrf.generatedRoutes = #[]
  noAddPath : r.addPathSessions = #[]

theorem bgpStep_ok2 {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    {Ext : Ip → Route → Prop} (h : RouterOk2 net Dof r Ext) (X : Nat → RouterState)
    (old : RouterState) (oldMain : Rib) {input : Input} (hin : ∀ a ∈ input, Ext a.1 a.2) :
    Ok (r.bgpStep net X old oldMain input) := by
  unfold Router.bgpStep
  split
  · rename_i p hp
    obtain ⟨hred, hind, hagg⟩ := h.redist p hp
    refine ok_bind (Model.collect_ok ?_) fun _ _ => ?_
    · intro nm hnm
      obtain ⟨name, mech⟩ := nm
      simp only []
      cases hpol : name.bind r.config.routingPolicies.find? with
      | none => exact ok_pure _
      | some pol =>
        have hname : name = p.redistributionPolicy := by
          split at hnm
          · simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hnm
            rcases hnm with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rfl
            · rw [hind] at hpol; simp at hpol
          · simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hnm
            exact hnm.1
        subst hname
        exact Model.collect_ok fun x _ =>
          Model.ok_ret_toArray (redistribute_ok (hred pol hpol) _ x)
    refine ok_bind (by simp only [h.noAnn, Array.toList_empty, Router.collect]; exact ok_pure _)
      fun _ _ => ?_
    refine ok_bind (Model.collect_ok fun l hl => ?_) fun _ _ => ?_
    · obtain ⟨k, hk, hke, himp⟩ := h.links l (Array.mem_toList_iff.mp hl)
      rw [hk]
      simp only []
      refine ok_bind (exports_ok2 hke _) fun xs hxs => ?_
      refine Model.collect_ok fun x hx => Model.ok_ret_toArray (importRoute_ok2 himp ?_)
      exact Model.exports_nextHop hxs hke.noAddPath x (Array.mem_toList_iff.mp hx)
    refine ok_bind (Model.collect_ok ?_) fun _ _ => ?_
    · intro a ha
      obtain ⟨ip, x⟩ := a
      have hx := hin (ip, x) (Array.mem_toList_iff.mp ha)
      simp only []
      split
      · exact ok_pure _
      · rename_i ip' s he
        have hmem := Array.mem_of_find?_eq_some he
        have hip : ip' = ip := by simpa using Array.find?_some he
        subst hip
        exact Model.ok_ret_toArray (h.ext _ hmem x hx)
    refine ok_bind (aggregateRoutes_ok2 _ _ hagg _ _) fun _ _ => ?_
    exact ⟨_, rfl⟩
  · exact ok_pure _

/-- **A router's update never fails** under `RouterOk2`, when its input is within `Ext`. -/
theorem step_ok2 {net : Array Router} {Dof : Configuration → Array String} {r : Router}
    {Ext : Ip → Route → Prop} (h : RouterOk2 net Dof r Ext) (X : Nat → RouterState)
    {input : Input} (hin : ∀ a ∈ input, Ext a.1 a.2) : Ok (r.step net X input) := by
  unfold Router.step
  refine ok_bind (by simp only [Router.ospfStep, h.noOspf]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (by simp only [Router.isisStep, h.noIsis]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind (bgpStep_ok2 h X _ _ hin) fun _ _ => ?_
  have hst : Ok (r.activeStatics (Rib.ofRoutes (X r.index).main)) := by
    simp only [Router.activeStatics, h.noStatics, Array.toList_empty, Router.collect]
    exact ok_pure _
  have hgn : Ok (r.generated (X r.index).main) := by
    simp only [Router.generated, h.noGen, Array.isEmpty_empty, ↓reduceIte]
    exact ok_pure _
  refine ok_bind hst fun _ _ => ?_
  refine ok_bind hgn fun _ _ => ?_
  refine ok_bind (by rw [h.noAddPath]; exact ok_pure _) fun _ _ => ?_
  refine ok_bind ?_ fun _ _ => ok_pure _
  rename_i hcol
  rw [h.noAddPath] at hcol
  simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hcol
  subst hcol
  unfold Router.assignPathIds
  simp [dedup, Array.mapM_eq_mapM_toList]
  exact ⟨_, rfl⟩

/-! ## The checks, computed -/

def exportsOk2B (k : Router) (D : Array String) (s : Bgp.Session) : Bool :=
  (match k.config.routingPolicies.find? s.localEnd.af.exportPolicy with
    | some pol => callOk k.config D policyFuel false pol
    | none => false) &&
  k.config.exportBgpFromBgpRib && !s.additionalPaths && s.localEnd.peer.generatedRoutes.isEmpty

theorem exportsOk2_of {k : Router} {D : Array String} {s : Bgp.Session}
    (h : exportsOk2B k D s = true) : ExportsOk2 k D s := by
  simp only [exportsOk2B, Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h
  obtain ⟨⟨⟨hp, hf⟩, ha⟩, hg⟩ := h
  refine ⟨?_, hf, ha, hg⟩
  split at hp
  · rename_i pol hpol; exact ⟨pol, hpol, hp⟩
  · cases hp

def polOkB (c : Configuration) (D : Array String) (o : Option RoutingPolicy) : Bool :=
  match o with
  | some pol => callOk c D policyFuel false pol
  | none => true

theorem polOk_of {c : Configuration} {D : Array String} {o : Option RoutingPolicy}
    (h : polOkB c D o = true) : ∀ pol, o = some pol → callOk c D policyFuel false pol = true := by
  intro pol hpol; subst hpol; exact h

/-- The checks of `RouterOk2` that do not mention routes. -/
def routerOk2B (net : Array Router) (r : Router) : Bool :=
  (match r.bgp with
    | some p => polOkB r.config (defaultNames r.config)
        (p.redistributionPolicy.bind r.config.routingPolicies.find?) &&
      p.independentNetworkPolicy.isNone && p.aggregates.isEmpty
    | none => true) &&
  r.announcements.isEmpty &&
  r.bgpLinks.all (fun l => match net[l.sender]? with
    | some k => exportsOk2B k (defaultNames k.config) l.session.reverse &&
        polOkB r.config (defaultNames r.config)
          (l.session.localEnd.af.importPolicy.bind r.config.routingPolicies.find?)
    | none => false) &&
  r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.addPathSessions.isEmpty

theorem routerOk2_of {net : Array Router} {r : Router} {Ext : Ip → Route → Prop}
    (h : routerOk2B net r = true)
    (hext : ∀ e ∈ r.externalPeers, ∀ x, Ext e.1 x → Ok (Bgp.importRoute r.config e.2 x)) :
    RouterOk2 net defaultNames r Ext := by
  simp only [routerOk2B, Bool.and_eq_true, Array.all_eq_true', Option.isNone_iff_eq_none,
    Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hb, hann⟩, hlk⟩, ho⟩, hi⟩, hs⟩, hg⟩, ha⟩ := h
  refine ⟨?_, hann, ?_, hext, ho, hi, hs, hg, ha⟩
  · intro p hp
    rw [hp] at hb
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at hb
    exact ⟨polOk_of hb.1.1, hb.1.2, hb.2⟩
  · intro l hl
    have := hlk l hl
    split at this
    · rename_i k hk
      simp only [Bool.and_eq_true] at this
      exact ⟨k, hk, exportsOk2_of this.1, polOk_of this.2⟩
    · cases this

end FatTree.Exits.K4.Trial
