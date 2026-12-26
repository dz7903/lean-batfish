import experiments.fattree.runs.trial.Session
import experiments.fattree.runs.trial.Reduce
import experiments.fattree.runs.trial.Fabric

/-!
# Good routes, and the check of every session
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

attribute [local irreducible] network

/-- The communities the policies read. -/
def K : List Community :=
  (List.range' 1 8).map tenantTag ++ [downTag, externalTag, Bgp.noExport, Bgp.noAdvertise]

/-- The memberships of a good route at a core (`core`) or another router, for tenants `S`. -/
def cls (S : List Nat) (core : Bool) (x : Community) : Bool :=
  x == externalTag || (!core && x == downTag) || S.any (fun t => x == tenantTag t)



def tierRank (v : Fin n) : Nat := (tier (hostOf network v)).getD 0

/-- The tier of an AS: 3 outside the fabric, 2 cores, 1 aggregation, 0 edge routers. -/
def asRank (a : Nat) : Nat :=
  if a < 4200000000 then 3 else if 4200100000 ≤ a then 2
  else if (a - 4200000000) % 1000 < 200 then 1 else 0

/-- A good route for `p` at router `v`. -/
def GoodR (S : List Nat) (v : Fin n) (r : Route) : Prop :=
  r.bgp.isSome = true ∧ r.generated = false ∧ r.nonRouting = false ∧
  (∀ x ∈ K, r.communities.contains x = cls S (isCoreB v) x) ∧
  (∀ s ∈ r.asPath, ∀ a ∈ s.asns, tierRank v < asRank a)

def kAgree (ν ν' : Community → Bool) : Bool := K.all fun x => ν x == ν' x

/-- The small fuel the checks evaluate policies with (`ab_mono_le` carries it to
`policyFuel`). -/
def smallFuel : Nat := 40

/-- What the class of good routes at `u` becomes over the session `l` of `v`. -/
def pipeC (cu cv : Configuration) (xname : String) (iname : Option String)
    (νu νv : Community → Bool) (tu tv : Nat) : Option Bool :=
  match cu.routingPolicies.find? xname, iname.bind cv.routingPolicies.find? with
  | some px, some pi =>
    match (ab cu νu (fun _ => false) smallFuel).call px with
    | some (r1, es1) =>
      if !r1.value then some false else
      let ν1 := commsAfter νu νu es1
      match (ab cv ν1 (fun _ => false) smallFuel).call pi with
      | some (r2, es2) =>
        if !r2.value then some false else
        if kAgree (commsAfter ν1 ν1 es2) νv && decide (tv < tu)
        then some true else none
      | none => none
    | none => none
  | _, _ => none

def pipe (S : List Nat) (v : Fin n) (l : BgpLink) (u : Fin n) : Option Bool :=
  pipeC network.routers[u].config network.routers[v].config
    l.session.reverse.localEnd.af.exportPolicy l.session.localEnd.af.importPolicy
    (cls S (isCoreB u)) (cls S (isCoreB v)) (tierRank u) (tierRank v)

/-- Both policies of a session exist and read no prefix list. -/
def polsOk (cu cv : Configuration) (xname : String) (iname : Option String) : Bool :=
  match cu.routingPolicies.find? xname, iname.bind cv.routingPolicies.find? with
  | some px, some pi => (frP cu [] policyFuel).call px && (frP cv [] policyFuel).call pi
  | _, _ => false

theorem polsOk_spec {cu cv : Configuration} {xname : String} {iname : Option String}
    (h : polsOk cu cv xname iname = true) :
    (∀ px, cu.routingPolicies.find? xname = some px → (frP cu [] policyFuel).call px = true) ∧
    (∀ pi, iname.bind cv.routingPolicies.find? = some pi → (frP cv [] policyFuel).call pi = true) := by
  unfold polsOk at h
  split at h
  · rename_i px pi hpx hpi
    simp only [Bool.and_eq_true] at h
    exact ⟨fun px' h' => by rw [hpx] at h'; cases h'; exact h.1,
      fun pi' h' => by rw [hpi] at h'; cases h'; exact h.2⟩
  · cases h

/-- The static facts of the session `l` of `v` from `u`. -/
def sessStatic (v : Fin n) (l : BgpLink) (u : Fin n) : Bool :=
  let cu := network.routers[u].config
  let cv := network.routers[v].config
  l.session.isEbgp && l.session.remoteEnd.af.capabilities.sendCommunity &&
  l.session.remoteEnd.af.capabilities.allowRemoteAsOut != .exceptReceivedFrom &&
  asRank l.session.localAs == tierRank v && asRank l.session.remoteAs == tierRank u &&
  polsOk cu cv l.session.reverse.localEnd.af.exportPolicy l.session.localEnd.af.importPolicy

def allSessions (S : List Nat) : Bool :=
  (List.finRange n).all fun v => network.routers[v].bgpLinks.all fun l =>
    if h : l.sender < n then
      sessStatic v l ⟨l.sender, h⟩ && (pipe S v l ⟨l.sender, h⟩).isSome
    else false

theorem commsAfter_pt {ν0 ν0' cur cur' : Community → Bool} {y : Community}
    (h0 : ∀ z, z = y → ν0 z = ν0' z) : ∀ (es : List Eff), cur y = cur' y →
    commsAfter ν0 cur es y = commsAfter ν0' cur' es y
  | [], h => h
  | .comm cs :: es, _ => commsAfter_pt h0 es (by simp [h0 y rfl])
  | .lp _ :: es, h => commsAfter_pt h0 es h
  | .med _ :: es, h => commsAfter_pt h0 es h
  | .weight _ :: es, h => commsAfter_pt h0 es h
  | .origin _ :: es, h => commsAfter_pt h0 es h

theorem pipeC_spec {cu cv : Configuration} {xname : String} {iname : Option String}
    {νu νv : Community → Bool} {tu tv : Nat} {b : Bool}
    (h : pipeC cu cv xname iname νu νv tu tv = some b) :
    ∃ px pi, cu.routingPolicies.find? xname = some px ∧ iname.bind cv.routingPolicies.find? = some pi ∧
      ∃ r1 es1, (ab cu νu (fun _ => false) smallFuel).call px = some (r1, es1) ∧
        (r1.value = true → ∃ r2 es2,
          (ab cv (commsAfter νu νu es1) (fun _ => false) smallFuel).call pi = some (r2, es2) ∧
          (r2.value = true →
            kAgree (commsAfter (commsAfter νu νu es1) (commsAfter νu νu es1) es2) νv = true ∧
            tv < tu)) := by
  unfold pipeC at h
  dsimp only at h
  split at h
  · rename_i px pi hpx hpi
    refine ⟨px, pi, hpx, hpi, ?_⟩
    split at h
    · rename_i r1 es1 hab1
      refine ⟨r1, es1, hab1, fun hv1 => ?_⟩
      simp only [hv1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i r2 es2 hab2
        refine ⟨r2, es2, hab2, fun hv2 => ?_⟩
        simp only [hv2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          exact hk
        · cases h
      · cases h
    · cases h
  · cases h

/-- The community lists of a configuration read only communities of `K`. -/
def atomsOk (c : Configuration) : Bool :=
  c.communitySetMatchExprs.all fun (_, m) => (csmAtoms m).all (· ∈ K)

theorem csm_eq_of_atoms {c : Configuration} (hc : atomsOk c = true) {ν ν' : Community → Bool}
    (h : ∀ x ∈ K, ν x = ν' x) :
    ∀ name m, c.communitySetMatchExprs.find? name = some m → csmAb ν m = csmAb ν' m := by
  intro name m hm
  apply csmAb_congr
  intro x hx
  simp only [atomsOk, Array.all_eq_true'] at hc
  simp only [NameMap.find?, Option.map_eq_some_iff] at hm
  obtain ⟨⟨nm, m'⟩, hfind, rfl⟩ := hm
  have := hc _ (Array.mem_of_find?_eq_some hfind)
  simp only [List.all_eq_true, decide_eq_true_eq] at this
  exact h x (this x hx)

theorem K_standard : ∀ x ∈ K, x.isStandard = true := by decide

/-- A session evaluated with `ab` at the memberships `ν` agrees with the memberships `νc` of the
class, on `K`. -/
theorem ab_class {c : Configuration} (hc : atomsOk c = true) {ν νc : Community → Bool}
    (h : ∀ x ∈ K, ν x = νc x) {pol : RoutingPolicy} {v : Result × List Eff}
    (hab : (ab c νc (fun _ => false) smallFuel).call pol = some v) :
    (ab c ν (fun _ => false) policyFuel).call pol = some v := by
  have := ab_mono_le c νc _ pol v smallFuel hab policyFuel (by decide)
  rw [ab_congr (csm_eq_of_atoms hc h) policyFuel]
  exact this

/-- A good route in a class: memberships `ν` on `K`, AS ranks above `t`. -/
structure InClass (ν : Community → Bool) (t : Nat) (r : Route) : Prop where
  bgp : r.bgp.isSome = true
  gen : r.generated = false
  nr : r.nonRouting = false
  comms : ∀ x ∈ K, r.communities.contains x = ν x
  path : ∀ s ∈ r.asPath, ∀ a ∈ s.asns, t < asRank a

/-- The facts of a session (seen from the receiver) that the transfer lemmas need. -/
structure SessOk (cu cv : Configuration) (s : Bgp.Session) (tu tv : Nat) : Prop where
  fragU : FragOk cu
  fragV : FragOk cv
  atomsU : atomsOk cu = true
  atomsV : atomsOk cv = true
  ebgp : s.isEbgp = true
  send : s.remoteEnd.af.capabilities.sendCommunity = true
  mode : s.remoteEnd.af.capabilities.allowRemoteAsOut ≠ .exceptReceivedFrom
  rankV : asRank s.localAs = tv
  rankU : asRank s.remoteAs = tu
  pols : polsOk cu cv s.reverse.localEnd.af.exportPolicy s.localEnd.af.importPolicy = true

theorem fr_of_find {c : Configuration} (hc : FragOk c) {name : String} {p : RoutingPolicy}
    (h : c.routingPolicies.find? name = some p) : (fr c policyFuel).call p = true :=
  hc.2 name p h

theorem fr_of_bind {c : Configuration} (hc : FragOk c) {o : Option String} {p : RoutingPolicy}
    (h : o.bind c.routingPolicies.find? = some p) : (fr c policyFuel).call p = true := by
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨name, _, h⟩ := h
  exact hc.2 name p h

/-- **A session keeps good routes good.** -/
theorem transfer_core (hq : QsortMem) {cu cv : Configuration} {s : Bgp.Session} {tu tv : Nat}
    (hs : SessOk cu cv s tu tv) {νu νv : Community → Bool} {b : Bool}
    (hpipe : pipeC cu cv s.reverse.localEnd.af.exportPolicy s.localEnd.af.importPolicy νu νv tu tv
      = some b)
    {r x y : Route} (hr : InClass νu tu r)
    (hexp : Bgp.exportRoute cu s.reverse r = .ok (some x))
    (himp : Bgp.importRoute cv s x = .ok (some y)) : InClass νv tv y := by
  obtain ⟨px, pi, hpx, hpi, r1, es1, hab1, hlive⟩ := pipeC_spec hpipe
  obtain ⟨pre, hpre, res1, es1', hab1', hv1, hx⟩ :=
    export_view hs.fragU.1 hpx (fr_of_find hs.fragU hpx) ((polsOk_spec hs.pols).1 px hpx) hexp
  have e1 := ab_class hs.atomsU (fun z hz => hr.comms z hz) hab1
  rw [hab1'] at e1
  simp only [Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨r2, es2, hab2, hfin⟩ := hlive hv1
  obtain ⟨attrsPre, hbr, hpc, hpa, hpnh, hpnr, hpg, hpn, hpb⟩ := preExport_view hpre
  have hsend : s.reverse.localEnd.af.capabilities.sendCommunity = true := hs.send
  have heb : s.reverse.isEbgp = true := hs.ebgp
  obtain ⟨of1, of2, of3, of4, of5, of6, of7⟩ := applyEffs_frame r.communities es1' pre
  have hob : (applyEffs r.communities pre es1').bgp.isSome = true := of6.trans hpb
  obtain ⟨xc, xa, xnr, xg, xn, xb, xnh⟩ :=
    postExport_view s.reverse r.nextHopIp? (applyEffs r.communities pre es1') hob hsend heb
  have hxK : ∀ z ∈ K, x.communities.contains z = commsAfter νu νu es1' z := by
    intro z hz
    rw [hx, xc z (K_standard z hz), applyEffs_comms hq r.communities es1' pre hpb z, hpc]
    exact commsAfter_pt (fun w hw => by rw [hw]; exact hr.comms z hz) es1' (hr.comms z hz)
  obtain ⟨attrsX, nhip, hxb, hxpath, hxnh, res2, es2', hab2', hv2, hy⟩ :=
    import_view hs.fragV.1 hpi (fr_of_bind hs.fragV hpi) ((polsOk_spec hs.pols).2 pi hpi) himp
  have e2 := ab_class hs.atomsV (ν := fun z => x.communities.contains z) (fun z hz => hxK z hz) hab2
  rw [hab2'] at e2
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  obtain ⟨hk, htt⟩ := hfin hv2
  simp only [kAgree, List.all_eq_true, beq_iff_eq] at hk
  obtain ⟨yf1, yf2, yf3, yf4, yf5, yf6, yf7⟩ := applyEffs_frame x.communities es2' (importB s x attrsX nhip)
  have hbIc : (importB s x attrsX nhip).communities = x.communities := by
    simp [importB, Route.communities, hxb]
  have hbIp : (importB s x attrsX nhip).asPath = x.asPath := by
    simp [importB, Route.asPath, hxb]
  subst hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [yf6]; simp [importB]
  · rw [yf3]; show x.generated = false; rw [hx, xg, of3, hpg]; exact hr.gen
  · rw [yf4]; show x.nonRouting = false; rw [hx, xnr, of4, hpnr]
  · intro z hz
    have hbb : (importB s x attrsX nhip).bgp.isSome = true := by simp [importB]
    rw [applyEffs_comms hq x.communities es2' _ hbb z, hbIc, ← hk z hz]
    exact commsAfter_pt (fun w hw => by rw [hw]; exact hxK z hz) es2' (hxK z hz)
  · intro st hst a ha
    rw [yf7, hbIp, hx, xa] at hst
    rcases Array.mem_append.mp hst with hst | hst
    · simp only [List.mem_toArray, List.mem_singleton] at hst
      subst hst
      simp only [AsSet.single, List.mem_toArray, List.mem_singleton] at ha
      subst ha
      show tv < asRank s.reverse.localAs
      have : s.reverse.localAs = s.remoteAs := rfl
      rw [this, hs.rankU]; exact htt
    · rw [of7, hpa] at hst
      exact Nat.lt_trans htt (hr.path st hst a ha)

theorem containsAs_false {path : AsPath} {a t : Nat} (hp : ∀ s ∈ path, ∀ b ∈ s.asns, t < asRank b)
    (ha : asRank a ≤ t) : Bgp.AsPath.containsAs path a = false := by
  unfold Bgp.AsPath.containsAs
  rw [Array.any_eq_false']
  intro s hs
  unfold Bgp.AsSet.contains
  intro h
  rw [Array.contains_iff_mem] at h
  have := hp s hs a h
  omega

theorem allowAsPathOut_true {path : AsPath} {a t : Nat} (hp : ∀ s ∈ path, ∀ b ∈ s.asns, t < asRank b)
    (ha : asRank a ≤ t) (mode : AllowRemoteAsOut) : Bgp.allowAsPathOut path a mode = true := by
  cases mode with
  | always => rfl
  | exceptReceivedFrom => rfl
  | never => simp [Bgp.allowAsPathOut, containsAs_false hp ha]
  | exceptFirst =>
    simp only [Bgp.allowAsPathOut]
    split
    · rfl
    · rename_i s hs
      have hmem : s ∈ path := Array.mem_of_getElem? hs
      unfold Bgp.AsSet.contains
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro h
      rw [Array.contains_iff_mem] at h
      have := hp s hmem a h
      omega

/-- What the export then import of a route of the class `νu` gives, on `K`. -/
theorem export_comms (hq : QsortMem) {s : Bgp.Session}
    (hsend : s.reverse.localEnd.af.capabilities.sendCommunity = true) (heb : s.reverse.isEbgp = true)
    {νu : Community → Bool} {tu : Nat} {r pre : Route} (hr : InClass νu tu r)
    (hpre : Bgp.preExport s.reverse r = some pre) (es : List Eff) :
    ∀ z ∈ K, (Bgp.postExport s.reverse r.nextHopIp? (applyEffs r.communities pre es)).communities.contains z
      = commsAfter νu νu es z := by
  obtain ⟨attrsPre, hbr, hpc, hpa, hpnh, hpnr, hpg, hpn, hpb⟩ := preExport_view hpre
  obtain ⟨of1, of2, of3, of4, of5, of6, of7⟩ := applyEffs_frame r.communities es pre
  have hob : (applyEffs r.communities pre es).bgp.isSome = true := of6.trans hpb
  obtain ⟨xc, -⟩ := postExport_view s.reverse r.nextHopIp? (applyEffs r.communities pre es) hob hsend heb
  intro z hz
  rw [xc z (K_standard z hz), applyEffs_comms hq r.communities es pre hpb z, hpc]
  exact commsAfter_pt (fun w hw => by rw [hw]; exact hr.comms z hz) es (hr.comms z hz)

/-- **A good route crosses an open link**, when a route of its class does. -/
theorem live_core (hq : QsortMem) {cu cv : Configuration} {s : Bgp.Session} {tu tv : Nat}
    (hs : SessOk cu cv s tu tv) {νu νv : Community → Bool} {b : Bool}
    (hpipe : pipeC cu cv s.reverse.localEnd.af.exportPolicy s.localEnd.af.importPolicy νu νv tu tv
      = some b)
    (hne : νu Bgp.noExport = false) (hna : νu Bgp.noAdvertise = false)
    {rep x' y' : Route} (hrep : InClass νu tu rep)
    (hexp' : Bgp.exportRoute cu s.reverse rep = .ok (some x'))
    (himp' : Bgp.importRoute cv s x' = .ok (some y'))
    {r : Route} (hr : InClass νu tu r) :
    ∃ e z, Bgp.exportRoute cu s.reverse r = .ok (some e) ∧ Bgp.importRoute cv s e = .ok (some z) ∧
      z.network = r.network ∧ z.nextHop = .ip s.remoteIp := by
  obtain ⟨px, pi, hpx, hpi, r1, es1, hab1, hlive⟩ := pipeC_spec hpipe
  have hsend : s.reverse.localEnd.af.capabilities.sendCommunity = true := hs.send
  have heb : s.reverse.isEbgp = true := hs.ebgp
  -- The representative route is accepted, so the class is.
  obtain ⟨preR, hpreR, resR, esR, habR, hvR, hxR⟩ :=
    export_view hs.fragU.1 hpx (fr_of_find hs.fragU hpx) ((polsOk_spec hs.pols).1 px hpx) hexp'
  have eR := ab_class hs.atomsU (fun z hz => hrep.comms z hz) hab1
  rw [habR] at eR
  simp only [Option.some.injEq, Prod.mk.injEq] at eR
  obtain ⟨rfl, rfl⟩ := eR
  obtain ⟨r2, es2, hab2, hfin⟩ := hlive hvR
  have hxRK := export_comms hq hsend heb hrep hpreR esR
  rw [← hxR] at hxRK
  obtain ⟨attrsR, nhR, -, -, -, res2R, es2R, hab2R, hv2R, -⟩ :=
    import_view hs.fragV.1 hpi (fr_of_bind hs.fragV hpi) ((polsOk_spec hs.pols).2 pi hpi) himp'
  have e2R := ab_class hs.atomsV (ν := fun z => x'.communities.contains z) (fun z hz => hxRK z hz) hab2
  rw [hab2R] at e2R
  simp only [Option.some.injEq, Prod.mk.injEq] at e2R
  obtain ⟨rfl, rfl⟩ := e2R
  obtain ⟨-, htt⟩ := hfin hv2R
  -- The actual route.
  obtain ⟨attrs, hb⟩ := Option.isSome_iff_exists.mp hr.bgp
  have hrK := hr.comms
  have hpre : (Bgp.preExport s.reverse r).isSome = true := by
    refine preExport_some hb heb ?_ ?_ ?_ hs.mode
    · have := hrK Bgp.noAdvertise (by decide)
      simp only [Route.communities, hb, Option.map_some, Option.getD_some] at this
      rw [this, hna]
    · have := hrK Bgp.noExport (by decide)
      simp only [Route.communities, hb, Option.map_some, Option.getD_some] at this
      rw [this, hne]
    · have hp : ∀ s' ∈ attrs.asPath, ∀ a ∈ s'.asns, tv < asRank a := by
        intro s' hs' a ha
        have := hr.path s' (by simp [Route.asPath, hb]; exact hs') a ha
        omega
      exact allowAsPathOut_true hp (by show asRank s.localAs ≤ tv; rw [hs.rankV]; exact Nat.le_refl _) _
  obtain ⟨pre, hpre⟩ := Option.isSome_iff_exists.mp hpre
  have hab1r := ab_class hs.atomsU (fun z hz => hr.comms z hz) hab1
  have hexp := export_of_view hs.fragU.1 hpx (fr_of_find hs.fragU hpx) ((polsOk_spec hs.pols).1 px hpx) hpre hab1r hvR
  obtain ⟨attrsPre, hbr, hpc, hpa, hpnh, hpnr, hpg, hpn, hpb⟩ := preExport_view hpre
  obtain ⟨of1, of2, of3, of4, of5, of6, of7⟩ := applyEffs_frame r.communities esR pre
  have hob : (applyEffs r.communities pre esR).bgp.isSome = true := of6.trans hpb
  obtain ⟨-, xa, -, -, xn, xb, xnh⟩ :=
    postExport_view s.reverse r.nextHopIp? (applyEffs r.communities pre esR) hob hsend heb
  have heK := export_comms hq hsend heb hr hpre esR
  generalize hT : Bgp.postExport s.reverse r.nextHopIp? (applyEffs r.communities pre esR) = e at hexp xa xn xb xnh heK
  obtain ⟨attrsE, hbE⟩ := Option.isSome_iff_exists.mp xb
  have hab2e := ab_class hs.atomsV (ν := fun z => e.communities.contains z) (fun z hz => heK z hz) hab2
  have hnh : e.nextHopIp? = some s.remoteIp := by
    rw [xnh]
    have : (applyEffs r.communities pre esR).nextHopIp? = none := by
      simp only [Route.nextHopIp?, of2, hpnh]
    rw [this]; rfl
  have hpathE : Bgp.AsPath.containsAs attrsE.asPath s.localAs = false := by
    have hea : e.asPath = attrsE.asPath := by simp [Route.asPath, hbE]
    rw [← hea, xa]
    refine containsAs_false (t := tv) ?_ (by rw [hs.rankV]; exact Nat.le_refl _)
    intro st hst a ha
    rcases Array.mem_append.mp hst with hst | hst
    · simp only [List.mem_toArray, List.mem_singleton] at hst
      subst hst
      simp only [AsSet.single, List.mem_toArray, List.mem_singleton] at ha
      subst ha
      show tv < asRank s.reverse.localAs
      have : s.reverse.localAs = s.remoteAs := rfl
      rw [this, hs.rankU]; exact htt
    · rw [of7, hpa] at hst
      exact Nat.lt_trans htt (hr.path st hst a ha)
  have himp := import_of_view hs.fragV.1 hpi (fr_of_bind hs.fragV hpi) ((polsOk_spec hs.pols).2 pi hpi) hbE hpathE hnh
    hab2e hv2R
  refine ⟨e, _, hexp, himp, ?_, ?_⟩
  · obtain ⟨yf1, -⟩ := applyEffs_frame e.communities es2R (importB s e attrsE s.remoteIp)
    rw [yf1]
    show e.network = r.network
    rw [xn, of1, hpn]
  · obtain ⟨-, yf2, -⟩ := applyEffs_frame e.communities es2R (importB s e attrsE s.remoteIp)
    rw [yf2]
    rfl

/-- The memberships of an announcement for the tenants `S`, on `K`. -/
def annν (S : List Nat) (x : Community) : Bool := S.any fun t => x == tenantTag t

theorem tenantTag_beq : ∀ t ∈ List.range' 1 8, ∀ t' ∈ List.range' 1 8,
    (tenantTag t == tenantTag t') = (t == t') := by decide

theorem annν_tenant {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) {t : Nat} (ht : 1 ≤ t ∧ t ≤ 8) :
    annν S (tenantTag t) = decide (t ∈ S) := by
  unfold annν
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t', ht', h⟩
    have := tenantTag_beq t (by simp; omega) t' (by have := hS t' ht'; simp; omega)
    rw [h] at this
    have := (beq_iff_eq.mp this.symm)
    subst this; exact ht'
  · intro h; exact ⟨t, h, by simp⟩

theorem annν_other {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) {x : Community}
    (hx : ∀ t ∈ List.range' 1 8, (x == tenantTag t) = false) : annν S x = false := by
  unfold annν
  rw [List.any_eq_false]
  intro t ht
  have := hx t (by have := hS t ht; simp; omega)
  simp [this]

/-- An announcement for `p`, in order for `S`, is in the class `annν S`. -/
theorem announcement_class {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) {r : Route}
    (hin : InOrder S r) : ∀ x ∈ K, r.communities.contains x = annν S x := by
  obtain ⟨hten, hdown, hext, hne, hna, -⟩ := hin
  intro x hx
  simp only [K, List.mem_append, List.mem_map, List.mem_range'_1, List.mem_cons,
    List.mem_nil_iff, or_false] at hx
  rcases hx with ⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl
  · rw [annν_tenant hS (by omega)]
    have := hten t (by omega) (by omega)
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact this
  · rw [show r.communities = communitiesOf r from rfl, hdown, annν_other hS (by decide)]
  · rw [show r.communities = communitiesOf r from rfl, hext, annν_other hS (by decide)]
  · rw [show r.communities = communitiesOf r from rfl, hne, annν_other hS (by decide)]
  · rw [show r.communities = communitiesOf r from rfl, hna, annν_other hS (by decide)]

theorem ab_classπ {c : Configuration} (hc : atomsOk c = true) {ν νc : Community → Bool}
    (h : ∀ x ∈ K, ν x = νc x) {π : BooleanExpr → Bool} {pol : RoutingPolicy}
    {v : Result × List Eff} (hab : (ab c νc π smallFuel).call pol = some v) :
    (ab c ν π policyFuel).call pol = some v := by
  have := ab_mono_le c νc _ pol v smallFuel hab policyFuel (by decide)
  rw [ab_congr (csm_eq_of_atoms hc h) policyFuel]
  exact this

/-- What the import of an announcement for `S` gives, for both results of the prefix list. -/
def wanPipe (cv : Configuration) (iname : Option String) (S : List Nat) (νv : Community → Bool) :
    Bool :=
  match iname.bind cv.routingPolicies.find? with
  | some pi =>
    (frP cv ["FABRIC"] policyFuel).call pi &&
    (match cv.routeFilterLists.find? "FABRIC" with
      | some l => l.lines.all lineInFabric
      | none => false) &&
    [true, false].all fun b =>
      match (ab cv (annν S) (fun _ => b) smallFuel).call pi with
      | some (r, es) => (b || r.value) && (!r.value || kAgree (commsAfter (annν S) (annν S) es) νv)
      | none => false
  | none => false

theorem wan_core (hq : QsortMem) {cv : Configuration} {s : Bgp.Session} {tv : Nat}
    (hfrag : FragOk cv) (hatoms : atomsOk cv = true) (hrank : asRank s.localAs = tv) (htv : tv < 3)
    {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) {νv : Community → Bool}
    (hw : wanPipe cv s.localEnd.af.importPolicy S νv = true)
    {peer : Ip} {net : Prefix} {asPath : AsPath} {comms : CommunitySet} {med : Nat}
    {origin : OriginType}
    (hin : InOrder S (announcement peer net asPath comms med origin)) :
    (∀ y, Bgp.importRoute cv s (announcement peer net asPath comms med origin) = .ok (some y) →
      InClass νv tv y) ∧
    (External net → ∃ z, Bgp.importRoute cv s (announcement peer net asPath comms med origin) =
      .ok (some z) ∧ z.network = net ∧ z.nextHop = .ip peer) := by
  let a := announcement peer net asPath comms med origin
  unfold wanPipe at hw
  split at hw
  · rename_i pi hpi
    simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hw
    obtain ⟨⟨hfp, hfab⟩, hbt, hbf⟩ := hw
    let b0 := match cv.routeFilterLists.find? "FABRIC" with
      | some l => l.permits a.network
      | none => false
    have hπ : ∀ n ∈ ["FABRIC"], (fun _ => b0) (BooleanExpr.matchPrefixSet (.named n)) =
        match cv.routeFilterLists.find? n with
        | some l => l.permits a.network
        | none => false := by
      intro n hn; simp only [List.mem_singleton] at hn; subst hn; rfl
    have hK := announcement_class hS hin
    have hpathOk : ∀ st ∈ a.asPath, ∀ x ∈ st.asns, tv < asRank x := by
      intro st hst x hx
      have := hin.2.2.2.2.2 st hst x hx
      unfold asRank; simp [this]; omega
    have hgen := fun b (hb : (match (ab cv (annν S) (fun _ => b) smallFuel).call pi with
        | some (r, es) => (b || r.value) && (!r.value || kAgree (commsAfter (annν S) (annν S) es) νv)
        | none => false) = true) => hb
    refine ⟨fun y hy => ?_, fun hext => ?_⟩
    · obtain ⟨attrs, nhip, hab, hpath, hnh, res, es, habv, hv, rfl⟩ :=
        import_viewA hfrag.1 hpi (fun _ => b0) hπ (fr_of_bind hfrag hpi) hfp hy
      have hcheck : ∀ b : Bool, b = b0 → ∃ r es', (ab cv (annν S) (fun _ => b) smallFuel).call pi =
          some (r, es') ∧ (r.value = true → kAgree (commsAfter (annν S) (annν S) es') νv = true) := by
        intro b _
        have hb : (match (ab cv (annν S) (fun _ => b) smallFuel).call pi with
          | some (r, es) => (b || r.value) && (!r.value || kAgree (commsAfter (annν S) (annν S) es) νv)
          | none => false) = true := by cases b <;> assumption
        split at hb
        · rename_i r es' habr
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
          refine ⟨r, es', habr, fun hr => ?_⟩
          rcases hb.2 with h | h
          · rw [hr] at h; cases h
          · exact h
        · cases hb
      obtain ⟨r1, es1, hab1, hk⟩ := hcheck b0 rfl
      have e1 := ab_classπ hatoms (ν := fun z => a.communities.contains z) hK hab1
      rw [habv] at e1
      simp only [Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      have hk := hk hv
      simp only [kAgree, List.all_eq_true, beq_iff_eq] at hk
      obtain ⟨yf1, yf2, yf3, yf4, yf5, yf6, yf7⟩ := applyEffs_frame a.communities es (importB s a attrs nhip)
      have hbb : (importB s a attrs nhip).bgp.isSome = true := by simp [importB]
      refine ⟨by rw [yf6]; exact hbb, by rw [yf3]; rfl, by rw [yf4]; rfl, fun z hz => ?_, ?_⟩
      · rw [applyEffs_comms hq a.communities es _ hbb z]
        have hbIc : (importB s a attrs nhip).communities = a.communities := by
          simp [importB, Route.communities, hab]
        rw [hbIc, ← hk z hz]
        exact commsAfter_pt (fun w hw => by rw [hw]; exact hK z hz) es (hK z hz)
      · intro st hst x hx
        rw [yf7] at hst
        have : (importB s a attrs nhip).asPath = a.asPath := by simp [importB, Route.asPath, hab]
        rw [this] at hst
        exact hpathOk st hst x hx
    · have hb0 : b0 = false := by
        show (match cv.routeFilterLists.find? "FABRIC" with
          | some l => l.permits a.network
          | none => false) = false
        split
        · rename_i l hl
          rw [hl] at hfab
          exact permits_external hfab hext
        · rfl
      have hb : (match (ab cv (annν S) (fun _ => false) smallFuel).call pi with
          | some (r, es) => (false || r.value) && (!r.value || kAgree (commsAfter (annν S) (annν S) es) νv)
          | none => false) = true := hbf
      split at hb
      · rename_i r es habr
        simp only [Bool.and_eq_true, Bool.false_or] at hb
        have habr' := ab_classπ hatoms (ν := fun z => a.communities.contains z) hK habr
        rw [← hb0] at habr'
        have hpath : Bgp.AsPath.containsAs asPath s.localAs = false :=
          containsAs_false (t := tv) hpathOk (by rw [hrank]; exact Nat.le_refl _)
        obtain ⟨attrs, hattrs⟩ : ∃ attrs, a.bgp = some attrs := ⟨_, rfl⟩
        have hpath' : Bgp.AsPath.containsAs attrs.asPath s.localAs = false := by
          simp only [a, announcement, Option.some.injEq] at hattrs
          rw [← hattrs]; exact hpath
        have himp := import_of_viewA (nhip := peer) hfrag.1 hpi
          (fun _ => b0) hπ (fr_of_bind hfrag hpi) hfp hattrs hpath' rfl habr' hb.1
        refine ⟨_, himp, ?_, ?_⟩
        · obtain ⟨yf1, -⟩ := applyEffs_frame a.communities es (importB s a attrs peer)
          rw [yf1]; rfl
        · obtain ⟨-, yf2, -⟩ := applyEffs_frame a.communities es (importB s a attrs peer)
          rw [yf2]; rfl
      · cases hb
  · cases hw

end FatTree.Exits.K40.Trial
