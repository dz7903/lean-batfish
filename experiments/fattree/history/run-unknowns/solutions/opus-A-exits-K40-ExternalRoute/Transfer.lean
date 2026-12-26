import experiments.fattree.runs.trial.Checks

/-!
# A route of a known class over one session

What the abstract evaluator says about a link (`linkOutcome`), for a route whose tracked
communities are those of a class: the route is rejected, or arrives with the tracked
communities of the receiver's class, its network, an AS path one longer and the sender's
address as next hop.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree LeanBatfish.Policy

/-! ## Writes -/

theorem applyWs_cons (orig : CommunitySet) (r : Route) (w : Wr) (ws : List Wr) :
    applyWs orig r (w :: ws) = applyWs orig (applyW orig r w) ws := rfl

theorem applyWs_network (orig : CommunitySet) (ws : List Wr) :
    ∀ r : Route, (applyWs orig r ws).network = r.network := by
  induction ws with
  | nil => intro r; rfl
  | cons w ws ih => intro r; rw [applyWs_cons, ih]; cases w <;> rfl

theorem applyWs_nextHop (orig : CommunitySet) (ws : List Wr) :
    ∀ r : Route, (applyWs orig r ws).nextHop = r.nextHop := by
  induction ws with
  | nil => intro r; rfl
  | cons w ws ih => intro r; rw [applyWs_cons, ih]; cases w <;> rfl

theorem applyWs_generated (orig : CommunitySet) (ws : List Wr) :
    ∀ r : Route, (applyWs orig r ws).generated = r.generated := by
  induction ws with
  | nil => intro r; rfl
  | cons w ws ih => intro r; rw [applyWs_cons, ih]; cases w <;> rfl

theorem applyWs_protocol (orig : CommunitySet) (ws : List Wr) :
    ∀ r : Route, (applyWs orig r ws).protocol = r.protocol := by
  induction ws with
  | nil => intro r; rfl
  | cons w ws ih => intro r; rw [applyWs_cons, ih]; cases w <;> rfl

theorem applyWs_bgp_isSome (orig : CommunitySet) (ws : List Wr) :
    ∀ r : Route, (applyWs orig r ws).bgp.isSome = r.bgp.isSome := by
  induction ws with
  | nil => intro r; rfl
  | cons w ws ih =>
    intro r; rw [applyWs_cons, ih]
    cases w <;> simp [applyW, Route.modifyBgp]

theorem applyWs_asPath (orig : CommunitySet) (ws : List Wr) :
    ∀ r : Route, (applyWs orig r ws).asPath = r.asPath := by
  induction ws with
  | nil => intro r; rfl
  | cons w ws ih =>
    intro r; rw [applyWs_cons, ih]
    cases w <;> cases h : r.bgp <;> simp [applyW, Route.modifyBgp, Route.asPath, h]

theorem applyWs_comms (orig : CommunitySet) (ws : List Wr) :
    ∀ r : Route, r.bgp.isSome = true → (applyWs orig r ws).communities =
      match lastComms ws with
      | none => r.communities
      | some L => unionVal orig L := by
  induction ws with
  | nil => intro r _; rfl
  | cons w ws ih =>
    intro r hr
    have hw : (applyW orig r w).bgp.isSome = true := by
      cases w <;> simp_all [applyW, Route.modifyBgp]
    rw [applyWs_cons, ih _ hw]
    simp only [lastComms]
    cases lastComms ws with
    | some L => rfl
    | none =>
      cases w <;> cases h : r.bgp <;> simp_all [applyW, Route.modifyBgp, Route.communities]

/-- The tracked communities after writes, from those before. -/
theorem after_contains (orig : CommunitySet) (r : Route) (hr : r.bgp.isSome = true)
    (pres : List Community) (horig : ∀ x ∈ tracked, orig.contains x = pres.contains x)
    (hrc : ∀ x ∈ tracked, r.communities.contains x = pres.contains x) (ws : List Wr) :
    ∀ x ∈ tracked, (applyWs orig r ws).communities.contains x = (after pres ws).contains x := by
  intro x hx
  rw [applyWs_comms orig ws r hr]
  unfold after
  cases lastComms ws with
  | none => exact hrc x hx
  | some L =>
    rw [contains_unionVal, horig x hx]
    simp only [List.contains_append]
    congr 1
    cases hL : L.contains x <;> simp [List.contains_iff_mem, List.mem_filter, hx, hL] <;>
      simpa [Array.contains_iff_mem] using hL


/-! ## Classes of routes -/

/-- A route for the tenants `S` at a router of tier `t`: a BGP route, with the tracked
communities of the tier's class, and AS numbers the tier allows on its path. -/
structure Cls (S : List Nat) (t : Nat) (r : Route) : Prop where
  bgp : r.bgp.isSome = true
  gen : r.generated = false
  comms : ∀ x ∈ tracked, r.communities.contains x = (classOf S (t != 2)).contains x
  path : ∀ seg ∈ r.asPath, ∀ a ∈ seg.asns, asAllowed t a = true

theorem class_marks : ∀ S ∈ allS, ∀ d : Bool,
    (classOf S d).contains Bgp.noExport = false ∧ (classOf S d).contains Bgp.noAdvertise = false := by
  decide

theorem tracked_marks : Bgp.noExport ∈ tracked ∧ Bgp.noAdvertise ∈ tracked := by decide

theorem preExport_eq (s : Bgp.Session) (r : Route) (hs : s.isEbgp = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hb : r.bgp.isSome = true) (hna : r.communities.contains Bgp.noAdvertise = false)
    (hne : r.communities.contains Bgp.noExport = false) :
    ∃ pre, Bgp.preExport s r = some pre ∧ pre.network = r.network ∧
      pre.communities = r.communities ∧ pre.asPath = r.asPath ∧ pre.nextHop = .discard ∧
      pre.bgp.isSome = true ∧ pre.generated = r.generated := by
  obtain ⟨attrs, ha⟩ := Option.isSome_iff_exists.mp hb
  have hna' : attrs.communities.contains Bgp.noAdvertise = false := by
    simpa [Route.communities, ha] using hna
  have hne' : attrs.communities.contains Bgp.noExport = false := by
    simpa [Route.communities, ha] using hne
  refine ⟨{ r with
    nextHop := .discard, protocol := .bgp, nonRouting := false, nonForwarding := false
    admin := Bgp.adminCost s.remoteEnd.process .bgp, tag := unsetRouteTag
    metric := if attrs.receivedFrom = .self then r.metric else 0
    bgp := some { attrs with srcProtocol := some r.protocol,
                             originatorIp := s.localEnd.process.routerId, clusterList := #[] } },
    ?_, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · simp [Bgp.preExport, ha, hna', hne', hs, hmode, Bgp.allowAsPathOut,
      Bgp.preExport.reflectedClusterList]
    simp [guard, pure]
  all_goals simp [Route.communities, Route.asPath, ha]


/-! ## Prefix lists of the fabric -/

theorem bitlemma (x a m : UInt32) (h : (x ||| ~~~m) = ((a &&& ~~~~~~m) ||| ~~~m))
    (ha : (a &&& m) = a) : (x &&& m) = a := by
  rw [← ha]
  apply UInt32.toBitVec_inj.mp
  have h' := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at h' ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun v => v.getLsbD i) h'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, Bool.not_not] at this ⊢
  cases hm : m.toBitVec.getLsbD i <;> simp_all

theorem fabric_masked : ∀ q ∈ fabricBlocks, (q.addr.bits &&& netmask q.len) = q.addr.bits := by
  decide

/-- A prefix list of the fabric never permits a prefix outside the fabric. -/
theorem permits_external {l : RouteFilterList} (hl : l.lines.all lineInFabric = true)
    {p : Prefix} (hp : External p) : l.permits p = false := by
  unfold RouteFilterList.permits
  split
  · rename_i line hfind
    have hmem := Array.mem_of_find?_eq_some hfind
    have hmatch := Array.find?_some hfind
    simp only [Bool.and_eq_true] at hmatch
    have hline := (Array.all_eq_true'.mp hl) line hmem
    unfold lineInFabric at hline
    cases ha : line.action with
    | deny => rfl
    | permit =>
      simp only [ha, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hline
      obtain ⟨q, hq, hw, hlen⟩ := hline
      exfalso
      have hc : q.containsPrefix p = true := by
        unfold Prefix.containsPrefix Prefix.containsIp
        have h1 := hmatch.1
        have h2 := hmatch.2
        rw [hw] at h1
        unfold IpWildcard.containsIp IpWildcard.ofPrefix IpWildcard.make at h1
        simp only [beq_iff_eq] at h1
        unfold SubRange.contains at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨by rw [Fin.le_def]; omega, ?_⟩
        exact bitlemma _ _ _ h1 (fabric_masked q hq)
      rw [hp q hq] at hc
      cases hc
  · rfl

theorem fabricListB_spec {c : Configuration} {n : String} (h : fabricListB c n = true)
    {p : Prefix} (hp : External p) :
    ∃ l, c.routeFilterLists.find? n = some l ∧ l.permits p = false := by
  unfold fabricListB at h
  split at h
  · rename_i l hl; exact ⟨l, hl, permits_external h hp⟩
  · cases h


/-! ## Export and import with the abstract evaluator -/

theorem oracle_good {c : Configuration} {pres : List Community} {ctx : Context}
    (hc : ctx.config = c) (hu : ctx.useOutputAttributes = false) (hk : ctx.outputKind = .bgp)
    (hcomm : ∀ x ∈ tracked, ctx.original.communities.contains x = pres.contains x)
    (hp : External ctx.original.network) : Good c (oracle c pres) ctx where
  config := hc
  useOut := hu
  kind := hk
  mem := by
    intro x b h
    simp only [oracle] at h
    split at h
    · rename_i hx
      cases h
      exact hcomm x (List.contains_iff_mem.mp hx)
    · cases h
  pfx := by
    intro n b h
    simp only [oracle] at h
    split at h
    · rename_i hn
      cases h
      exact fabricListB_spec hn hp
    · cases h

theorem export_eq {c : Configuration} {s : Bgp.Session} {x0 pre : Route}
    (hpre : Bgp.preExport s x0 = some pre) {pol : RoutingPolicy}
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol) {o : Oracle}
    (hgood : Good c o (Bgp.policyContext c s .out x0)) {a : Bool} {ws : List Wr}
    (habs : absPolicy c o pol = some (a, ws)) :
    Bgp.exportRoute c s x0 =
      .ok (if a then some (Bgp.postExport s x0.nextHopIp? (applyWs x0.communities pre ws)) else none) := by
  unfold Bgp.exportRoute
  simp only [hpre, hpol]
  have := process_abs hgood pol pre a ws habs
  simp only [Bgp.policyContext] at this ⊢
  rw [this]
  cases a <;> rfl

/-- The route an import starts from. -/
def importBase (s : Bgp.Session) (x : Route) (attrs : BgpAttrs) (nh : Ip) : Route :=
  { x with
    admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp), nextHop := .ip nh
    protocol := if s.isEbgp then .bgp else .ibgp
    bgp := some { attrs with
      receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp)
      originMechanism := .learned
      receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }

theorem import_eq {c : Configuration} {s : Bgp.Session} {x : Route} {attrs : BgpAttrs}
    (hb : x.bgp = some attrs) (hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = false)
    {nh : Ip} (hnh : x.nextHopIp? = some nh) {pol : RoutingPolicy}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol) {o : Oracle}
    (hgood : Good c o (Bgp.policyContext c s .in x)) {a : Bool} {ws : List Wr}
    (habs : absPolicy c o pol = some (a, ws)) :
    Bgp.importRoute c s x =
      .ok (if a then some (applyWs x.communities (importBase s x attrs nh) ws) else none) := by
  unfold Bgp.importRoute
  simp only [hb, hloop, hnh, hpol, Bool.false_eq_true, ite_false]
  have := process_abs hgood pol (importBase s x attrs nh) a ws habs
  simp only [Bgp.policyContext] at this ⊢
  simp only [importBase] at this
  simp only [bind, Except.bind, pure, Except.pure]
  rw [this]
  cases a <;> rfl

theorem import_none {c : Configuration} {s : Bgp.Session} {x : Route} {attrs : BgpAttrs}
    (hb : x.bgp = some attrs) (hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = false)
    {nh : Ip} (hnh : x.nextHopIp? = some nh) (hpol : s.localEnd.af.importPolicy = none) :
    Bgp.importRoute c s x = .ok (some (importBase s x attrs nh)) := by
  unfold Bgp.importRoute
  simp only [hb, hloop, hnh, hpol, Option.bind_none, Bool.false_eq_true, ite_false]
  rfl


/-! ## Post-export -/

theorem tracked_standard : ∀ x ∈ tracked, x.isStandard = true ∧ x.isTransitive = true := by
  decide

theorem postExport_facts (s : Bgp.Session) (w : Route) (hs : s.isEbgp = true)
    (hsc : s.localEnd.af.capabilities.sendCommunity = true)
    (hb : w.bgp.isSome = true) (hnh : w.nextHop = .discard) (nh : Option Ip) :
    ∃ attrs, (Bgp.postExport s nh w).bgp = some attrs ∧
      attrs.asPath = #[AsSet.single s.localAs] ++ w.asPath ∧
      (Bgp.postExport s nh w).nextHopIp? = some s.localIp ∧
      (Bgp.postExport s nh w).network = w.network ∧
      (Bgp.postExport s nh w).generated = w.generated ∧
      (∀ x ∈ tracked, (Bgp.postExport s nh w).communities.contains x = w.communities.contains x) := by
  obtain ⟨wa, hwa⟩ := Option.isSome_iff_exists.mp hb
  refine ⟨_, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · simp [Bgp.postExport, hs, hwa, Route.asPath]
  · simp [Bgp.postExport, Route.nextHopIp?, hnh, hs]
  · intro x hx
    have ⟨hstd, htr⟩ := tracked_standard x hx
    simp only [Bgp.postExport, hsc, hs, Route.communities, hwa, Option.map_some, Option.getD_some,
      Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    split
    · simp [CommunitySet.contains, Bgp.dropNonTransitive, CommunitySet.filter, Array.contains_iff_mem,
        hstd, htr]
    · simp [CommunitySet.contains, Bgp.dropNonTransitive, CommunitySet.filter, Array.contains_iff_mem,
        hstd, htr]


/-! ## One link -/

theorem sameClass_spec {a b : List Community} (h : sameClass a b = true) :
    ∀ x ∈ tracked, a.contains x = b.contains x := by
  intro x hx
  have := (List.all_eq_true.mp h) x hx
  simpa using this

theorem asAllowed_succ {t a : Nat} (h : asAllowed (t + 1) a = true) : asAllowed t a = true := by
  unfold asAllowed at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  rcases h with (h | ⟨h1, h2⟩) | ⟨h1, _⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨by omega, h2⟩)
  · omega

theorem containsAs_false {path : AsPath} {a : Nat} {t : Nat}
    (hpath : ∀ seg ∈ path, ∀ b ∈ seg.asns, asAllowed t b = true) (ha : asAllowed t a = false) :
    Bgp.AsPath.containsAs path a = false := by
  unfold Bgp.AsPath.containsAs Bgp.AsSet.contains
  rw [Bool.eq_false_iff]
  intro h
  simp only [Array.any_eq_true, Array.contains_iff_mem] at h
  obtain ⟨j, hj, hmem⟩ := h
  have := hpath _ (Array.getElem_mem hj) a hmem
  rw [ha] at this; cases this

theorem containsAs_prepend (b a : Nat) (path : AsPath) :
    Bgp.AsPath.containsAs (#[AsSet.single b] ++ path) a = (b == a || Bgp.AsPath.containsAs path a) := by
  unfold Bgp.AsPath.containsAs Bgp.AsSet.contains
  rw [Array.any_append]
  simp [AsSet.single, Array.contains_iff_mem]
  by_cases h : a = b
  · subst h; simp
  · have : (b == a) = false := by simp; exact fun h2 => h h2.symm
    simp [h, this]

theorem cls_import {S : List Nat} {t : Nat} (s : Bgp.Session) {e : Route} {attrsE : BgpAttrs}
    (hbE : e.bgp = some attrsE) (nh : Ip) (ws2 : List Wr) (presE : List Community)
    (hcE : ∀ x ∈ tracked, e.communities.contains x = presE.contains x)
    (hF : sameClass (after presE ws2) (classOf S (t != 2)) = true)
    (hpath : ∀ seg ∈ attrsE.asPath, ∀ a ∈ seg.asns, asAllowed t a = true)
    (hg : e.generated = false) :
    Cls S t (applyWs e.communities (importBase s e attrsE nh) ws2) where
  bgp := by rw [applyWs_bgp_isSome]; rfl
  gen := by rw [applyWs_generated]; exact hg
  comms := by
    intro x hx
    rw [after_contains e.communities (importBase s e attrsE nh) rfl presE hcE ?_ ws2 x hx]
    · exact sameClass_spec hF x hx
    · intro y hy
      rw [← hcE y hy]
      simp [importBase, Route.communities, hbE]
  path := by
    rw [applyWs_asPath]
    simpa [importBase, Route.asPath] using hpath

/-- **What crosses a link.** For a route of the sender's class, the export succeeds; if the
abstract evaluator rejects the route over the link, no route arrives; if it accepts it, the
route arrives with the receiver's class, its network, and the sender's address as next hop. -/
theorem link_compute {N : Network} {S : List Nat} (hS : S ∈ allS) {p : Prefix} (hp : External p)
    {i : Nat} {r : Router} (hr : N.routers[i]? = some r) {l : BgpLink}
    (hlc : linkCheck N S i l = true) {k : Router} (hk : N.routers[l.sender]? = some k)
    (hfk : Policy.useOutputAttributesFor k.config = false)
    (hfr : Policy.useOutputAttributesFor r.config = false)
    {x0 : Route} (hx0p : x0.network = p) (hx0 : Cls S (tierOf N l.sender) x0) :
    ∃ a pres, linkOutcome N S i l = some (a, pres) ∧
      ∃ o1, Bgp.exportRoute k.config l.session.reverse x0 = .ok o1 ∧
      (a = false → ∀ e, o1 = some e → Bgp.importRoute r.config l.session e ≠ .ok none →
        ∀ y, Bgp.importRoute r.config l.session e ≠ .ok (some y)) ∧
      (a = true → ∃ e y, o1 = some e ∧ Bgp.importRoute r.config l.session e = .ok (some y) ∧
        y.network = p ∧ Cls S (tierOf N i) y ∧ y.nextHop = .ip l.session.reverse.localIp ∧
        tierOf N l.sender = tierOf N i + 1 ∧ resolvesB r l.session.reverse.localIp = true) := by
  have hlc' := hlc
  unfold linkCheck at hlc'
  simp only [hr, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hlc'
  obtain ⟨⟨⟨⟨⟨⟨hebgp, hadd⟩, hadv⟩, hmode⟩, hsc⟩, hgen⟩, hout⟩ := hlc'
  have hebgp' : l.session.reverse.isEbgp = true := hebgp
  have hmarks := class_marks S hS (tierOf N l.sender != 2)
  have hna : x0.communities.contains Bgp.noAdvertise = false := by
    rw [hx0.comms _ tracked_marks.2]; exact hmarks.2
  have hne : x0.communities.contains Bgp.noExport = false := by
    rw [hx0.comms _ tracked_marks.1]; exact hmarks.1
  obtain ⟨pre, hpre, hpn, hpc, hpa, hpnh, hpb, hpg⟩ :=
    preExport_eq l.session.reverse x0 hebgp' hmode hx0.bgp hna hne
  -- The export policy.
  cases hpol : k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy with
  | none =>
    exfalso
    have : linkOutcome N S i l = none := by simp [linkOutcome, hk, hr, hpol]
    rw [this] at hout; cases hout
  | some pol =>
  have hgood1 : Good k.config (oracle k.config (classOf S (tierOf N l.sender != 2)))
      (Bgp.policyContext k.config l.session.reverse .out x0) :=
    oracle_good rfl hfk rfl hx0.comms (by simp [Bgp.policyContext, hx0p, hp])
  cases habs1 : absPolicy k.config (oracle k.config (classOf S (tierOf N l.sender != 2))) pol with
  | none =>
    exfalso
    have : linkOutcome N S i l = none := by simp [linkOutcome, hk, hr, hpol, habs1]
    rw [this] at hout; cases hout
  | some q1 =>
  obtain ⟨a1, ws1⟩ := q1
  have hexp := export_eq hpre hpol hgood1 habs1
  cases a1 with
  | false =>
    have hout' : linkOutcome N S i l = some (false, []) := by
      simp [linkOutcome, hk, hr, hpol, habs1]
    refine ⟨false, [], hout', none, by simpa using hexp, ?_, (by intro h; cases h)⟩
    intro _ e he; cases he
  | true =>
  -- After the export policy and post-export.
  have hwb : (applyWs x0.communities pre ws1).bgp.isSome = true := by
    rw [applyWs_bgp_isSome]; exact hpb
  have hwnh : (applyWs x0.communities pre ws1).nextHop = .discard := by
    rw [applyWs_nextHop]; exact hpnh
  have hwc := after_contains x0.communities pre hpb (classOf S (tierOf N l.sender != 2))
    hx0.comms (by rw [hpc]; exact hx0.comms) ws1
  obtain ⟨attrsE, hbE, hasp, hnhE, hnE, hgE, hcE⟩ :=
    postExport_facts l.session.reverse (applyWs x0.communities pre ws1) hebgp' hsc hwb hwnh x0.nextHopIp?
  simp only [ite_true] at hexp
  generalize he : Bgp.postExport l.session.reverse x0.nextHopIp? (applyWs x0.communities pre ws1) = e at *
  have hcE' : ∀ x ∈ tracked, e.communities.contains x =
      (after (classOf S (tierOf N l.sender != 2)) ws1).contains x := fun x hx => by
    rw [hcE x hx, hwc x hx]
  have hen : e.network = p := by rw [hnE, applyWs_network, hpn, hx0p]
  have heg : e.generated = false := by rw [hgE, applyWs_generated, hpg, hx0.gen]
  have hwa : (applyWs x0.communities pre ws1).asPath = x0.asPath := by
    rw [applyWs_asPath, hpa]
  -- What the accepted branch of the check gives.
  have hacc : ∀ pres, linkOutcome N S i l = some (true, pres) →
      tierOf N l.sender = tierOf N i + 1 ∧ sameClass pres (classOf S (tierOf N i != 2)) = true ∧
      resolvesB r l.session.reverse.localIp = true ∧
      (∀ seg ∈ attrsE.asPath, ∀ a ∈ seg.asns, asAllowed (tierOf N i) a = true) ∧
      Bgp.AsPath.containsAs attrsE.asPath l.session.localAs = false := by
    intro pres hpres
    rw [hpres] at hout
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq] at hout
    obtain ⟨⟨⟨⟨⟨htier, hsame⟩, hres⟩, has1⟩, has2⟩, has3⟩ := hout
    refine ⟨htier, hsame, hres, ?_, ?_⟩
    · intro seg hseg a ha
      rw [hasp, hwa] at hseg
      rcases Array.mem_append.mp hseg with hseg | hseg
      · simp only [Array.mem_singleton] at hseg
        subst hseg
        simp only [AsSet.single, List.mem_toArray, List.mem_singleton] at ha
        subst ha; exact has1
      · exact asAllowed_succ (htier ▸ hx0.path seg hseg a ha)
    · rw [hasp, hwa, containsAs_prepend]
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨fun h => has3 h.symm, containsAs_false hx0.path has2⟩
  have hgood2 : ∀ pres2, (∀ x ∈ tracked, e.communities.contains x = pres2.contains x) →
      Good r.config (oracle r.config pres2) (Bgp.policyContext r.config l.session .in e) :=
    fun pres2 h => oracle_good rfl hfr rfl h (by simp [Bgp.policyContext, hen, hp])
  cases himp : l.session.localEnd.af.importPolicy with
  | none =>
    have hout' : linkOutcome N S i l = some (true, after (classOf S (tierOf N l.sender != 2)) ws1) := by
      simp [linkOutcome, hk, hr, hpol, habs1, himp]
    obtain ⟨htier, hsame, hres, hpath, hloop⟩ := hacc _ hout'
    have himport := import_none (c := r.config) hbE hloop hnhE himp
    refine ⟨true, _, hout', some e, hexp, ⟨(by intro h; cases h), fun _ => ⟨e, _, rfl, himport, ?_, ?_, ?_, htier, hres⟩⟩⟩
    · simp [importBase, hen]
    · exact cls_import l.session hbE _ [] _ hcE' hsame hpath heg
    · rfl
  | some name =>
  cases hpol2 : r.config.routingPolicies.find? name with
  | none =>
    exfalso
    have : linkOutcome N S i l = none := by simp [linkOutcome, hk, hr, hpol, habs1, himp, hpol2]
    rw [this] at hout; cases hout
  | some pol2 =>
  have hpol2' : l.session.localEnd.af.importPolicy.bind r.config.routingPolicies.find? = some pol2 := by
    simp [himp, hpol2]
  cases habs2 : absPolicy r.config (oracle r.config (after (classOf S (tierOf N l.sender != 2)) ws1)) pol2 with
  | none =>
    exfalso
    have : linkOutcome N S i l = none := by simp [linkOutcome, hk, hr, hpol, habs1, himp, hpol2, habs2]
    rw [this] at hout; cases hout
  | some q2 =>
  obtain ⟨a2, ws2⟩ := q2
  have hout' : linkOutcome N S i l =
      some (a2, after (after (classOf S (tierOf N l.sender != 2)) ws1) ws2) := by
    simp [linkOutcome, hk, hr, hpol, habs1, himp, hpol2, habs2]
  cases a2 with
  | false =>
    refine ⟨false, _, hout', some e, hexp, ?_, (by intro h; cases h)⟩
    intro _ e' he' hne
    cases he'
    exfalso
    apply hne
    cases hloop : Bgp.AsPath.containsAs attrsE.asPath l.session.localAs with
    | true =>
      unfold Bgp.importRoute
      simp [hbE, hloop, pure, Except.pure]
    | false =>
      have := import_eq hbE hloop hnhE hpol2' (hgood2 _ hcE') habs2
      simpa using this
  | true =>
    obtain ⟨htier, hsame, hres, hpath, hloop⟩ := hacc _ hout'
    have himport := import_eq hbE hloop hnhE hpol2' (hgood2 _ hcE') habs2
    simp only [ite_true] at himport
    refine ⟨true, _, hout', some e, hexp, ⟨(by intro h; cases h), fun _ => ⟨e, _, rfl, himport, ?_, ?_, ?_, htier, hres⟩⟩⟩
    · rw [applyWs_network]; simp [importBase, hen]
    · exact cls_import l.session hbE _ ws2 _ hcE' hsame hpath heg
    · rw [applyWs_nextHop]; rfl


/-! ## The WAN -/

theorem wan_class : ∀ S ∈ allS, ∀ x ∈ tracked,
    (wanClass S).contains x = ((List.range 8).any fun t => x == tenantTag (t + 1) && S.contains (t + 1)) := by
  decide

theorem tracked_cases (x : Community) (hx : x ∈ tracked) :
    x = downTag ∨ x = externalTag ∨ x = Bgp.noExport ∨ x = Bgp.noAdvertise ∨
      ∃ t, t < 8 ∧ x = tenantTag (t + 1) := by
  simp only [tracked, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hx
  rcases hx with (h | h | h | h | h) | ⟨t, ht, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · cases h
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)))

theorem wan_marks : ∀ S ∈ allS, (wanClass S).contains downTag = false ∧
    (wanClass S).contains externalTag = false ∧ (wanClass S).contains Bgp.noExport = false ∧
    (wanClass S).contains Bgp.noAdvertise = false ∧
    ∀ t < 8, (wanClass S).contains (tenantTag (t + 1)) = S.contains (t + 1) := by
  decide

/-- An announcement in order has the tracked communities of `wanClass S`. -/
theorem inOrder_comms {S : List Nat} (hS : S ∈ allS) {r : Route} (h : InOrder S r) :
    ∀ x ∈ tracked, r.communities.contains x = (wanClass S).contains x := by
  obtain ⟨hten, hdown, hext, hne, hna, _⟩ := h
  obtain ⟨m1, m2, m3, m4, m5⟩ := wan_marks S hS
  intro x hx
  rcases tracked_cases x hx with rfl | rfl | rfl | rfl | ⟨t, ht, rfl⟩
  · rw [m1]; exact hdown
  · rw [m2]; exact hext
  · rw [m3]; exact hne
  · rw [m4]; exact hna
  · rw [m5 t ht]
    have := hten (t + 1) (by omega) (by omega)
    unfold communitiesOf at this
    have hc : communitiesOf r = r.communities := rfl
    cases h1 : r.communities.contains (tenantTag (t + 1)) <;>
      cases h2 : S.contains (t + 1) <;> simp_all [communitiesOf, Route.communities]

/-- **What a core takes from the WAN.** -/
theorem wan_compute {S : List Nat} (hS : S ∈ allS) {p : Prefix} (hp : External p) {r : Router}
    (hfr : Policy.useOutputAttributesFor r.config = false) {e : Ip × Bgp.Session}
    (hw : wanCheck S r e = true) {peer : Ip} {asPath : AsPath} {cs : CommunitySet} {med : Nat}
    {origin : OriginType} (hin : InOrder S (announcement peer p asPath cs med origin)) :
    ∃ y, Bgp.importRoute r.config e.2 (announcement peer p asPath cs med origin) = .ok (some y) ∧
      y.network = p ∧ Cls S 2 y ∧ y.nextHop = .ip peer ∧
      (∀ y', Bgp.importRoute r.config e.2 (announcement peer p asPath cs med origin) = .ok (some y') →
        y' = y) := by
  unfold wanCheck at hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hw
  obtain ⟨⟨hres, has⟩, hpol⟩ := hw
  have hpath : ∀ seg ∈ asPath, ∀ a ∈ seg.asns, a < 4200000000 := hin.2.2.2.2.2
  have hloop : Bgp.AsPath.containsAs asPath e.2.localAs = false := by
    refine containsAs_false (t := 2) (fun seg hseg a ha => ?_) ?_
    · have := hpath seg hseg a ha; simp [asAllowed, this]
    · simp only [asAllowed, isCoreAs, isAggrAs]; simp; omega
  have hcomms := inOrder_comms hS hin
  split at hpol
  · rename_i pol hpol'
    split at hpol
    · rename_i ws habs
      have hgood : Good r.config (oracle r.config (wanClass S))
          (Bgp.policyContext r.config e.2 .in (announcement peer p asPath cs med origin)) :=
        oracle_good rfl hfr rfl hcomms (by simpa [Bgp.policyContext, announcement] using hp)
      have himp := import_eq (x := announcement peer p asPath cs med origin) rfl hloop rfl hpol' hgood habs
      simp only [ite_true] at himp
      refine ⟨_, himp, ?_, ?_, ?_, fun y' h => by rw [himp] at h; cases h; rfl⟩
      · rw [applyWs_network]; rfl
      · refine cls_import e.2 rfl peer ws (wanClass S) hcomms hpol ?_ rfl
        intro seg hseg a ha
        have := hpath seg hseg a ha
        simp [asAllowed, this]
      · rw [applyWs_nextHop]; rfl
    · cases hpol
  · cases hpol

end FatTreeProof
