import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Pfx

/-!
# What a session does to a route for `p`

From the checks (`safeB`), for a route for the external prefix `p` that satisfies `RouteOK` at
its router: what a neighbor makes of it (`link_safe`), and that an open link delivers it
(`link_live`).
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

/-- AS numbers on the path of a route for `p` at tier `t`: from the WAN (below 4200000000),
and at aggregation routers also the core's (at least 4200100000). -/
def AsOK (t : Nat) (path : AsPath) : Prop :=
  ∀ s ∈ path, ∀ a ∈ s.asns, (t = 2 → a < 4200000000) ∧ (t = 1 → a < 4200000000 ∨ 4200100000 ≤ a)

/-- A route for `p` as router `i` may hold it. -/
def RouteOK (N : Network) (S : List Nat) (i : Fin N.size) (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧ KBits r (bitsFor (tierOf N i) S) ∧
    AsOK (tierOf N i) r.asPath

theorem runPol_spec {c : Configuration} {name : Option String} {bits : List Community}
    {acc : Bool} {b : List Community} (h : runPol c name bits = some (acc, b)) :
    ∃ n pol r e, name = some n ∧ c.routingPolicies.find? n = some pol ∧
      mCall ⟨c, bits, false⟩ policyFuel pol = some (r, e) ∧ acc = r.value ∧
      b = applyBits e bits := by
  unfold runPol at h
  cases hn : name with
  | none => simp [hn] at h
  | some n =>
    cases hp : c.routingPolicies.find? n with
    | none => simp [hn, hp] at h
    | some pol =>
      cases hm : mCall ⟨c, bits, false⟩ policyFuel pol with
      | none => simp [hn, hp, hm] at h
      | some re =>
        obtain ⟨r, e⟩ := re
        simp [hn, hp, hm] at h
        exact ⟨n, pol, r, e, rfl, hp, hm, h.1.symm, h.2.symm⟩

theorem shape_of_safe {N : Network} (h : safeB N = true) {S : List Nat} (hS : S ∈ tenantSets)
    (v : Fin N.size) :
    shapeB N v = true ∧ (∀ l ∈ N.routers[v].bgpLinks, linkSafeB N S v l = true) ∧
      (tierOf N v = 2 → wanRun N.routers[v] S = true) := by
  simp only [safeB, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h S hS v
  exact ⟨h1, h2, fun ht => h3.resolve_left (by simpa using ht)⟩

theorem pfx_of_shape {N : Network} {v : Fin N.size} (h : shapeB N v = true) {p : Prefix}
    (hp : External p) : ∀ name l, N.routers[v].config.routeFilterLists.find? name = some l →
      l.permits p = false := by
  intro name l hl
  simp only [shapeB, Bool.and_eq_true, Array.all_eq_true'] at h
  apply permits_external hp
  have hmem : (name, l) ∈ N.routers[v].config.routeFilterLists := by
    simp only [NameMap.find?, Option.map_eq_some_iff] at hl
    obtain ⟨⟨n, l'⟩, hf, rfl⟩ := hl
    have := Array.find?_some hf
    simp only [beq_iff_eq] at this
    subst this
    exact Array.mem_of_find?_eq_some hf
  exact Array.all_eq_true'.mpr (h.2 _ hmem)

theorem cisco_of_shape {N : Network} {v : Fin N.size} (h : shapeB N v = true) :
    CiscoFormat N.routers[v].config := by
  simp only [shapeB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hc⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact hc

theorem linkRun_spec {N : Network} {v : Fin N.size} {l : BgpLink} {bits : List Community}
    {res : Option (List Community)} (h : linkRun N v l bits = some res) :
    ∃ k, N.routers[l.sender]? = some k ∧ sessionOkB l.session.reverse = true ∧ ∃ acc b1,
      runPol k.config (some l.session.reverse.localEnd.af.exportPolicy) bits = some (acc, b1) ∧
      (acc = false → res = none) ∧
      (acc = true → ∃ acc2 b2,
        runPol N.routers[v.val].config l.session.localEnd.af.importPolicy b1 = some (acc2, b2) ∧
        (acc2 = false → res = none) ∧ (acc2 = true → res = some b2)) := by
  unfold linkRun at h
  cases hk : N.routers[l.sender]? with
  | none => simp [hk] at h
  | some k =>
    simp only [hk, Option.bind_eq_bind, Option.bind_some] at h
    refine ⟨k, rfl, ?_⟩
    by_cases hs : sessionOkB l.session.reverse = true
    · refine ⟨hs, ?_⟩
      simp only [hs, Bool.not_true, Bool.false_eq_true, if_false] at h
      cases h1 : runPol k.config (some l.session.reverse.localEnd.af.exportPolicy) bits with
      | none => simp [h1] at h
      | some ab =>
        obtain ⟨acc, b1⟩ := ab
        refine ⟨acc, b1, rfl, ?_, ?_⟩
        · intro ha; subst ha; simp [h1] at h; exact h.symm
        · intro ha; subst ha
          simp only [h1, Option.bind_some, Bool.not_true, Bool.false_eq_true, if_false] at h
          cases h2 : runPol N.routers[v.val].config l.session.localEnd.af.importPolicy b1 with
          | none => simp [h2] at h
          | some ab2 =>
            obtain ⟨acc2, b2⟩ := ab2
            refine ⟨acc2, b2, rfl, ?_, ?_⟩
            · intro ha2; subst ha2; simp [h2] at h; exact h.symm
            · intro ha2; subst ha2; simp [h2] at h; exact h.symm
    · simp [hs] at h

theorem exportRoute_none {c : Configuration} {s : Bgp.Session} {r : Route}
    (h : Bgp.preExport s r = none) : Bgp.exportRoute c s r = .ok none := by
  unfold Bgp.exportRoute; simp [h]; rfl

/-- What export through the model gives. -/
theorem export_facts {c : Configuration} {s : Bgp.Session} (hs : sessionOkB s = true)
    (hcf : CiscoFormat c) {z x : Route} {bits : List Community} (hzb : z.isBgpRoute = true)
    (hzk : KBits z bits) (hpfx : ∀ name l, c.routeFilterLists.find? name = some l →
      l.permits z.network = false)
    {acc : Bool} {b1 : List Community}
    (hrun : runPol c (some s.localEnd.af.exportPolicy) bits = some (acc, b1))
    (hx : Bgp.exportRoute c s z = .ok (some x)) :
    acc = true ∧ x.network = z.network ∧ x.nextHop = .ip s.localIp ∧ x.nonRouting = false ∧
      x.generated = z.generated ∧ x.bgp.isSome ∧ x.asPath = #[AsSet.single s.localAs] ++ z.asPath ∧
      KBits x b1 := by
  simp only [sessionOkB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨⟨heb, hsc⟩, hmode⟩, hadd⟩, _⟩ := hs
  obtain ⟨n, pol, r, e, hn, hpol, hm, hacc, hb1⟩ := runPol_spec hrun
  cases hn
  obtain ⟨attrs, hattrs⟩ : ∃ a, z.bgp = some a := by
    simp only [Route.isBgpRoute, Bool.and_eq_true, Option.isSome_iff_exists] at hzb
    exact hzb.1
  cases hpre : Bgp.preExport s z with
  | none => rw [exportRoute_none hpre] at hx; cases hx
  | some pre =>
    obtain ⟨hpn, hpg, hpnh, _, hpnr, b, hpb, hbc, hba⟩ := preExport_spec hattrs hpre
    have hA : Agree ⟨c, bits, false⟩ (Bgp.policyContext c s .out z) :=
      agree_policyContext rfl hcf hzk hpfx
    rw [exportRoute_model hpre hpol hA hm] at hx
    cases hv : r.value
    · rw [hv] at hx; cases hx
    · rw [hv] at hx
      simp only [if_true, Except.ok.injEq, Option.some.injEq] at hx
      subst hx
      have hzc : z.communities = attrs.communities := by simp [Route.communities, hattrs]
      have hkb : KBits (e.apply z.communities pre) (applyBits e bits) :=
        kbits_apply (fun c hc => hzk c hc) e hpb (by rw [hbc, hzc])
      obtain ⟨b', hb'⟩ : ∃ b', (e.apply z.communities pre).bgp = some b' ∧
          b'.asPath = b.asPath := by
        cases hbe : (e.apply z.communities pre).bgp with
        | none => simp [EffD.apply, hpb] at hbe
        | some b' =>
          refine ⟨b', rfl, ?_⟩
          simp [EffD.apply, hpb] at hbe
          rw [← hbe]
      have hnh : (e.apply z.communities pre).nextHop = .discard := by
        simp [EffD.apply, hpnh]
      obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := postExport_spec z.nextHopIp? hb'.1 hnh heb hsc hkb
      refine ⟨hacc.trans hv, ?_, h2, ?_, ?_, h5, ?_, ?_⟩
      · rw [h1]; simp [EffD.apply, hpn]
      · rw [h3]; simp [EffD.apply, hpnr]
      · rw [show (Bgp.postExport s z.nextHopIp? (e.apply z.communities pre)).generated =
          (e.apply z.communities pre).generated from rfl]
        simp [EffD.apply, hpg]
      · rw [h6, hb'.2, hba]; simp [Route.asPath, hattrs]
      · rw [hb1]; exact h7

/-- What import through the model gives. -/
theorem import_facts {c : Configuration} {s : Bgp.Session} (hcf : CiscoFormat c) {x y : Route}
    {bits : List Community} (hxk : KBits x bits) {a : BgpAttrs} (hxa : x.bgp = some a) {nh : Ip}
    (hxnh : x.nextHop = .ip nh)
    (hpfx : ∀ name l, c.routeFilterLists.find? name = some l → l.permits x.network = false)
    {acc : Bool} {b2 : List Community}
    (hrun : runPol c s.localEnd.af.importPolicy bits = some (acc, b2))
    (hy : Bgp.importRoute c s x = .ok (some y)) :
    acc = true ∧ y.network = x.network ∧ y.nextHop = .ip nh ∧ y.nonRouting = x.nonRouting ∧
      y.generated = x.generated ∧ y.bgp.isSome ∧ y.asPath = x.asPath ∧ KBits y b2 ∧
      Bgp.AsPath.containsAs a.asPath s.localAs = false := by
  obtain ⟨n, pol, r, e, hn, hpol, hm, hacc, hb2⟩ := runPol_spec hrun
  cases hloop : Bgp.AsPath.containsAs a.asPath s.localAs
  · have hnhip : x.nextHopIp? = some nh := by simp [Route.nextHopIp?, hxnh]
    have hA : Agree ⟨c, bits, false⟩ (Bgp.policyContext c s .in x) :=
      agree_policyContext rfl hcf hxk hpfx
    have hpol' : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol := by
      rw [hn]; exact hpol
    rw [importRoute_model hxa hloop hnhip hpol' hA hm] at hy
    cases hv : r.value
    · rw [hv] at hy; cases hy
    · rw [hv] at hy
      simp only [if_true, Except.ok.injEq, Option.some.injEq] at hy
      subst hy
      obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := importBase_spec s x a nh e x.communities
      have hxc : x.communities = a.communities := by simp [Route.communities, hxa]
      refine ⟨hacc.trans hv, h1, h2, h3, h7, h5, ?_, ?_, rfl⟩
      · rw [h6]; simp [Route.asPath, hxa]
      · rw [hb2]
        exact kbits_apply (fun c hc => hxk c hc) e (o := importBase s x a nh)
          (b := { a with receivedFrom := .ip s.remoteIp,
                         srcProtocol := some (if s.isEbgp then .bgp else .ibgp),
                         originMechanism := .learned
                         receivedFromRouteReflectorClient :=
                           !s.isEbgp && s.localEnd.af.routeReflectorClient }) rfl
          (by rw [hxc])
  · rw [importRoute_loop hxa hloop] at hy; cases hy

theorem kbits_of_same {r : Route} {a b : List Community} (h : KBits r a)
    (hs : sameBits a b = true) : KBits r b := by
  intro c hc
  simp only [sameBits, List.all_eq_true, beq_iff_eq] at hs
  rw [h c hc, hs c hc]

theorem isBgp_parts {r : Route} (h : r.isBgpRoute = true) : r.bgp.isSome = true ∧ r.generated = false := by
  simpa [Route.isBgpRoute] using h

theorem router_of_sender {N : Network} {l : BgpLink} {u : Fin N.size} (hu : l.sender = u.val)
    {k : Router} (hk : N.routers[l.sender]? = some k) : k = N.routers[u] := by
  rw [hu] at hk
  simp only [Fin.getElem_fin] at hk ⊢
  rw [Array.getElem?_eq_getElem u.isLt] at hk
  exact (Option.some.inj hk).symm

theorem link_safe {N : Network} (hsafe : safeB N = true) {S : List Nat} (hS : S ∈ tenantSets)
    {p : Prefix} (hp : External p) {v : Fin N.size} {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) {u : Fin N.size} (hu : l.sender = u.val) {z x y : Route}
    (hz : z.network = p) (hzok : RouteOK N S u z)
    (hx : Bgp.exportRoute N.routers[u].config l.session.reverse z = .ok (some x))
    (hy : Bgp.importRoute N.routers[v].config l.session x = .ok (some y)) :
    RouteOK N S v y ∧ y.network = p := by
  obtain ⟨hshv, hlinks, _⟩ := shape_of_safe hsafe hS v
  obtain ⟨hshu, _, _⟩ := shape_of_safe hsafe hS u
  have hls := hlinks l hl
  unfold linkSafeB at hls
  have hsf : senderFin N l = some u := by
    simp only [senderFin, hu, u.isLt, dite_true]
  rw [hsf] at hls
  dsimp only at hls
  obtain ⟨hzb, hznr, hzk, hzas⟩ := hzok
  cases hrun : linkRun N v l (bitsFor (tierOf N u) S) with
  | none => rw [hrun] at hls; cases hls
  | some res =>
    obtain ⟨k, hk, hs, acc, b1, hr1, hrej, hacc⟩ := linkRun_spec hrun
    have hku := router_of_sender hu hk
    subst hku
    have hpu := pfx_of_shape hshu hp
    rw [← hz] at hpu
    obtain ⟨hacc1, hxn, hxnh, hxnr, hxg, hxb, hxas, hxk⟩ :=
      export_facts hs (cisco_of_shape hshu) hzb hzk hpu hr1 hx
    obtain ⟨acc2, b2, hr2, hrej2, hres⟩ := hacc hacc1
    obtain ⟨a, hxa⟩ := Option.isSome_iff_exists.mp hxb
    have hpv := pfx_of_shape hshv hp
    rw [← hz, ← hxn] at hpv
    obtain ⟨hacc2, hyn, _, hynr, hyg, hyb, hyas, hyk, _⟩ :=
      import_facts (cisco_of_shape hshv) hxk hxa hxnh hpv hr2 hy
    rw [hrun, hres hacc2] at hls
    dsimp only at hls
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hls
    obtain ⟨hsame, has⟩ := hls
    refine ⟨⟨?_, ?_, kbits_of_same hyk hsame, ?_⟩, by rw [hyn, hxn, hz]⟩
    · simp only [Route.isBgpRoute, hyb, hyg, hxg, (isBgp_parts hzb).2, Bool.not_false,
        Bool.and_self]
    · rw [hynr, hxnr]
    · rw [hyas, hxas]
      intro seg hseg asn hasn
      simp only [Array.mem_append, Array.mem_singleton] at hseg
      rcases hseg with rfl | hseg
      · simp only [AsSet.single, Array.mem_singleton] at hasn
        subst hasn
        rcases has with ⟨⟨⟨⟨_, hv1⟩, hge⟩, _⟩, _⟩ | ⟨⟨⟨⟨_, hv0⟩, _⟩, _⟩, _⟩
        · rw [hv1]
          refine ⟨fun h => absurd h (by decide), fun _ => Or.inr ?_⟩
          exact hge
        · rw [hv0]
          exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · have := hzas seg hseg asn hasn
        rcases has with ⟨⟨⟨⟨hu2, hv1⟩, _⟩, _⟩, _⟩ | ⟨⟨⟨⟨_, hv0⟩, _⟩, _⟩, _⟩
        · rw [hv1]
          exact ⟨fun h => absurd h (by decide), fun _ => Or.inl (this.1 hu2)⟩
        · rw [hv0]
          exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

theorem tenantSets_tags : ∀ S ∈ tenantSets, (∀ t ∈ List.range 8,
    (S.map tenantTag).contains (tenantTag (t + 1)) = S.contains (t + 1)) ∧
    (S.map tenantTag).contains Bgp.noExport = false ∧
    (S.map tenantTag).contains Bgp.noAdvertise = false ∧
    (S.map tenantTag).contains downTag = false ∧ (S.map tenantTag).contains externalTag = false := by
  decide

theorem kbits_inOrder {S : List Nat} (hS : S ∈ tenantSets) {r : Route} (h : InOrder S r) :
    KBits r (S.map tenantTag) := by
  obtain ⟨hten, hd, he, hne, hna, _⟩ := h
  obtain ⟨htt, h1, h2, h3, h4⟩ := tenantSets_tags S hS
  intro c hc
  simp only [kSet, List.mem_cons, List.mem_map, List.mem_range, Function.comp] at hc
  show (communitiesOf r).contains c = _
  rcases hc with rfl | rfl | rfl | rfl | ⟨t, ht, rfl⟩
  · rw [hne, h1]
  · rw [hna, h2]
  · rw [hd, h3]
  · rw [he, h4]
  · rw [htt t (List.mem_range.mpr ht)]
    apply Bool.eq_iff_iff.mpr
    rw [hten (t + 1) (by omega) (by omega), List.contains_iff_mem]

theorem tier_of_external {N : Network} {v : Fin N.size} (h : shapeB N v = true)
    {e : Ip × Bgp.Session} (he : e ∈ N.routers[v].externalPeers) : tierOf N v = 2 := by
  simp only [shapeB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨_, hext⟩, _⟩, _⟩ := h
  rcases hext with h2 | hemp
  · exact h2
  · rw [hemp] at he; simp at he

/-- What a router makes of an announcement for `p` from the WAN. -/
theorem wan_safe {N : Network} (hsafe : safeB N = true) {S : List Nat} (hS : S ∈ tenantSets)
    {p : Prefix} (hp : External p) {v : Fin N.size} {ip : Ip} {ann : Route}
    (hann : ∃ network asPath communities med origin,
      ann = announcement ip network asPath communities med origin)
    (hord : ann.network = p → InOrder S ann) {e : Ip × Bgp.Session}
    (he : N.routers[v].externalPeers.find? (·.1 == ip) = some e) {y : Route}
    (hy : Bgp.importRoute N.routers[v].config e.2 ann = .ok (some y)) (hyn : y.network = p) :
    RouteOK N S v y := by
  obtain ⟨hshv, _, hwan⟩ := shape_of_safe hsafe hS v
  have hem := Array.mem_of_find?_eq_some he
  have hv2 := tier_of_external hshv hem
  have hw := hwan hv2
  simp only [wanRun, Array.all_eq_true'] at hw
  have hw := hw e hem
  obtain ⟨network, asPath, communities, med, origin, rfl⟩ := hann
  have hpn : network = p := hyn ▸ (Reasoning.importRoute_network hy).1.symm
  have hord' := hord hpn
  have hk := kbits_inOrder hS hord'
  have hpv := pfx_of_shape hshv hp
  rw [← hpn] at hpv
  cases hrun : runPol N.routers[v].config e.2.localEnd.af.importPolicy (S.map tenantTag) with
  | none => rw [hrun] at hw; cases hw
  | some ab =>
    obtain ⟨acc, b⟩ := ab
    rw [hrun] at hw
    obtain ⟨hacc, _, _, hynr, hyg, hyb, hyas, hyk, _⟩ :=
      import_facts (cisco_of_shape hshv) hk (a := _) rfl rfl hpv hrun hy
    subst hacc
    simp only [Bool.not_true, Bool.false_or] at hw
    refine ⟨?_, hynr, ?_, ?_⟩
    · simp only [Route.isBgpRoute, hyb, hyg, Bool.true_and]; rfl
    · rw [hv2]; exact kbits_of_same hyk hw
    · rw [hv2, hyas]
      intro s hs a ha
      exact ⟨fun _ => hord'.2.2.2.2.2 s hs a ha, fun h => absurd h (by decide)⟩

end FatTreeProof
