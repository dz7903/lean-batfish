import experiments.fattree.runs.trial.NetDefs

/-!
# Safety: every route of the prefix keeps its class, `65003:1`, and comes from above
-/

namespace Company.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

theorem export_accepts {c : Configuration} {s : Bgp.Session} {r e : Route}
    (h : Bgp.exportRoute c s r = .ok (some e))
    {P : RoutingPolicy} (hP : c.routingPolicies.find? s.localEnd.af.exportPolicy = some P)
    {F : Facts} {L : List Community} {ao : EOut} (ha : aCall c F true L policyFuel P true = some ao)
    (hF : FactsOk c F (Bgp.policyContext c s .out r)) (hu : Policy.useOutputAttributesFor c = false)
    (hext : r.communities.contains extTag = true) : noAccept ao = false := by
  unfold Bgp.exportRoute at h
  split at h
  rotate_left
  · simp [pure, Except.pure] at h
  · rename_i pre hpre
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := preExport_props hpre
    simp only [hP, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i o ho
      split at h
      · simp [pure, Except.pure] at h
      · rename_i hacc
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hacc
        have hS := process_sound ho ha rfl hu rfl hF (fun _ => hext) (by intro x hx; rw [p2]; exact hx)
          (by intro x hx; rw [p2] at hx; exact Or.inl hx) p6
        have := hS.2.2.2.2.2 hacc
        simp only [noAccept, Bool.and_eq_false_iff]
        simp only [Bool.or_eq_true] at this
        rcases this with h | h
        · left; simpa using h
        · right; simpa using h

theorem import_accepts {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y))
    {P : RoutingPolicy} (hP : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    {F : Facts} {L : List Community} {eo : Bool} {ao : EOut} (ha : aCall c F eo L policyFuel P eo = some ao)
    (hF : FactsOk c F (Bgp.policyContext c s .in x)) (hu : Policy.useOutputAttributesFor c = false)
    (heo : eo = true → x.communities.contains extTag = true) (heb : s.isEbgp = true) : noAccept ao = false := by
  unfold Bgp.importRoute at h
  split at h
  rotate_left
  · simp [pure, Except.pure] at h
  · rename_i attrs hattrs
    split at h
    · simp [pure, Except.pure] at h
    · split at h
      rotate_left
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · simp only [heb, ite_true, Bool.not_true, Bool.false_and] at h
        rw [hP] at h
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at h
          split at h
          · rename_i hacc
            have hS := process_sound ho ha rfl hu rfl hF heo
              (by intro cc hc; simpa [Route.communities, hattrs, Bgp.policyContext] using hc)
              (by intro cc hc; left; simpa [Route.communities, hattrs, Bgp.policyContext] using hc) rfl
            have := hS.2.2.2.2.2 hacc
            simp only [noAccept, Bool.and_eq_false_iff]
            simp only [Bool.or_eq_true] at this
            rcases this with h | h
            · left; simpa using h
            · right; simpa using h
          · cases h

theorem netCheck_router (hnet : netCheck = true) (i : Fin N.size) : routerCheck i N.routers[i] = true := by
  simp only [netCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hnet
  have := hnet.1.1.1.1.1.2 i i.2
  simpa [getElem!_def, i.2] using this

theorem netCheck_step (hnet : netCheck = true) : N.stepCheck = true := by
  simp only [netCheck, Bool.and_eq_true] at hnet; exact hnet.1.1.1.1.1.1

theorem netCheck_up (hnet : netCheck = true) {k a : Nat} (hk : k < 4) (ha : a ∈ upAS k) :
    4200000000 ≤ a ∧ a < 4300000000 := by
  simp only [netCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hnet
  exact hnet.1.1.1.1.2 k hk a ha

theorem lnet_ok : Bgp.noExport ∉ LNet ∧ Bgp.noAdvertise ∉ LNet := by decide

structure LinkOk (r k : Router) (l : BgpLink) where
  ebgp : l.session.isEbgp = true
  ap : l.session.reverse.additionalPaths = false
  adv : l.session.reverse.advertiseInactive = true
  sc : l.session.reverse.localEnd.af.capabilities.sendCommunity = true
  sx : l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false
  gen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  fr : k.config.exportBgpFromBgpRib = true
  uo : Policy.useOutputAttributesFor k.config = false
  tne : tierR k ≠ tierR r
  own : l.session.localAs ∉ upAS (tierR r)
  P : RoutingPolicy
  hP : exportPol k l.session.reverse = some P
  ao : EOut
  hao : aCall k.config Fany true LNet policyFuel P true = some ao
  down : tierR r < tierR k → l.session.remoteAs ∈ upAS (tierR r) ∧
    (tierR k = 3 → ∃ aoD, TrialD.aCall k.config Fany false LNet policyFuel P false = some aoD ∧ TrialD.accExt aoD = true)
  up : tierR k < tierR r →
    (∃ ao, aCall k.config (Fdown k.config) true LNet policyFuel P true = some ao ∧ noAccept ao = true) ∨
    (∃ Q ao, importPol r l.session = some Q ∧ aCall r.config (Fdown r.config) true LNet policyFuel Q true = some ao ∧
      noAccept ao = true)
  Q : RoutingPolicy
  hQ : importPol r l.session = some Q
  ai : EOut
  hai : aCall r.config Fany true LNet policyFuel Q true = some ai

theorem link_ok (hnet : netCheck = true) (i : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks)
    {k : Router} (hk : N.routers[l.sender]? = some k) : Nonempty (LinkOk N.routers[i] k l) := by
  have h := netCheck_router hnet i
  simp only [routerCheck, Bool.and_eq_true, Array.all_eq_true'] at h
  have hl' := h.2 l hl
  rw [hk] at hl'
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, Array.isEmpty_iff] at hl'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨heb, hap⟩, hadv⟩, hsc⟩, hsx⟩, hgen⟩, hfr⟩, huo⟩, htne⟩, hown⟩, hexp⟩, himp⟩ := hl'
  split at hexp
  · rename_i P hP
    split at himp
    · rename_i Q hQ
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hexp himp
      obtain ⟨⟨ao, hao⟩, hcase⟩ := hexp
      obtain ⟨ai, hai⟩ := himp
      refine ⟨⟨heb, hap, hadv, hsc, hsx, hgen, hfr, huo, htne, ?_, P, hP, ao, hao, ?_, ?_, Q, hQ, ai, hai⟩⟩
      · simpa using hown
      · intro hlt
        simp only [hlt, decide_true, ite_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcase
        obtain ⟨h1, h2⟩ := hcase
        refine ⟨by simpa using h1, fun h3 => ?_⟩
        rcases h2 with h2 | h2
        · exact absurd h3 h2
        · split at h2
          · rename_i aoD haoD; exact ⟨aoD, haoD, h2⟩
          · cases h2
      · intro hlt
        have : ¬ tierR N.routers[i] < tierR k := by omega
        simp only [this, decide_false, Bool.false_eq_true, ite_false, Bool.or_eq_true] at hcase
        rcases hcase with h2 | h2
        · left; split at h2
          · rename_i ao' hao'; exact ⟨ao', hao', h2⟩
          · cases h2
        · right; split at h2
          · rename_i Q' hQ'
            split at h2
            · rename_i ao' hao'; exact ⟨Q', ao', hQ', hao', h2⟩
            · cases h2
          · cases h2
    · simp at himp
  · simp at hexp

structure RouterOk' (i : Nat) (r : Router) where
  idx : r.index = i
  p : BgpProcess
  hp : r.bgp = some p
  ann : r.announcements = #[]
  fr : r.config.exportBgpFromBgpRib = true
  cs : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  uo : Policy.useOutputAttributesFor r.config = false
  agg : p.aggregates = #[]
  mp : (Bgp.ribSettings p).multipath = false
  base : ∀ b ∈ r.base, ∃ q ∈ ownBlocks, q.containsPrefix b.network = true
  ext : ∀ e ∈ r.externalPeers, e.2.isEbgp = true ∧ ∃ P, importPol r e.2 = some P ∧
    ∃ ao, aCall r.config Fany false LNet policyFuel P false = some ao ∧ accExt ao = true

theorem router_ok (hnet : netCheck = true) (i : Fin N.size) : Nonempty (RouterOk' i N.routers[i]) := by
  have h := netCheck_router hnet i
  simp only [routerCheck, Bool.and_eq_true, Array.all_eq_true', beq_iff_eq, Bool.not_eq_true',
    Array.isEmpty_iff, Option.isNone_iff_eq_none, List.isEmpty_iff, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hbgp⟩, hann⟩, hfr⟩, hcs⟩, hgen⟩, hospf⟩, hisis⟩, huo⟩, hproc⟩, hbase⟩, hext⟩, _⟩ := h
  split at hproc
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at hproc
    refine ⟨⟨hidx, p, hp, hann, hfr, hcs, hgen, hospf, hisis, huo, hproc.1, hproc.2, hbase, ?_⟩⟩
    intro e he
    have := hext e he
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    split at h2
    · rename_i P hP
      split at h2
      · rename_i ao hao; exact ⟨P, hP, ao, hao, h2⟩
      · cases h2
    · cases h2
  · simp at hproc

theorem tierR_le (r : Router) : tierR r ≤ 3 := by
  unfold tierR tier
  split <;> (try split) <;> (try split) <;> (try split) <;> simp

theorem pathOf_cons (a : Nat) (pre asns : List Nat) :
    pathOf (a :: pre) asns = #[AsSet.single a] ++ pathOf pre asns := by
  simp [pathOf]

theorem states_eq (Y : Fin N.size → RouterState) {k : Nat} (h : k < N.size) : N.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

theorem getElem?_some {k : Nat} {r : Router} (h : N.routers[k]? = some r) :
    ∃ hk : k < N.size, N.routers[k] = r := by
  rcases Nat.lt_or_ge k N.size with hk | hk
  · refine ⟨hk, ?_⟩; rw [Array.getElem?_eq_getElem hk] at h; simpa using h
  · rw [Array.getElem?_eq_none (by simpa using hk)] at h; cases h

theorem std_ext : extTag.isStandard = true ∧ extTag.isTransitive = true := ⟨rfl, rfl⟩
theorem std_down : TrialD.extTag.isStandard = true ∧ TrialD.extTag.isTransitive = true := ⟨rfl, rfl⟩

theorem recv_good (hnet : netCheck = true) {t : Nat} {p : Prefix}
    (i : Fin N.size) {Y : Fin N.size → RouterState} (hY : ∀ k, Inv t p k (Y k))
    {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) {k : Router} (hk : N.routers[l.sender]? = some k)
    {xs : Array Route} (hxs : k.exports (N.states Y l.sender) l.session.reverse = .ok xs) {x : Route} (hx : x ∈ xs)
    {y : Route} (hy : Bgp.importRoute N.routers[i].config l.session x = .ok (some y)) (hyp : y.network = p) :
    GoodR t (tierR N.routers[i]) y := by
  obtain ⟨L⟩ := link_ok hnet i hl hk
  obtain ⟨R⟩ := router_ok hnet i
  obtain ⟨r0, hr0, hex⟩ := exports_src hxs L.ap L.fr L.gen hx
  obtain ⟨hsl, hkeq⟩ := getElem?_some hk
  rw [states_eq Y hsl] at hr0
  have hxr := (exportRoute_network hex).1
  have hyx := (importRoute_network hy).1
  have hr0p : r0.network = p := by rw [← hxr, ← hyx, hyp]
  have hG0 : GoodR t (tierR k) r0 := by
    have := (hY ⟨l.sender, hsl⟩).2.1 r0 hr0 hr0p
    have e : N.routers[(⟨l.sender, hsl⟩ : Fin N.size)] = k := hkeq
    rwa [e] at this
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, pre, asns, g8, g9, g10, g11, g12⟩ := hG0
  have heb' : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using L.ebgp
  obtain ⟨E, ED⟩ := export_props hex L.hP L.hao (fany_ok _ _) L.uo g1 L.sc L.sx heb'
  have hxext : x.communities.contains extTag = true := E.keep extTag rfl rfl g1
  obtain ⟨I, _, _⟩ := import_props hy L.hQ L.hai (fany_ok _ _) R.uo (fun _ => hxext) L.ebgp
  have hk3 := tierR_le k
  have hi3 := tierR_le N.routers[i]
  rcases Nat.lt_or_gt_of_ne L.tne with hlt | hgt
  · exfalso
    have hdown0 := g7 (by omega)
    have hxdown : x.communities.contains TrialD.extTag = true := E.keep _ rfl rfl hdown0
    rcases L.up hlt with ⟨ao, hao, hna⟩ | ⟨Q', ao, hQ', hao, hna⟩
    · have := export_accepts hex L.hP hao (fdown_ok rfl g1 hdown0) L.uo g1
      rw [hna] at this; cases this
    · have := import_accepts hy hQ' hao (fdown_ok rfl hxext hxdown) R.uo (fun _ => hxext) L.ebgp
      rw [hna] at this; cases this
  · obtain ⟨hup, h3⟩ := L.down hgt
    have hbad : ∀ cc, cc ∉ LNet → r0.communities.contains cc = false → y.communities.contains cc = false := by
      intro cc hcc h0
      cases hy' : y.communities.contains cc
      · rfl
      · rcases I.bound cc hy' with hx' | hx'
        · rcases E.bound cc hx' with hr | hr
          · rw [h0] at hr; cases hr
          · exact absurd hr hcc
        · exact absurd hx' hcc
    refine ⟨I.keep _ hxext, hbad _ lnet_ok.1 g2, hbad _ lnet_ok.2 g3, ?_, ?_, I.bgp, ?_,
      l.session.remoteAs :: pre, asns, ?_, ?_, g10, g11, ?_⟩
    · rw [I.nonRouting, E.nonRouting]
    · rw [I.generated, E.generated, g5]
    · intro _
      by_cases hk3' : tierR k = 3
      · obtain ⟨aoD, haoD, hacc⟩ := h3 hk3'
        exact I.keep _ (ED haoD (fun h => by cases h) hacc)
      · exact I.keep _ (E.keep _ rfl rfl (g7 (by omega)))
    · rw [I.path, E.path, g8, pathOf_cons]; rfl
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact netCheck_up hnet (by omega) hup
      · exact g9 a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hup
      · exact upAS_mono (by omega) (g12 a ha)

theorem netCheck_gw (hnet : netCheck = true) (i : Fin N.size) (h : N.routers[i].externalPeers ≠ #[]) :
    tierR N.routers[i] = 3 := by
  simp only [netCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hnet
  have := hnet.1.2 i i.2
  simp [getElem!_def, i.2, Array.isEmpty_iff] at this
  rcases this with h' | h'
  · exact absurd h' h
  · exact h'

theorem netCheck_cls (hnet : netCheck = true) : classChecks = true := by
  simp only [netCheck, Bool.and_eq_true] at hnet; exact hnet.2

theorem class_parse (hcl : classChecks = true) {u : Nat} (hu : u ∈ [1, 2, 3, 4, 5, 6]) :
    ∃ r, Regex.parse (classRegex u) = .ok r := by
  simp only [classChecks, List.all_eq_true] at hcl
  have := hcl u hu
  unfold checkStrs at this
  split at this
  · rename_i rz rw hz _
    obtain ⟨hl, hi⟩ := parseAll_spec hz
    have h0 : 0 < rz.length := by simp at hl; omega
    exact ⟨rz[0], by simpa using hi 0 (by simp) h0⟩
  · cases this

theorem ofClassW_of (hcl : classChecks = true) {t : Nat} {asns : List Nat} {r : Route}
    (hpath : r.asPath = pathOf [] asns) (hc : OfClass t r) : OfClassW t asns := by
  intro u hu1 hu6
  have hu : u ∈ [1, 2, 3, 4, 5, 6] := by simp; omega
  have := hc u hu1 hu6
  unfold InClass at this
  rw [hpath, regexFind_eq _ (class_parse hcl hu)] at this
  simpa using this

theorem wan_good (hnet : netCheck = true) {t : Nat} {p : Prefix} (i : Fin N.size) {x : Input}
    (hx : Announced N p t i x) {a : Ip × Route} (ha : a ∈ x) {e : Ip × Bgp.Session}
    (he : N.routers[i].externalPeers.find? (·.1 == a.1) = some e)
    {y : Route} (hy : Bgp.importRoute N.routers[i].config e.2 a.2 = .ok (some y)) (hyp : y.network = p) :
    GoodR t (tierR N.routers[i]) y := by
  obtain ⟨R⟩ := router_ok hnet i
  have hem := Array.mem_of_find?_eq_some he
  obtain ⟨heb, P, hP, ao, hao, hacc⟩ := R.ext e hem
  have hya := (importRoute_network hy).1
  obtain ⟨n, asPath, comms, med, origin, hann⟩ := hx.1 a ha
  have hio := hx.2.1 a ha (by rw [← hya, hyp])
  obtain ⟨hcls, ⟨asns, hasp, hasns⟩, hdown, hextT, hne, hna⟩ := hio
  obtain ⟨I, Iext, _⟩ := import_props hy hP hao (fany_ok _ _) R.uo (fun h => by cases h) heb
  have htier : tierR N.routers[i] = 3 := netCheck_gw hnet i (by
    intro h0; rw [h0] at hem; simp at hem)
  have hbad : ∀ cc, cc ∉ LNet → a.2.communities.contains cc = false → y.communities.contains cc = false := by
    intro cc hcc h0
    cases hy' : y.communities.contains cc
    · rfl
    · rcases I.bound cc hy' with hx' | hx'
      · rw [h0] at hx'; cases hx'
      · exact absurd hx' hcc
  have hpath : a.2.asPath = pathOf [] asns := by rw [hasp]; rfl
  refine ⟨Iext hacc, hbad _ lnet_ok.1 hne, hbad _ lnet_ok.2 hna, ?_, ?_, I.bgp, by omega,
    [], asns, ?_, by simp [PreOk], hasns, ofClassW_of (netCheck_cls hnet) hpath hcls, by simp⟩
  · rw [I.nonRouting, hann]; rfl
  · rw [I.generated, hann]; rfl
  · rw [I.path, hpath]

theorem input_nh {p : Prefix} {t : Nat} {i : Fin N.size} {x : Input} (hx : Announced N p t i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨n, asPath, comms, med, origin, hann⟩ := hx.1 a ha
  rw [hann]; rfl

theorem inv_update (hnet : netCheck = true) {t : Nat} {p : Prefix} (hp : External p) (i : Fin N.size)
    (Y : N.system.States) (x : Input) (hx : Announced N p t i x) (hY : ∀ k, Inv t p k (Y k)) :
    Inv t p i (N.system.update i Y x) := by
  obtain ⟨R⟩ := router_ok hnet i
  obtain ⟨st, hstep, hupd⟩ := update_ok N (netCheck_step hnet) i Y x (input_nh hx)
  rw [hupd]
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts hstep
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands R.hp hbgp
  have hold : N.states Y N.routers[i].index = Y i := by rw [R.idx]; exact states_eq Y i.2
  have hcands : ∀ y ∈ cands, y.network = p → GoodR t (tierR N.routers[i]) y := by
    intro y hy hyp
    rcases bgpCandidates_from hc hy with ⟨pol, mech, x0, hx0, hred⟩ | ⟨a, ha, _⟩ |
        ⟨l, hl, k, hk, xs, hxs, x1, hx1, himp⟩ | ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hy'⟩
    · exfalso
      have hx0p : x0.network = p := by rw [← redistribute_network hred, hyp]
      rw [hold] at hx0
      have := redistribute_bgpRoute (c := N.routers[i].config) (p := R.p) (pol := pol) (mech := mech)
        ((hY i).2.2 x0 hx0 hx0p)
      rw [this] at hred; cases hred
    · rw [R.ann] at ha; simp at ha
    · exact recv_good hnet i hY hl hk hxs hx1 himp hyp
    · exact wan_good hnet i hx ha he himp hyp
    · exfalso
      obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
      rw [R.agg] at ha; simp at ha
  have hbgp1 : st.bgp = (selectBgp (Bgp.ribSettings R.p) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (N.states Y N.routers[i].index).bgp cands).1 := by rw [← hres]
  have hbgp2 : st.bgpBest = (selectBgp (Bgp.ribSettings R.p) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (N.states Y N.routers[i].index).bgp cands).2 := by rw [← hres]
  have hbest : ∀ y ∈ st.bgpBest, y.network = p → GoodR t (tierR N.routers[i]) y := by
    intro y hy hyp; rw [hbgp2] at hy; exact hcands y (mem_selectBgp (Or.inr hy)) hyp
  refine ⟨fun y hy hyp => ?_, hbest, ?_⟩
  · rw [hbgp1] at hy; exact hcands y (mem_selectBgp (Or.inl hy)) hyp
  · intro y hy hyp
    have hstat' : stat = #[] := by
      rw [Router.activeStatics, R.cs] at hstat; simpa [Router.collect, pure, Except.pure] using hstat.symm
    have hgens' : gens = #[] := by
      unfold Router.generated at hgens; rw [R.gen] at hgens; simpa [pure, Except.pure] using hgens.symm
    have hospf' : ospfRes.2.2.2.2 = #[] := by
      unfold Router.ospfStep at hospf; rw [R.ospf] at hospf
      simp [pure, Except.pure] at hospf; rw [← hospf]
    have hisis' : isisRes.2.2 = #[] := by
      unfold Router.isisStep at hisis; rw [R.isis] at hisis
      simp [pure, Except.pure] at hisis; rw [← hisis]
    rw [hmain, hstat', hgens', hospf', hisis', R.hp] at hy
    have hy' := mem_mainRib hy
    simp only [Array.append_empty, Array.mem_append, Array.mem_filter] at hy'
    rcases hy' with hb | ⟨he, _⟩
    · exfalso
      obtain ⟨q, hq, hqc⟩ := R.base y hb
      rw [hyp] at hqc
      rw [hp q hq] at hqc; cases hqc
    · simp only [exposed, R.mp, Bool.not_false, ite_true] at he
      obtain ⟨g1, g2, g3, g4, g5, g6, _⟩ := hbest y he hyp
      simp [Route.isBgpRoute, g5, g6]

end Company.Trial
