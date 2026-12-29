import experiments.fattree.runs.trial.Live

/-!
# Links that let good routes through
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning Company Company.Abs

theorem policies_ok : network.routers.all (fun r => policiesOkB r.config #[]) = true := by native_decide

theorem policiesOk_router (r : Router) (hr : r ∈ network.routers) : PoliciesOk r.config #[] := by
  have := policies_ok
  simp only [Array.all_eq_true'] at this
  exact policiesOk_of (this r hr)

theorem preExport_isSome {ses : Bgp.Session} {r : Route} (heb : ses.isEbgp = true)
    (hmode : ses.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hb : r.bgp.isSome = true) (hproto : r.protocol = .bgp)
    (hna : r.communities.contains Bgp.noAdvertise = false) (hne : r.communities.contains Bgp.noExport = false) :
    ∃ pre, Bgp.preExport ses r = some pre := by
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hb
  have hna' : attrs.communities.contains Bgp.noAdvertise = false := by
    simpa [Route.communities, hattrs] using hna
  have hne' : attrs.communities.contains Bgp.noExport = false := by
    simpa [Route.communities, hattrs] using hne
  unfold Bgp.preExport
  simp [hattrs, hna', hne', heb, hmode, Bgp.allowAsPathOut, guard, Bgp.preExport.reflectedClusterList, hproto]

section
variable (p : Prefix) (t s : Nat) (asl : AsPathAccessList → Option Bool) (rf : RouteFilterList → Option Bool)

def importOpen (c : Configuration) (ses : Bgp.Session) (down : Bool) : Bool :=
  match ses.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | none => true
  | some pol =>
    match outcomes c (envC down true s asl rf) pol with
    | none => false
    | some outs => outs.all (·.1)

def linkOpen (jc : Configuration) (l : BgpLink) : Bool :=
  (if tierOf l.sender < 3 then [true] else [true, false]).all fun down =>
    match network.routers[l.sender]? with
    | none => false
    | some k =>
      match k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy with
      | none => false
      | some pol =>
        match outcomes k.config (envC down true s asl rf) pol with
        | none => false
        | some outs => outs.all fun (acc, es) => acc && safeEdits es && importOpen s asl rf jc l.session (downAfter down es)

/-- What the abstract environment says of AS-path lists and prefix lists is true of good routes. -/
def EnvOk : Prop :=
  (∀ r, Good p t s r → ∀ l b, asl l = some b → l.permits r.asPath = .ok b) ∧
  (∀ r : Route, r.network = p → ∀ l b, rf l = some b → l.permits r.network = b)

variable {p t s asl rf}

theorem snd_full (henv : EnvOk p t s asl rf) {r : Route} (hr : Good p t s r) (c : Configuration)
    (hc : configOk c = true) (ses : Bgp.Session) (dir : Policy.Direction) :
    Snd c (envC (r.communities.contains downTag) true s asl rf) (Bgp.policyContext c ses dir r) := by
  have h0 := snd_of_good hr c hc ses dir
  exact ⟨h0.cfg, h0.useOut, h0.kind, h0.comm, fun l b hl => henv.1 r hr l b hl,
    fun l b hl => henv.2 r hr.1 l b hl, h0.proto⟩

theorem links_adv : network.routers.all (fun r => r.bgpLinks.all (·.session.reverse.advertiseInactive)) = true := by
  native_decide

theorem asns_big : network.routers.all (fun r => r.bgpLinks.all (fun l => 4200000000 ≤ l.session.localAs && 4200000000 ≤ l.session.remoteAs)) = true := by
  native_decide

theorem preExport_nextHop {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    pre.nextHop = .discard := by
  unfold Bgp.preExport at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
  obtain ⟨a, hb, _, _, _, _, _, _, _, _, _, _, _, _, hpre⟩ := h
  simp only [Option.some.injEq] at hpre
  subst hpre; rfl

theorem importRoute_eq_none {c : Configuration} {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} {nhip : Ip}
    (hb : r.bgp = some attrs) (hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = false)
    (hnh : r.nextHopIp? = some nhip) (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = none) :
    Bgp.importRoute c s r = .ok (some (importBase s r attrs nhip)) := by
  unfold Bgp.importRoute
  simp only [hb, hloop, Bool.false_eq_true, ↓reduceIte, hnh, hpol]
  rfl

theorem importRoute_eq_some {c : Configuration} {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} {nhip : Ip}
    {pol : RoutingPolicy} {o : Policy.Outcome}
    (hb : r.bgp = some attrs) (hloop : Bgp.AsPath.containsAs attrs.asPath s.localAs = false)
    (hnh : r.nextHopIp? = some nhip) (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (hproc : Policy.process (Bgp.policyContext c s .in r) pol (importBase s r attrs nhip) = .ok o)
    (hacc : o.accepted = true) :
    Bgp.importRoute c s r = .ok (some o.output) := by
  unfold Bgp.importRoute
  simp only [hb, hloop, Bool.false_eq_true, ↓reduceIte, hnh, hpol, bind, Except.bind]
  have hproc' := hproc
  simp only [importBase] at hproc'
  simp [hproc', hacc, pure, Except.pure]

theorem exportRoute_eq {c : Configuration} {ses : Bgp.Session} {r pre : Route} {pol : RoutingPolicy} {o : Policy.Outcome}
    (hpre : Bgp.preExport ses r = some pre) (hpol : c.routingPolicies.find? ses.localEnd.af.exportPolicy = some pol)
    (hproc : Policy.process (Bgp.policyContext c ses .out r) pol pre = .ok o) (hacc : o.accepted = true) :
    Bgp.exportRoute c ses r = .ok (some (Bgp.postExport ses r.nextHopIp? o.output)) := by
  unfold Bgp.exportRoute
  simp [hpre, hpol, hproc, hacc, bind, Except.bind, pure, Except.pure]

theorem link_accepts (henv : EnvOk p t s asl rf) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (j : Fin network.size) (l : BgpLink)
    (hl : l ∈ network.routers[j].bgpLinks) (hdir : tierOf j.val < tierOf l.sender)
    (hopen : linkOpen s asl rf network.routers[j].config l = true) : LinkAccepts p t s j l := by
  have lf := link_facts j l hl
  have hsor := lf.sor
  simp only [sessionOk, Bool.and_eq_true, Bool.not_eq_true'] at hsor
  obtain ⟨⟨⟨heb, hsc⟩, hadd⟩, _⟩ := hsor
  cases hk : network.routers[l.sender]? with
  | none =>
    exfalso; unfold linkOpen at hopen; rw [hk] at hopen
    split at hopen <;> simp at hopen
  | some k =>
    have hkc := lf.kc k hk
    have hkmem : k ∈ network.routers := by
      simp only [Array.getElem?_eq_some_iff] at hk
      obtain ⟨_, hk⟩ := hk; rw [← hk]; exact Array.getElem_mem _
    refine ⟨k, hk, ?_, hadd, ?_, ?_⟩
    · have hlt : l.sender < network.size := by
        have := hk; simp only [Array.getElem?_eq_some_iff] at this; exact this.1
      have := routerShape_of ⟨l.sender, hlt⟩
      simp only [routerShape, Bool.and_eq_true] at this
      have hk' : network.routers[(⟨l.sender, hlt⟩ : Fin network.size)] = k := by
        simp only [Array.getElem?_eq_some_iff] at hk; obtain ⟨_, hk⟩ := hk; exact hk
      rw [← hk']; exact this.1.1.2
    · have := links_adv
      simp only [Array.all_eq_true'] at this
      exact this _ (Array.getElem_mem _) l hl
    · intro r hr htr
      have hso := lf.so
      simp only [sessionOk, Bool.and_eq_true, Bool.not_eq_true'] at hso
      obtain ⟨⟨⟨heb', _⟩, _⟩, _⟩ := hso
      obtain ⟨down, hdown⟩ : ∃ d, d = r.communities.contains downTag := ⟨_, rfl⟩
      unfold linkOpen at hopen
      simp only [List.all_eq_true] at hopen
      have hop := hopen down (by
        split
        · rename_i h; have := htr.1 h; rw [hdown, this]; simp
        · cases down <;> simp)
      simp only [hk] at hop
      cases hpol : k.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy with
      | none => simp [hpol] at hop
      | some pol =>
        simp only [hpol] at hop
        cases ho : outcomes k.config (envC down true s asl rf) pol with
        | none => simp [ho] at hop
        | some outs =>
          simp only [ho] at hop
          simp only [List.all_eq_true] at hop
          obtain ⟨pre, hpre⟩ := preExport_isSome heb lf.always hr.2.2.2.2.1 hr.2.1 hr.2.2.2.2.2.2.2.2.2 hr.2.2.2.2.2.2.2.2.1
          obtain ⟨o, hproc⟩ := process_named_ok (policiesOk_router k hkmem) hpol (ctx := Bgp.policyContext k.config l.session.reverse .out r) rfl pre
          obtain ⟨es, hmem, hout⟩ := process_sound k.config _ _ (hdown ▸ snd_full henv hr k.config hkc _ _) pol pre outs ho o hproc
          have hop' := hop _ hmem
          simp only [Bool.and_eq_true] at hop'
          obtain ⟨⟨hacc, hse⟩, himpOpen⟩ := hop'
          have he := exportRoute_eq hpre hpol hproc hacc
          obtain ⟨hpn, hpp, hpnr, hpg, hpa, hpc, hpb⟩ := preExport_fields hpre
          simp only [heb, ↓reduceIte] at hpp
          have hog : Good p t s o.output := by
            rw [hout]
            exact good_edits hr es hse (by rw [hpn]; exact hr.1) hpp hpnr (by rw [hpg]; exact hr.2.2.2.1) hpb hpa hpc
          have hob := hog.2.2.2.2.1
          obtain ⟨pf1, pf2, pf3, pf4, pf5, pf6⟩ := postExport_fields l.session.reverse r.nextHopIp? o.output hob heb hog.2.1
          -- The exported route is good.
          have heg : Good p t s (Bgp.postExport l.session.reverse r.nextHopIp? o.output) := by
            obtain ⟨g1, _, g3, g4, _, ⟨Ns, asns, hNs, hW, hpath⟩, g7, g8, g9, g10⟩ := hog
            refine ⟨by rw [pf1, g1], pf2, by rw [pf3, g3], by rw [pf4, g4], pf5,
              ⟨l.session.reverse.localAs :: Ns, asns, ?_, hW, by rw [pf6, hpath, path_cons]⟩, ?_, ?_,
              by rw [postExport_contains _ hsc _ _ _ (std_standard _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact g9,
              by rw [postExport_contains _ hsc _ _ _ (std_standard _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]; exact g10⟩
            · intro a ha
              rcases List.mem_cons.mp ha with rfl | ha
              · exact List.contains_iff_mem.mp lf.asn
              · exact hNs a ha
            · rw [postExport_contains _ hsc _ _ _ (std_standard _ (Or.inr (Or.inl rfl)))]; exact g7
            · intro u hu1 hu3
              rw [postExport_contains _ hsc _ _ _ (std_standard _ (Or.inr (Or.inr (by
                simp only [isSvc, Bool.or_eq_true, beq_iff_eq]
                rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl <;> simp))))]
              exact g8 u hu1 hu3
          have hdown' : downAfter down es =
              (Bgp.postExport l.session.reverse r.nextHopIp? o.output).communities.contains downTag := by
            rw [postExport_contains _ hsc _ _ _ (std_standard _ (Or.inl rfl)), hout]
            show downAfter down es = (applyEdits r es pre).communities.contains downTag
            rw [applyEdits_comms r es pre hpb, hpc]
            unfold downAfter
            cases hlc : lastComms es with
            | some L => simp only [mem_unionComms, hdown]
            | none => simp only [hdown]
          have hepath : (Bgp.postExport l.session.reverse r.nextHopIp? o.output).asPath =
              #[AsSet.single l.session.reverse.localAs] ++ r.asPath := by
            rw [pf6, hout]; simp only [Bgp.policyContext]
            rw [(applyEdits_fields r es pre).2.2.2.2.2.2.2.1, hpa]
          have henh : (Bgp.postExport l.session.reverse r.nextHopIp? o.output).nextHopIp? = some l.session.remoteIp := by
            have h1 : o.output.nextHop = .discard := by
              rw [hout]; simp only [Bgp.policyContext]
              rw [(applyEdits_fields r es pre).2.1, preExport_nextHop hpre]
            have heb2 : l.session.isEbgp = true := heb
            simp [Bgp.postExport, Route.nextHopIp?, h1, heb2, Bgp.Session.reverse]
          obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp heg.2.2.2.2.1
          have hjbig : 4200000000 ≤ l.session.localAs := by
            have := asns_big
            simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq] at this
            exact (this _ (Array.getElem_mem _) l hl).1
          have hloop : Bgp.AsPath.containsAs attrs.asPath l.session.localAs = false := by
            have hap : attrs.asPath = (Bgp.postExport l.session.reverse r.nextHopIp? o.output).asPath := by
              simp [Route.asPath, hattrs]
            rw [hap, hepath]
            cases hc : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ r.asPath) l.session.localAs
            · rfl
            · exfalso
              simp only [Bgp.AsPath.containsAs, Array.any_eq_true', Bgp.AsSet.contains] at hc
              obtain ⟨x, hx, hxc⟩ := hc
              rcases Array.mem_append.mp hx with hx | hx
              · simp only [List.mem_toArray, List.mem_singleton] at hx
                subst hx
                simp [AsSet.single] at hxc
                have h1 := lf.tierS; have h2 := lf.tierR
                rw [← hxc] at h1; omega
              · have hx0 := hx
                obtain ⟨_, _, _, _, _, ⟨Ns, asns, _, _, hpath⟩, _⟩ := hr
                rw [hpath] at hx
                simp only [List.mem_toArray, List.mem_map] at hx
                obtain ⟨b, _, rfl⟩ := hx
                simp [AsSet.single] at hxc
                have hbe : b = l.session.localAs := by first | exact hxc | exact hxc.symm
                rw [hbe] at hx0
                have h3 := htr.2 l.session.localAs hx0 hjbig
                have h2 := lf.tierR
                omega
          have hnh := henh
          cases hip : l.session.localEnd.af.importPolicy.bind network.routers[j].config.routingPolicies.find? with
          | none =>
            refine ⟨_, _, he, importRoute_eq_none hattrs hloop hnh hip, ?_⟩
            rfl
          | some pol' =>
            have hjmem : network.routers[j] ∈ network.routers := Array.getElem_mem _
            have hpok := policiesOk_router _ hjmem
            simp only [Option.bind_eq_some_iff] at hip
            obtain ⟨name, _, hfind⟩ := hip
            obtain ⟨o', hproc'⟩ := process_named_ok hpok hfind
              (ctx := Bgp.policyContext network.routers[j].config l.session .in (Bgp.postExport l.session.reverse r.nextHopIp? o.output)) rfl
              (importBase l.session (Bgp.postExport l.session.reverse r.nextHopIp? o.output) attrs l.session.remoteIp)
            unfold importOpen at himpOpen
            have hip' : l.session.localEnd.af.importPolicy.bind network.routers[j].config.routingPolicies.find? = some pol' := by
              simp only [Option.bind_eq_some_iff]; exact ⟨name, ‹_›, hfind⟩
            simp only [hip', hdown'] at himpOpen
            have himpOpen' := himpOpen
            clear himpOpen
            split at himpOpen'
            · cases himpOpen'
            · rename_i outs' ho'
              simp only [List.all_eq_true] at himpOpen'
              obtain ⟨es', hmem', hout'⟩ := process_sound _ _ _ (snd_full henv heg _ lf.jc _ _) pol' _ outs' ho' o' hproc'
              have hacc' : o'.accepted = true := himpOpen' _ hmem'
              refine ⟨_, _, he, importRoute_eq_some hattrs hloop hnh hip' hproc' hacc', ?_⟩
              rw [hout', (applyEdits_fields _ es' _).2.1]
              rfl

def wanOpen (s : Nat) (asl : AsPathAccessList → Option Bool) (rf : RouteFilterList → Option Bool) (r : Router) : Bool :=
  r.externalPeers.all fun (_, ses) =>
    match ses.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | none => true
    | some pol =>
      match outcomes r.config (envC false false s asl rf) pol with
      | none => false
      | some outs => outs.all (·.1)

/-- What the environment says of AS-path lists and prefix lists is true of announcements in order. -/
def WanEnvOk (p : Prefix) (t : Nat) (asl : AsPathAccessList → Option Bool) (rf : RouteFilterList → Option Bool) : Prop :=
  (∀ asns : List Nat, (∀ b ∈ asns, 0 < b ∧ b < 4200000000) →
    (∀ u, 1 ≤ u → u ≤ 4 → (regexFind (classRegex u) (AsPath.render (((64500 :: asns).map AsSet.single).toArray)) = .ok true ↔ u = t)) →
    ∀ l b, asl l = some b → l.permits (((64500 :: asns).map AsSet.single).toArray) = .ok b) ∧
  (∀ q : Prefix, q = p → ∀ l b, rf l = some b → l.permits q = b)

theorem gw_asns : network.routers.all (fun r => r.bgpLinks.all fun l => 4200000000 ≤ l.session.localAs) = true ∧
    network.routers.all (fun r => r.externalPeers.all fun (_, ses) => 4200000000 ≤ ses.localAs && ses.isEbgp) = true := by
  native_decide

theorem wan_accepts (henv : WanEnvOk p t asl rf) (j : Fin network.size)
    (hopen : wanOpen s asl rf network.routers[j] = true) : WanAccepts p t s j := by
  intro e he asPath comms med origin hord
  obtain ⟨hclass, hsvc, ⟨asns, hpath, hasns⟩, hdn, hext, hne, hna⟩ := hord
  let a := announcement e.1 p asPath comms med origin
  have hp' : asPath = ((64500 :: asns).map AsSet.single).toArray := by
    simpa [Route.asPath, announcement] using hpath
  have hbig : 4200000000 ≤ e.2.localAs ∧ e.2.isEbgp = true := by
    have := gw_asns.2
    simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq] at this
    exact this _ (Array.getElem_mem _) e he
  have hloop : Bgp.AsPath.containsAs asPath e.2.localAs = false := by
    rw [hp']
    cases hc : Bgp.AsPath.containsAs (((64500 :: asns).map AsSet.single).toArray) e.2.localAs
    · rfl
    · exfalso
      simp only [Bgp.AsPath.containsAs, Array.any_eq_true', Bgp.AsSet.contains] at hc
      obtain ⟨x, hx, hxc⟩ := hc
      simp only [List.map_cons, List.mem_toArray, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨b, hb, rfl⟩
      · simp [AsSet.single] at hxc
        have h1 := hbig.1
        first | (rw [← hxc] at h1) | (rw [hxc] at h1)
        exact absurd h1 (by decide)
      · simp [AsSet.single] at hxc
        have h1 := hbig.1
        have h2 := (hasns b hb).2
        first | (rw [← hxc] at h1) | (rw [hxc] at h1)
        exact absurd h1 (Nat.not_le.mpr h2)
  have hjmem : network.routers[j] ∈ network.routers := Array.getElem_mem _
  have hpok := policiesOk_router _ hjmem
  have hcfg : configOk network.routers[j].config = true := by
    have := wanOk_of j
    simp only [wanOk, Bool.and_eq_true] at this
    exact this.1
  simp only [wanOpen, Array.all_eq_true'] at hopen
  have hop := hopen e he
  obtain ⟨eip, ses⟩ := e
  simp only at hop hloop hbig ⊢
  have hb : a.bgp = some { asPath, communities := comms, originType := origin, originatorIp := eip, receivedFrom := .ip eip } := rfl
  have hnh : a.nextHopIp? = some eip := rfl
  cases hip : ses.localEnd.af.importPolicy.bind network.routers[j].config.routingPolicies.find? with
  | none =>
    exact ⟨_, importRoute_eq_none hb hloop hnh hip, rfl⟩
  | some pol =>
    rw [hip] at hop
    simp only [Option.bind_eq_some_iff] at hip
    obtain ⟨name, hname, hfind⟩ := hip
    have hip' : ses.localEnd.af.importPolicy.bind network.routers[j].config.routingPolicies.find? = some pol := by
      simp only [Option.bind_eq_some_iff]; exact ⟨name, hname, hfind⟩
    obtain ⟨o, hproc⟩ := process_named_ok hpok hfind
      (ctx := Bgp.policyContext network.routers[j].config ses .in a) rfl (importBase ses a _ eip)
    simp only at hop
    split at hop
    · cases hop
    · rename_i outs ho
      simp only [List.all_eq_true] at hop
      have hsnd : Snd network.routers[j].config (envC false false s asl rf) (Bgp.policyContext network.routers[j].config ses .in a) := by
        simp only [configOk, Bool.and_eq_true, Bool.not_eq_true'] at hcfg
        refine ⟨rfl, hcfg.1, rfl, ?_, ?_, ?_, by simp [Bgp.policyContext, envC, a, announcement]⟩
        · intro x b hx
          simp only [envC] at hx
          simp only [Bgp.policyContext]
          have hcm : a.communities = communitiesOf a := rfl
          have hsv : ∀ u, 1 ≤ u → u ≤ 3 → a.communities.contains (serviceTag u) = (u == s) := by
            intro u hu1 hu3
            have := hsvc u hu1 hu3
            rw [hcm]
            exact Bool.eq_iff_iff.mpr (this.trans beq_iff_eq.symm)
          split at hx
          · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
            rw [hcm]; exact hdn
          · split at hx
            · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
              rw [hcm]; exact hext
            · split at hx
              · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
                rw [hsv 1 (by omega) (by omega), Bool.beq_comm]
              · split at hx
                · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
                  rw [hsv 2 (by omega) (by omega), Bool.beq_comm]
                · split at hx
                  · rename_i h; simp only [beq_iff_eq] at h; subst h; simp only [Option.some.injEq] at hx; subst hx
                    rw [hsv 3 (by omega) (by omega), Bool.beq_comm]
                  · cases hx
        · intro l b hl
          simp only [Bgp.policyContext]
          have : a.asPath = ((64500 :: asns).map AsSet.single).toArray := by
            simp only [a, announcement, Route.asPath, Option.map_some, Option.getD_some]; exact hp'
          rw [this]
          refine henv.1 asns hasns ?_ l b hl
          intro u hu1 hu3
          have := hclass u hu1 hu3
          simp only [InClass] at this
          rw [hpath] at this
          exact this
        · intro l b hl
          exact henv.2 p rfl l b hl
      obtain ⟨es, hmem, hout⟩ := process_sound _ _ _ hsnd pol _ outs ho o hproc
      have hacc : o.accepted = true := hop _ hmem
      refine ⟨_, importRoute_eq_some hb hloop hnh hip' hproc hacc, ?_⟩
      rw [hout, (applyEdits_fields _ es _).2.1]
      rfl

end

end Company.Policies.K4
