import experiments.fattree.runs.trial.Step

/-!
# What an update gives: connected routes, and a route for `p` when there is a candidate
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree LeanBatfish.Reasoning

/-- The router holds a best path for `p`, active in its main RIB. -/
def HasRoute (p : Prefix) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = p ∧ (Rib.ofRoutes x.main).isActive r = true

/-- The main RIB was built from the router's base routes and others. -/
def Conn (i : Nat) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ N.routers[i]!.base, b ∈ rs

theorem best_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {x y : Route}
    (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  obtain ⟨p1, _, h1⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨p2, _, h2⟩ := (selectBgp_best st main old cands).2 y hy
  have e1 := (arrivalOrder_network (mem_keepBest (mem_bestPath h1))).2
  have e2 := (arrivalOrder_network (mem_keepBest (mem_bestPath h2))).2
  have : p1 = p2 := by rw [← e1, ← e2, hn]
  subst this
  rw [h1] at h2; exact Option.some.inj h2

theorem resolvable_of_conn {i : Nat} {x : RouterState} (hf : AllFwd x) (hc : Conn i x) {ip : Ip}
    (hb : baseFor N.routers[i]! ip = true) : Bgp.resolvable (Rib.ofRoutes x.main) ip = true := by
  obtain ⟨rs, hm, hrs⟩ := hc
  simp only [baseFor, Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
  obtain ⟨j, hj, hnr, hnet⟩ := hb
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := rs) ⟨_, hrs _ (Array.getElem_mem hj), rfl, hnr⟩
  have hfy : y.nonForwarding = false :=
    hf y (by simp only [RouterState.routes, Array.mem_append]; left; left; left; left; left; left; left; left; rw [hm]; exact hy)
  rw [hm]
  exact resolvable_mainRib hy hfy (len := (N.routers[i]!.base[j].network.len : Nat))
    (Fin.isLt _) (by rw [hyn]; exact hnet)


theorem getElem!_fin (i : Fin N.size) : N.routers[(i : Nat)]! = N.routers[i] := by
  simp [getElem!_def]

/-- What the main RIB of an update is made of. -/
theorem step_main {p : Prefix} (hp : External p) (i : Fin N.size) {X : Nat → RouterState}
    {input : Input} {st : RouterState} (hstep : N.routers[i].step N.routers X input = .ok st) :
    ∃ A, st.main = mainRib A ∧ (∀ y ∈ A, y.network = p → y ∈ st.bgpBest) ∧
      (∀ b ∈ st.bgpBest, b.nonRouting = false → b ∈ A) ∧ (∀ b ∈ N.routers[(i : Nat)]!.base, b ∈ A) := by
  obtain ⟨_, _, hcs, hgr, hospf, hisis, ⟨bp, hbp, _, hmp⟩, hbase, _, _⟩ := shape i
  obtain ⟨ospfRes, isisRes, stat, gens, hospfS, hisisS, _, hstat, hgens, _, _, hmain⟩ :=
    step_parts hstep
  have hgr' : N.routers[(i : Nat)].vrf.generatedRoutes = #[] := hgr
  have hospf' : N.routers[(i : Nat)].ospf = none := hospf
  have hisis' : N.routers[(i : Nat)].isis = none := hisis
  have hcs' : N.routers[(i : Nat)].conditionalStatics = #[] := hcs
  have hbp' : N.routers[(i : Nat)].bgp = some bp := hbp
  refine ⟨_, hmain, ?_, ?_, ?_⟩
  · intro y hy hyp
    simp only [Array.mem_append] at hy
    rcases hy with ((((hb | hs) | hg) | ho) | hi) | he
    · obtain ⟨q, hq, hc⟩ := hbase y hb
      rw [hyp, hp q hq] at hc; cases hc
    · unfold Router.activeStatics at hstat
      rw [hcs] at hstat
      simp [Router.collect, pure, Except.pure] at hstat
      subst hstat; simp at hs
    · unfold Router.generated at hgens
      simp [hgr', pure, Except.pure] at hgens
      subst hgens; simp at hg
    · unfold Router.ospfStep at hospfS
      simp [hospf', pure, Except.pure] at hospfS
      subst hospfS; simp at ho
    · unfold Router.isisStep at hisisS
      simp [hisis', pure, Except.pure] at hisisS
      subst hisisS; simp at hi
    · rw [hbp] at he
      have he := (Array.mem_filter.mp he).1
      simpa [exposed, hmp] using he
  · intro b hb hnr
    simp only [Array.mem_append]
    right
    rw [hbp]
    exact Array.mem_filter.mpr ⟨by simpa [exposed, hmp] using hb, by simp [hnr]⟩
  · intro b hb
    rw [getElem!_fin] at hb
    simp only [Array.mem_append]
    left; left; left; left; left; exact hb


/-- An update with a candidate for `p` selects a best path for `p`, active in the main RIB. -/
theorem step_route {S : List Nat} (hms : maskOf S ∈ masks) {p : Prefix} (hp : External p)
    (i : Fin N.size) (Y : Fin N.size → RouterState) (input : Input) (hadm : Announced N p S [] i input)
    (hY : ∀ k : Fin N.size, Inv S p k (Y k)) {st : RouterState}
    (hstep : N.routers[i].step N.routers (N.states Y) input = .ok st)
    (hcand : ∀ bp cands, N.routers[i].bgp = some bp →
      N.routers[i].bgpCandidates N.routers bp (N.states Y) (N.states Y i)
        (Rib.ofRoutes (N.states Y i).main) input = .ok cands → ∃ y ∈ cands, y.network = p) :
    HasRoute p st := by
  obtain ⟨_, _, _, _, _, _, ⟨bp, hbp, _, _⟩, _, _, _⟩ := shape i
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hstep
  rw [index_eq] at hbgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨y, hy, hyp⟩ := hcand bp cands hbp hc
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings bp) (Rib.ofRoutes (N.states Y i).main)
      (N.states Y i).bgp cands).2 := congrArg Prod.snd hres
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (N.states Y i).main) (old := (N.states Y i).bgp) hy
  rw [← hbest] at hb
  rw [hyp] at hbn
  have hinv := step_inv hms hp i Y input hadm hY hstep
  have hrg := hinv.2.1 b (Array.mem_append.mpr (Or.inr hb)) hbn
  obtain ⟨A, hA, hAp, hAb, _⟩ := step_main hp i hstep
  refine ⟨b, hb, hbn, ?_⟩
  rw [hA]
  apply isActive_mainRib
  refine mem_mainRib_of_only (hAb b hb hrg.nr) hrg.nr (fun y' hy' hy'n _ => ?_)
  have hy'b := hAp y' hy' (by rw [hy'n, hbn])
  rw [hbest] at hy'b hb
  exact best_unique hy'b hb hy'n

theorem step_conn (i : Fin N.size) {X : Nat → RouterState} {input : Input} {st : RouterState}
    {p : Prefix} (hp : External p) (hstep : N.routers[i].step N.routers X input = .ok st) : Conn i st := by
  obtain ⟨A, hA, _, _, hbase⟩ := step_main hp i hstep
  exact ⟨A, hA, hbase⟩


theorem policiesOk (i : Fin N.size) :
    LeanBatfish.NF2.PoliciesOk N.routers[i].config (LeanBatfish.Policy.NF.defaultNames N.routers[i].config) := by
  have h := stepCheck_ok
  simp only [LeanBatfish.NF2.Model.Network.stepCheck, Array.all_eq_true'] at h
  exact (LeanBatfish.NF2.Model.routerOk_of (h _ (Array.getElem_mem i.isLt))).policies

theorem containsAs_false {path : AsPath} {asn : Nat} (h : ∀ seg ∈ path, ∀ a ∈ seg.asns, a ≠ asn) :
    Bgp.AsPath.containsAs path asn = false := by
  cases hc : Bgp.AsPath.containsAs path asn with
  | false => rfl
  | true =>
    exfalso
    simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, Array.any_eq_true, Array.contains_iff_mem] at hc
    obtain ⟨j, hj, hm⟩ := hc
    exact h _ (Array.getElem_mem hj) asn hm rfl


/-- At a core whose main RIB has its connected routes, the WAN's announcement of `p` is a
candidate. -/
theorem cand_core {S : List Nat} (hms : maskOf S ∈ masks) {p : Prefix} (hp : External p)
    (i : Fin N.size) (hrole : roleOf i = 2) (X : Nat → RouterState) (input : Input)
    (hadm : Announced N p S [] i input) (hf : AllFwd (X i)) (hc : Conn i (X i))
    (bp : BgpProcess) (cands : Array Route)
    (hcands : N.routers[i].bgpCandidates N.routers bp X (X i) (Rib.ofRoutes (X i).main) input = .ok cands) :
    ∃ y ∈ cands, y.network = p := by
  have hcore : IsCore N i := by
    have := core_iff i; rw [hrole] at this; show tier (hostOf N i) = some 2; simpa using this
  obtain ⟨a, ha, hap, e, he, hea⟩ := hadm.2.2 hcore (by simp)
  obtain ⟨net, asPath, comms, med, origin, hann⟩ := hadm.1 a ha
  have hord := hadm.2.1 a ha hap
  -- the peer the router takes it from
  obtain ⟨e', hfind⟩ : ∃ e', N.routers[i].externalPeers.find? (·.1 == a.1) = some e' := by
    cases hf' : N.routers[i].externalPeers.find? (·.1 == a.1) with
    | some e' => exact ⟨e', rfl⟩
    | none =>
      rw [Array.find?_eq_none] at hf'
      exact absurd (hf' e he) (by simp [hea])
  have he'm := Array.mem_of_find?_eq_some hfind
  have he'1 : e'.1 = a.1 := by have := Array.find?_some hfind; simpa using this
  have hchk := Array.all_eq_true'.mp (wan_ok (maskOf S) hms i) e' he'm
  have hwb := Array.all_eq_true'.mp (wan_base i) e' he'm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwb
  obtain ⟨hlas, hbase⟩ := hwb
  obtain ⟨hj, _, _, _, _, _, _, _, _, hfab⟩ := shape i
  unfold wanCheck at hchk
  have hgi : N.routers[(i : Nat)]! = N.routers[(i : Nat)] := by simp [getElem!_def]
  simp only [hgi] at hchk
  cases hipol : e'.2.localEnd.af.importPolicy.bind N.routers[(i : Nat)].config.routingPolicies.find? with
  | none => simp [hipol] at hchk
  | some ipol =>
    simp only [hipol] at hchk
    cases hs : symCall ⟨N.routers[(i : Nat)].config, Kwan (maskOf S), ["FABRIC"]⟩ policyFuel ipol with
    | none => simp [hs] at hchk
    | some rw1 =>
      obtain ⟨r, ws⟩ := rw1
      simp only [hs, Bool.and_eq_true] at hchk
      have hnp : ∀ n ∈ ["FABRIC"], ∀ l, N.routers[i].config.routeFilterLists.find? n = some l →
          l.permits a.2.network = false := by
        intro n hn l hl
        simp at hn; subst hn
        rw [hap]; exact permits_external (hfab l hl) hp
      have hok := LeanBatfish.NF2.importRoute_ok (s := e'.2) (r := a.2) (policiesOk i)
        (by rw [hann]; rfl)
      obtain ⟨z, hz⟩ := importRoute_accept (K := ⟨N.routers[i].config, Kwan (maskOf S), ["FABRIC"]⟩)
        (attrs := { asPath, communities := comms, originType := origin, originatorIp := a.1,
                    receivedFrom := .ip a.1 }) (nhip := a.1)
        hok (by rw [hann]; rfl)
        (containsAs_false (fun seg hseg x hx hxe => by
          have := hord.2.2.2.2.2 seg (by rw [hann]; exact hseg) x hx
          rw [hxe] at this; exact absurd this (Nat.not_lt.mpr hlas)))
        (by rw [hann]; rfl) hipol rfl hj (knows_inOrder hord) hnp hs hchk.1
      obtain ⟨_, attrs, nhip, hattrs, _, hnh, hzz⟩ := importRoute_sym
        (K := ⟨N.routers[i].config, Kwan (maskOf S), ["FABRIC"]⟩) hz hipol rfl hj (knows_inOrder hord) hnp hs
      have hnh' : nhip = a.1 := by rw [hann] at hnh; simp [announcement, Route.nextHopIp?] at hnh; exact hnh.symm
      have hzn : z.nextHop = .ip a.1 := by
        rw [hzz, (applyWs_fields _ ws _).2.1, hnh']
      have hres : resolvedIn (Rib.ofRoutes (X i).main) z = true := by
        simp only [resolvedIn, hzn, Bool.or_eq_true]
        right
        rw [← he'1]
        exact resolvable_of_conn hf hc (by rw [getElem!_fin]; exact hbase)
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).1 a ha e' hfind z hz hres
      refine ⟨y, hy, ?_⟩
      have : y.network = z.network := congrArg Prod.fst hyk
      rw [this, (importRoute_network hz).1, hap]


/-- Over a live link, a sender with a best path for `p` gives the receiver a candidate for `p`,
when the receiver's main RIB has its connected routes. -/
theorem cand_link {S : List Nat} (hms : maskOf S ∈ masks) {p : Prefix}
    (i : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks)
    (hlive : (masks.all fun ms => liveCheck ms i l) = true)
    (X : Nat → RouterState) (input : Input)
    (hk : HasRoute p (X l.sender)) (hInvk : Inv S p l.sender (X l.sender))
    (hf : AllFwd (X i)) (hc : Conn i (X i))
    (bp : BgpProcess) (cands : Array Route)
    (hcands : N.routers[i].bgpCandidates N.routers bp X (X i) (Rib.ofRoutes (X i).main) input = .ok cands) :
    ∃ y ∈ cands, y.network = p := by
  obtain ⟨hsl, hsc, he, hadd, _, hmode, _⟩ := link_shape hl
  have hlc := List.all_eq_true.mp hlive (maskOf S) hms
  have hkr : N.routers[l.sender]? = some N.routers[l.sender] := routers_get? _ hsl
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hkr
  obtain ⟨r, hrb, hrp, hract⟩ := hk
  have hrg := hInvk.2.1 r (Array.mem_append.mpr (Or.inr hrb)) hrp
  obtain ⟨hjk, _, _, _, _, _, ⟨bpk, hbpk, _, _⟩, _, _, _⟩ := shape ⟨l.sender, hsl⟩
  obtain ⟨hji, _, _, _, _, _, _, _, _, _⟩ := shape i
  have hgk : N.routers[l.sender]! = N.routers[l.sender] := getElem!_of_getElem? hkr
  have hgi : N.routers[(i : Nat)]! = N.routers[(i : Nat)] := by simp
  unfold liveCheck at hlc
  simp only [hgk, hgi] at hlc
  cases hpol : N.routers[l.sender].config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy with
  | none => simp [hpol] at hlc
  | some pol =>
    simp only [hpol] at hlc
    cases hs : symCall ⟨N.routers[l.sender].config, Kc (maskOf S) (roleOf l.sender), []⟩ policyFuel pol with
    | none => simp [hs] at hlc
    | some rw1 =>
      obtain ⟨r1, ws⟩ := rw1
      simp only [hs, Bool.and_eq_true] at hlc
      obtain ⟨hv1, hlc⟩ := hlc
      cases hipol : l.session.localEnd.af.importPolicy.bind N.routers[(i : Nat)].config.routingPolicies.find? with
      | none => simp [hipol] at hlc
      | some ipol =>
        simp only [hipol] at hlc
        cases hs2 : symCall ⟨N.routers[(i : Nat)].config, afterK (Kc (maskOf S) (roleOf l.sender)) ws, []⟩
            policyFuel ipol with
        | none => simp [hs2] at hlc
        | some rw2 =>
          obtain ⟨r2, ws2⟩ := rw2
          simp only [hs2, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne, ne_eq,
            Bool.or_eq_true, beq_iff_eq] at hlc
          obtain ⟨⟨⟨⟨hv2, hlas⟩, hncore⟩, hneq⟩, hrole⟩ := hlc
          -- the export
          obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp
            (by have := hrg.bgp; simp [Route.isBgpRoute] at this; exact this.1 : r.bgp.isSome = true)
          obtain ⟨hne, hna⟩ := Kc_find2 _ hms _ (roleOf_mem l.sender)
          have hcomm : r.communities = attrs.communities := by simp [Route.communities, hattrs]
          obtain ⟨pre, hpre⟩ := preExport_some hattrs he hmode
            (by rw [← hcomm]; exact hrg.comms _ _ hna) (by rw [← hcomm]; exact hrg.comms _ _ hne)
          have hexp := exportRoute_accept (K := ⟨N.routers[l.sender].config, Kc (maskOf S) (roleOf l.sender), []⟩)
            (LeanBatfish.NF2.exportRoute_ok (policiesOk ⟨l.sender, hsl⟩)
              (by rw [show N.routers[(⟨l.sender, hsl⟩ : Fin N.size)] = N.routers[l.sender] from rfl, hpol]; rfl) r)
            hpre hpol rfl hjk
            hrg.comms rfl hs hv1
          have hexm := exports_mem hxs hbpk hadd hrb hract hexp
          -- the route sent
          obtain ⟨hpc, hpa, hpn, hpg, hpb, _, _, _⟩ := preExport_fields hpre
          obtain ⟨_, f2, _, f4, f5, _, _⟩ := applyWs_fields r ws pre
          have hb1 : (applyWs r ws pre).bgp.isSome = true := by rw [f4, hpb]
          obtain ⟨g1, _, g3, g4, _, _, _, g7⟩ :=
            postExport_fields l.session.reverse r.nextHopIp? _ hb1 hsc he
          have hnhe := g7 (by simp [Route.nextHopIp?, f2, hpn])
          have hky : KnowsL (afterK (Kc (maskOf S) (roleOf l.sender)) ws) (Bgp.postExport l.session.reverse r.nextHopIp? (applyWs r ws pre)).communities :=
            knows_postExport (fun a ha => by
                obtain ⟨b, hb, hab⟩ := afterK_fst _ _ a ha
                obtain ⟨v, hv⟩ := Kc_standard (maskOf S) _ b hb
                exact ⟨v, hab.trans hv⟩) hb1 hsc he
              (knows_applyWs ws hpc hpb hrg.comms)
          generalize hedef : Bgp.postExport l.session.reverse r.nextHopIp? (applyWs r ws pre) = e at g1 g3 g4 g7 hexp hexm hnhe hky
          obtain ⟨attrs', hattrs'⟩ := Option.isSome_iff_exists.mp g3
          have hasp : attrs'.asPath = #[AsSet.single l.session.reverse.localAs] ++ r.asPath := by
            have : e.asPath = attrs'.asPath := by simp [Route.asPath, hattrs']
            rw [← this, g4, f5, hpa]
          have hok := LeanBatfish.NF2.importRoute_ok (s := l.session) (r := e) (policiesOk i)
            (by simp [Route.nextHopIp?, hnhe])
          obtain ⟨z, hz⟩ := importRoute_accept
            (K := ⟨N.routers[(i : Nat)].config, afterK (Kc (maskOf S) (roleOf l.sender)) ws, []⟩)
            (nhip := l.session.reverse.localIp)
            hok hattrs'
            (containsAs_false (fun seg hseg x hx hxe => by
              rw [hasp] at hseg
              rcases Array.mem_append.mp hseg with h1 | h1
              · have : seg = AsSet.single l.session.reverse.localAs := by simpa using h1
                subst this
                have : x = l.session.reverse.localAs := by simpa [AsSet.single] using hx
                subst this
                exact hneq (by first | exact hxe | exact hxe.symm)
              · have hok := hrg.as seg h1 x hx
                rw [hxe] at hok
                rcases hrole with h2 | h2 <;> rw [h2] at hok <;> simp [asOk] at hok
                · exact absurd hok (Nat.not_lt.mpr hlas)
                · rcases hok with h3 | h3
                  · exact absurd h3 (Nat.not_lt.mpr hlas)
                  · exact absurd h3 (by simpa using hncore)))
            (by simp [Route.nextHopIp?, hnhe]) hipol rfl hji hky (by simp) hs2 hv2
          obtain ⟨_, attrs2, nhip, hattrs2, _, hnh, hzz⟩ := importRoute_sym
            (K := ⟨N.routers[(i : Nat)].config, afterK (Kc (maskOf S) (roleOf l.sender)) ws, []⟩)
            hz hipol rfl hji hky (by simp) hs2
          have hnh' : nhip = l.session.reverse.localIp := by
            simp [Route.nextHopIp?, hnhe] at hnh; exact hnh.symm
          have hzn : z.nextHop = .ip l.session.reverse.localIp := by
            rw [hzz, (applyWs_fields _ ws2 _).2.1, hnh']
          have hres : resolvedIn (Rib.ofRoutes (X i).main) z = true := by
            simp only [resolvedIn, hzn, Bool.or_eq_true]
            right
            exact resolvable_of_conn hf hc (by rw [getElem!_fin]; exact Array.all_eq_true'.mp (link_base i) l hl)
          obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hkr xs hxs e hexm z hz hres
          refine ⟨y, hy, ?_⟩
          have : y.network = z.network := congrArg Prod.fst hyk
          rw [this, (importRoute_network hz).1, g1, (applyWs_fields r ws pre).1,
            (preExport_fields hpre).2.2.2.2.2.1, hrp]

end FatTreeProof
