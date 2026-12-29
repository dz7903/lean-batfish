import experiments.fattree.runs.trial.NetSafety

/-!
# Liveness: routes move down, one link at a time
-/

namespace Company.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

theorem preExport_some {s : Bgp.Session} {r : Route} (hb : r.bgp.isSome = true)
    (hna : r.communities.contains Bgp.noAdvertise = false) (hne : r.communities.contains Bgp.noExport = false)
    (heb : s.isEbgp = true) (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always) :
    (Bgp.preExport s r).isSome = true := by
  unfold Bgp.preExport
  cases h : r.bgp with
  | none => rw [h] at hb; cases hb
  | some attrs =>
    have hna' : attrs.communities.contains Bgp.noAdvertise = false := by simpa [Route.communities, h] using hna
    have hne' : attrs.communities.contains Bgp.noExport = false := by simpa [Route.communities, h] using hne
    simp [hna', hne', heb, hmode, Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList, guard]

theorem export_accept {c : Configuration} {s : Bgp.Session} {r : Route} {o : Option Route}
    (h : Bgp.exportRoute c s r = .ok o) (hpre : (Bgp.preExport s r).isSome = true)
    {P : RoutingPolicy} (hP : c.routingPolicies.find? s.localEnd.af.exportPolicy = some P)
    {F : Facts} {L : List Community} {ao : EOut} (ha : aCall c F true L policyFuel P true = some ao)
    (hnr : noReject ao = true)
    (hF : FactsOk c F (Bgp.policyContext c s .out r)) (hu : Policy.useOutputAttributesFor c = false)
    (hext : r.communities.contains extTag = true) : ∃ e, o = some e := by
  unfold Bgp.exportRoute at h
  split at h
  rotate_left
  · rename_i hn
    cases h2 : Bgp.preExport s r with
    | none => rw [h2] at hpre; cases hpre
    | some v => exact (hn v h2).elim
  · rename_i pre hpre'
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := preExport_props hpre'
    simp only [hP, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i o' ho
      have hS := process_sound ho ha rfl hu rfl hF (fun _ => hext) (by intro x hx; rw [p2]; exact hx)
        (by intro x hx; rw [p2] at hx; exact Or.inl hx) p6
      have hacc := hS.2.2.2.1 hnr
      simp only [hacc, Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨_, h.symm⟩

theorem import_accept {c : Configuration} {s : Bgp.Session} {x : Route} {o : Option Route}
    (h : Bgp.importRoute c s x = .ok o)
    {P : RoutingPolicy} (hP : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    {F : Facts} {L : List Community} {eo : Bool} {ao : EOut} (ha : aCall c F eo L policyFuel P eo = some ao)
    (hnr : noReject ao = true)
    (hF : FactsOk c F (Bgp.policyContext c s .in x)) (hu : Policy.useOutputAttributesFor c = false)
    (heo : eo = true → x.communities.contains extTag = true) (heb : s.isEbgp = true)
    (hb : x.bgp.isSome = true) (hloop : Bgp.AsPath.containsAs x.asPath s.localAs = false)
    (hnh : x.nextHopIp?.isSome = true) : ∃ y, o = some y := by
  unfold Bgp.importRoute at h
  split at h
  rotate_left
  · rename_i hn
    cases h2 : x.bgp with
    | none => rw [h2] at hb; cases hb
    | some v => exact (hn v h2).elim
  · rename_i attrs hattrs
    have hloop' : Bgp.AsPath.containsAs attrs.asPath s.localAs = false := by simpa [Route.asPath, hattrs] using hloop
    simp only [hloop', Bool.false_eq_true, ite_false] at h
    split at h
    rotate_left
    · rename_i hn
      cases h2 : x.nextHopIp? with
      | none => rw [h2] at hnh; cases hnh
      | some v => exact (hn v h2).elim
    · simp only [heb, ite_true, Bool.not_true, Bool.false_and] at h
      rw [hP] at h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i o' ho
        have hS := process_sound ho ha rfl hu rfl hF heo
          (by intro cc hc; simpa [Route.communities, hattrs, Bgp.policyContext] using hc)
          (by intro cc hc; left; simpa [Route.communities, hattrs, Bgp.policyContext] using hc) rfl
        have hacc := hS.2.2.2.1 hnr
        simp only [hacc, ite_true, pure, Except.pure, Except.ok.injEq] at h
        exact ⟨_, h.symm⟩

/-! ## Next hops resolve after an update -/

def Ready (i : Fin N.size) (x : RouterState) : Prop :=
  (∀ l ∈ N.routers[i].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (∀ e ∈ N.routers[i].externalPeers, Bgp.resolvable (Rib.ofRoutes x.main) e.1 = true)

def connCheck (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => !b.nonRouting && !b.nonForwarding && b.admin == 0 && b.metric == 0 &&
    b.network == Prefix.make ip b.network.len

def readyCheck : Bool :=
  N.routers.all fun r => r.bgpLinks.all (fun l => connCheck r l.session.remoteIp) &&
    r.externalPeers.all (fun e => connCheck r e.1)

theorem resolvable_of_conn {r : Router} {ip : Ip} (h : connCheck r ip = true) {rs : Array Route}
    (hsub : ∀ b ∈ r.base, b ∈ rs) : Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  simp only [connCheck, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨b, hb, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩ := h
  exact resolvable_mainRib (mem_mainRib_zero (hsub b hb) h1 h3 h4) h2
    b.network.len.isLt h5

theorem ready_update (hnet : netCheck = true) (hr : readyCheck = true) {t : Nat} {p : Prefix} (i : Fin N.size)
    (Y : N.system.States) (x : Input) (hx : Announced N p t i x) : Ready i (N.system.update i Y x) := by
  obtain ⟨st, hstep, hupd⟩ := update_ok N (netCheck_step hnet) i Y x (input_nh hx)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hstep
  have hri : N.routers.all (fun r => r.bgpLinks.all (fun l => connCheck r l.session.remoteIp) &&
      r.externalPeers.all (fun e => connCheck r e.1)) = true := hr
  rw [Array.all_eq_true'] at hri
  have h := hri _ (Array.getElem_mem i.2)
  simp only [Bool.and_eq_true, Array.all_eq_true'] at h
  refine ⟨fun l hl => ?_, fun e he => ?_⟩
  · rw [hmain]; exact resolvable_of_conn (h.1 l hl) (fun b hb => by simp only [Array.mem_append]; left; left; left; left; left; exact hb)
  · rw [hmain]; exact resolvable_of_conn (h.2 e he) (fun b hb => by simp only [Array.mem_append]; left; left; left; left; left; exact hb)

/-! ## The checks of liveness -/

def aclContents : List (List (Bool × String)) :=
  (N.routers.toList.flatMap fun r => r.config.asPathAccessLists.toList.map fun x => aclLines x.2).eraseDups

def aclMeanings : List AclM := [.isC 2, .isC 4, .isC 5, .isC 1, .isC 6, .notC 6, .notC 3, .notC 5, .isC 5, .isC 6,
  .notC 2, .isC 3, .notC 4, .isC 1, .isC 2, .isC 3, .notC 1, .internal,
  .anyOf [(1, [0, 1]), (2, [2]), (3, [3]), (4, [4]), (5, [5, 6, 7]), (6, [8])], .isC 4]

def aclTable : List (List (Bool × String) × AclM) := aclContents.zip aclMeanings

def isAlways : AllowRemoteAsOut → Bool
  | .always => true
  | _ => false

def liveLink (t : Nat) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | some k =>
    tierR k == tierR r + 1 && isAlways l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut &&
    (match exportPol k l.session.reverse with
      | some P => match aCall k.config (factsFor aclTable k.config t false) true LNet policyFuel P true with
        | some ao => noReject ao
        | none => false
      | none => false) &&
    (match importPol r l.session with
      | some Q => match aCall r.config (factsFor aclTable r.config t false) true LNet policyFuel Q true with
        | some ao => noReject ao
        | none => false
      | none => false)
  | none => false

def liveCheck (t : Nat) : Bool :=
  (List.range N.size).all fun i =>
    let r := N.routers[i]!
    if tierR r == 3 then
      !r.externalPeers.isEmpty &&
      r.externalPeers.all fun e => match importPol r e.2 with
        | some P => match aCall r.config (factsFor aclTable r.config t true) false LNet policyFuel P false with
          | some ao => noReject ao
          | none => false
        | none => false
    else r.bgpLinks.any (liveLink t r)

def asCheck : Bool :=
  N.routers.all fun r => r.bgpLinks.all (fun l => decide (4200000000 ≤ l.session.localAs)) &&
    r.externalPeers.all (fun e => decide (4200000000 ≤ e.2.localAs))

/-! ## What the candidates of an update include -/

theorem cands_import_ext {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands) {a : Ip × Route} (ha : a ∈ input)
    {e : Ip × Bgp.Session} (he : r.externalPeers.find? (·.1 == a.1) = some e) :
    ∃ o, Bgp.importRoute r.config e.2 a.2 = .ok o := by
  unfold Router.bgpCandidates at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hext, _⟩ := bind_ok h
  obtain ⟨zs, hzs⟩ := collect_each hext (Array.mem_toList_iff.mpr ha)
  obtain ⟨ip, x⟩ := a
  simp only at he hzs
  rw [he] at hzs
  obtain ⟨o, ho, _⟩ := bind_ok hzs
  exact ⟨o, ho⟩

theorem cands_import_recv {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands) {l : BgpLink} (hl : l ∈ r.bgpLinks)
    {k : Router} (hk : net[l.sender]? = some k) {xs : Array Route}
    (hxs : k.exports (X l.sender) l.session.reverse = .ok xs) {x : Route} (hx : x ∈ xs) :
    ∃ o, Bgp.importRoute r.config l.session x = .ok o := by
  unfold Router.bgpCandidates at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hrecv, _⟩ := bind_ok h
  obtain ⟨zs, hzs⟩ := collect_each hrecv (Array.mem_toList_iff.mpr hl)
  simp only [hk, hxs, bind, Except.bind] at hzs
  obtain ⟨ws, hws⟩ := collect_each hzs (Array.mem_toList_iff.mpr hx)
  obtain ⟨o, ho, _⟩ := bind_ok hws
  exact ⟨o, ho⟩

theorem containsAs_path (pre asns : List Nat) (a : Nat) :
    Bgp.AsPath.containsAs (pathOf pre asns) a = (pre ++ 64500 :: asns).contains a := by
  unfold Bgp.AsPath.containsAs pathOf
  simp only [List.any_toArray, List.any_map, Function.comp_def, Bgp.AsSet.contains, AsSet.single]
  induction (pre ++ 64500 :: asns) with
  | nil => rfl
  | cons b l ih =>
    simp only [List.any_cons, List.contains_cons, ih]
    simp [List.contains_eq_any_beq, eq_comm]
    cases h : (a == b) <;> simp_all

def HasP (p : Prefix) (x : RouterState) : Prop := ∃ b ∈ x.bgpBest, b.network = p

theorem tier3_gateway {i : Fin N.size} (h : tierR N.routers[i] = 3) : IsGateway N i := by
  unfold IsGateway hostOf
  unfold tierR at h
  revert h
  cases tier N.routers[i].config.hostname with
  | none => simp
  | some v => simp

theorem live_of_cand {R : BgpProcess} {old : RouterState}
    {oldMain : Rib} {cands : Array Route} {st : RouterState} {p : Prefix}
    (hres : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings R) oldMain old.bgp cands)
    {y' y : Route} (hy' : y' ∈ cands) (hk : sourceKey y' = sourceKey y) (hyp : y.network = p) : HasP p st := by
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings R) (main := oldMain) (old := old.bgp) hy'
  have : st.bgpBest = (selectBgp (Bgp.ribSettings R) oldMain old.bgp cands).2 := by rw [← hres]
  refine ⟨b, this ▸ hb, ?_⟩
  rw [hbn]
  have := congrArg Prod.fst hk
  simpa [sourceKey, hyp] using this

theorem live_router {t : Nat} (hl : liveCheck t = true) (i : Fin N.size) :
    (tierR N.routers[i] = 3 → N.routers[i].externalPeers ≠ #[] ∧
      ∀ e ∈ N.routers[i].externalPeers, ∃ P, importPol N.routers[i] e.2 = some P ∧ ∃ ao,
        aCall N.routers[i].config (factsFor aclTable N.routers[i].config t true) false LNet policyFuel P false = some ao ∧
        noReject ao = true) ∧
    (tierR N.routers[i] ≠ 3 → ∃ l ∈ N.routers[i].bgpLinks, liveLink t N.routers[i] l = true) := by
  simp only [liveCheck, List.all_eq_true, List.mem_range] at hl
  have h := hl i i.2
  have e : N.routers[(i : Nat)]! = N.routers[i] := by simp [getElem!_def, i.2]
  rw [e] at h
  refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · simp only [h3, beq_self_eq_true, ite_true, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at h
    refine ⟨by simpa [Array.isEmpty_iff] using h.1, fun e he => ?_⟩
    have h2 := h.2 e he
    split at h2
    · rename_i P hP
      split at h2
      · rename_i ao hao; exact ⟨P, hP, ao, hao, h2⟩
      · cases h2
    · cases h2
  · have : (tierR N.routers[i] == 3) = false := by simpa using h3
    simp only [this, Bool.false_eq_true, ite_false, Array.any_eq_true'] at h
    exact h

theorem gw_live (hnet : netCheck = true) (hr : readyCheck = true) (has : asCheck = true) {t : Nat}
    (hl : liveCheck t = true) (hacl : aclTable.all (fun x => verifyAcl x.1 x.2) = true)
    (ht1 : 1 ≤ t) (ht6 : t ≤ 6) {p : Prefix} (hp : External p)
    (i : Fin N.size) (hgw : tierR N.routers[i] = 3) (Y : N.system.States) (x : Input)
    (hx : Announced N p t i x) (hready : Ready i (Y i)) : HasP p (N.system.update i Y x) := by
  obtain ⟨R⟩ := router_ok hnet i
  obtain ⟨st, hstep, hupd⟩ := update_ok N (netCheck_step hnet) i Y x (input_nh hx)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hstep
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands R.hp hbgp
  have hold : N.states Y N.routers[i].index = Y i := by rw [R.idx]; exact states_eq Y i.2
  obtain ⟨a, ha, hap, e, he, hea⟩ := hx.2.2 (tier3_gateway hgw)
  have hfind : ∃ e', N.routers[i].externalPeers.find? (·.1 == a.1) = some e' := by
    cases hf : N.routers[i].externalPeers.find? (·.1 == a.1) with
    | some e' => exact ⟨e', rfl⟩
    | none =>
      have := Array.find?_eq_none.mp hf e he
      simp [hea] at this
  obtain ⟨e', he'⟩ := hfind
  have he'm := Array.mem_of_find?_eq_some he'
  have he'1 : e'.1 = a.1 := by have := Array.find?_some he'; simpa using this
  obtain ⟨heb, _⟩ := R.ext e' he'm
  obtain ⟨_, hlive⟩ := (live_router hl i).1 hgw
  obtain ⟨P, hP, ao, hao, hnr⟩ := hlive e' he'm
  obtain ⟨o, ho⟩ := cands_import_ext hc ha he'
  obtain ⟨n, asPath, comms, med, origin, hann⟩ := hx.1 a ha
  obtain ⟨hcls, ⟨asns, hasp, hasns⟩, hdown, hextT, hne, hna⟩ := hx.2.1 a ha hap
  have hpath : a.2.asPath = pathOf [] asns := by rw [hasp]; rfl
  have hloc : 4200000000 ≤ e'.2.localAs := by
    have := has; simp only [asCheck, Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq] at this
    exact (this _ (Array.getElem_mem i.2)).2 e' he'm
  have hF : FactsOk N.routers[i].config (factsFor aclTable N.routers[i].config t true)
      (Bgp.policyContext N.routers[i].config e'.2 .in a.2) := by
    refine factsOk_of hacl (netCheck_cls hnet) ht1 ht6 rfl ⟨hp, hap, ⟨[], asns, hpath, by simp [PreOk], hasns,
      ofClassW_of (netCheck_cls hnet) hpath hcls, fun _ => rfl⟩, ?_⟩
    intro cc b hcb
    simp only [knownComm, ite_true, Bool.or_eq_true, beq_iff_eq] at hcb
    split at hcb
    · rename_i hcc; simp at hcb; subst hcb
      rcases hcc with rfl | rfl
      · exact hextT
      · exact hdown
    · cases hcb
  obtain ⟨y, rfl⟩ := import_accept ho hP hao hnr hF R.uo (fun h => by cases h) heb
    (by rw [hann]; rfl)
    (by rw [hpath, containsAs_path]; simp only [List.nil_append, List.contains_cons]
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        refine ⟨by omega, ?_⟩
        cases h : asns.contains e'.2.localAs
        · rfl
        · exfalso; have := hasns _ (by simpa using h); omega)
    (by rw [hann]; rfl)
  obtain ⟨I, _, _⟩ := import_props ho hP hao hF R.uo (fun h => by cases h) heb
  obtain ⟨ip, hip, hynh⟩ := I.nh
  have hres' : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) y = true := by
    unfold resolvedIn; rw [hynh, hold]
    have hipa : ip = a.1 := by rw [hann] at hip; simp [announcement, Route.nextHopIp?] at hip; exact hip.symm
    simp only [Bool.or_eq_true]; right
    rw [hipa, ← he'1]; exact hready.2 e' he'm
  obtain ⟨y', hy', hk⟩ := (bgpCandidates_mem hc).1 a ha e' he' y ho hres'
  exact live_of_cand hres hy' hk (by rw [I.net, hap])

set_option maxHeartbeats 4000000 in
theorem child_live (hnet : netCheck = true) (has : asCheck = true) {t : Nat}
    (hacl : aclTable.all (fun x => verifyAcl x.1 x.2) = true)
    (ht1 : 1 ≤ t) (ht6 : t ≤ 6) {p : Prefix} (hp : External p)
    (i : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) (hll : liveLink t N.routers[i] l = true)
    (Y : N.system.States) (x : Input) (hx : Announced N p t i x) (hY : ∀ k, Inv t p k (Y k))
    (hready : Ready i (Y i)) (hs : l.sender < N.size) (hpar : HasP p (Y ⟨l.sender, hs⟩)) :
    HasP p (N.system.update i Y x) := by
  obtain ⟨R⟩ := router_ok hnet i
  obtain ⟨st, hstep, hupd⟩ := update_ok N (netCheck_step hnet) i Y x (input_nh hx)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hstep
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands R.hp hbgp
  have hold : N.states Y N.routers[i].index = Y i := by rw [R.idx]; exact states_eq Y i.2
  have hk : N.routers[l.sender]? = some N.routers[(⟨l.sender, hs⟩ : Fin N.size)] := by simp [hs]
  obtain ⟨L⟩ := link_ok hnet i hl hk
  obtain ⟨Rk⟩ := router_ok hnet ⟨l.sender, hs⟩
  simp only [liveLink, hk, Bool.and_eq_true, beq_iff_eq] at hll
  obtain ⟨⟨⟨htier, hmode⟩, hexp⟩, himp⟩ := hll
  split at hexp
  rotate_left; · cases hexp
  rename_i P hP
  split at hexp
  rotate_left; · cases hexp
  rename_i ao hao
  split at himp
  rotate_left; · cases himp
  rename_i Q hQ
  split at himp
  rotate_left; · cases himp
  rename_i ai hai
  obtain ⟨r0, hr0, hr0p⟩ := hpar
  have hG := (hY ⟨l.sender, hs⟩).2.1 r0 hr0 hr0p
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, pre, asns, g8, g9, g10, g11, g12⟩ := hG
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  rw [states_eq Y hs] at hxs
  obtain ⟨o, ho⟩ := exportRoute_ok_of hxs Rk.hp L.ap L.adv hr0
  have heb' : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using L.ebgp
  have hFk : FactsOk N.routers[(⟨l.sender, hs⟩ : Fin N.size)].config
      (factsFor aclTable N.routers[(⟨l.sender, hs⟩ : Fin N.size)].config t false)
      (Bgp.policyContext N.routers[(⟨l.sender, hs⟩ : Fin N.size)].config l.session.reverse .out r0) := by
    refine factsOk_of hacl (netCheck_cls hnet) ht1 ht6 rfl ⟨hp, hr0p, ⟨pre, asns, g8, g9, g10, g11, fun h => by cases h⟩, ?_⟩
    intro cc b hcb
    simp only [knownComm, Bool.false_eq_true, ite_false, beq_iff_eq] at hcb
    split at hcb
    · rename_i hcc; simp at hcb; subst hcb; subst hcc; exact g1
    · cases hcb
  have hmode' : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always := by
    revert hmode; cases l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut <;> simp [isAlways]
  obtain ⟨e, rfl⟩ := export_accept ho (preExport_some g6 g3 g2 heb' hmode') hP hao hexp hFk Rk.uo g1
  have hem := exports_mem' hxs Rk.hp L.ap L.adv hr0 ho
  obtain ⟨E, _⟩ := export_props ho hP hao hFk Rk.uo g1 L.sc L.sx heb'
  have hxext : e.communities.contains extTag = true := E.keep extTag rfl rfl g1
  obtain ⟨o', ho'⟩ := cands_import_recv hc hl hk (by rw [states_eq Y hs]; exact hxs) hem
  have hk3 := tierR_le N.routers[(⟨l.sender, hs⟩ : Fin N.size)]
  have hi3 := tierR_le N.routers[i]
  have hup : l.session.remoteAs ∈ upAS (tierR N.routers[i]) := (L.down (by omega)).1
  have hepath : e.asPath = pathOf (l.session.remoteAs :: pre) asns := by
    rw [E.path, g8, pathOf_cons]; rfl
  have hFi : FactsOk N.routers[i].config (factsFor aclTable N.routers[i].config t false)
      (Bgp.policyContext N.routers[i].config l.session Policy.Direction.«in» e) := by
    refine factsOk_of hacl (netCheck_cls hnet) ht1 ht6 rfl ⟨hp, by show e.network = p; rw [E.net, hr0p],
      ⟨l.session.remoteAs :: pre, asns, hepath, ?_, g10, g11, fun h => by cases h⟩, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact netCheck_up hnet (by omega) hup
      · exact g9 a ha
    · intro cc b hcb
      simp only [knownComm, Bool.false_eq_true, ite_false, beq_iff_eq] at hcb
      split at hcb
      · rename_i hcc; simp at hcb; subst hcb; subst hcc; exact hxext
      · cases hcb
  have hloc : 4200000000 ≤ l.session.localAs := by
    have := has; simp only [asCheck, Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq] at this
    exact (this _ (Array.getElem_mem i.2)).1 l hl
  obtain ⟨y, rfl⟩ := import_accept ho' hQ hai himp hFi R.uo (fun _ => hxext) L.ebgp E.bgp
    (by
      rw [hepath, containsAs_path]
      cases h : (l.session.remoteAs :: pre ++ 64500 :: asns).contains l.session.localAs
      · rfl
      · exfalso
        simp only [List.contains_iff_mem, List.mem_append, List.mem_cons] at h
        rcases h with (h | h) | h | h
        · exact L.own (h ▸ hup)
        · exact L.own (upAS_mono (by omega) (g12 _ h))
        · omega
        · have := g10 _ h; omega)
    (by unfold Route.nextHopIp?; rw [E.nh]; rfl)
  obtain ⟨I, _, _⟩ := import_props ho' hQ hai hFi R.uo (fun _ => hxext) L.ebgp
  obtain ⟨ip, hip, hynh⟩ := I.nh
  have hres' : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) y = true := by
    unfold resolvedIn; rw [hynh, hold]
    have hipa : ip = l.session.remoteIp := by
      unfold Route.nextHopIp? at hip; rw [E.nh] at hip; simp [Bgp.Session.reverse] at hip; exact hip.symm
    simp only [Bool.or_eq_true]; right
    rw [hipa]; exact hready.1 l hl
  obtain ⟨y', hy', hk'⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [states_eq Y hs]; exact hxs) e hem y ho' hres'
  exact live_of_cand hres hy' hk' (by rw [I.net, E.net, hr0p])

end Company.Trial
