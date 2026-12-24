import experiments.fattree.runs.trial.Invariant

/-!
# One update spreads a short route
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- Router `i` in state `x` selects a route for `P`, and only routes of AS paths of length at
most `d`. -/
def Live (P : Prefix) (d : Nat) (x : RouterState) : Prop :=
  (∃ b ∈ x.bgpBest, b.network = P) ∧
  (∀ b ∈ x.bgpBest, b.network = P → ∃ a, b.bgp = some a ∧ a.asPath.length ≤ d)

/-- The state of router `i` is the result of an update: its main RIB holds its base routes. -/
def Ready (r : Router) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ r.base, b ∈ rs

/-- A route received over link `l` from a route `x` the sender selected. -/
structure Received (l : BgpLink) (x y : Route) : Prop where
  path : ∃ a b, x.bgp = some a ∧ y.bgp = some b ∧ b.asPath = #[AsSet.single l.session.reverse.localAs] ++ a.asPath ∧
    b.weight = 0 ∧ b.localPreference = 100 ∧ b.receivedFrom = .ip l.session.remoteIp ∧
    b.originMechanism = .learned
  protocol : y.protocol = .bgp
  network : y.network = x.network

section
variable {N : Network} {P : Prefix} {e0 : Nat} {C0 R0 : Route} {D dA : Nat → Nat}

theorem cand_cases (H : Hyp N P e0 C0 R0 D dA) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv P e0 C0 D dA k (Y k)) {p : BgpProcess}
    (hp : N.routers[i].bgp = some p) {cands : Array Route}
    (h : N.routers[i].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[i].index)
      (Rib.ofRoutes (N.states Y N.routers[i].index).main) #[] = .ok cands)
    {y : Route} (hy : y ∈ cands) (hyP : y.network = P) :
    (i.val = e0 ∧ y = R0) ∨ ∃ l ∈ N.routers[i].bgpLinks, ∃ hk : l.sender < N.size,
      ∃ x ∈ (Y ⟨l.sender, hk⟩).bgpBest, Received l x y := by
  obtain ⟨p', hp', hagg, _⟩ := H.bgp i
  rw [hp] at hp'; cases hp'
  rcases cands_from h (H.ann i) hagg hy with
    ⟨nm, hnm, pol, hpol, x, hx, hred⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩
  · have hxP : x.network = P := by rw [← redistribute_network hred]; exact hyP
    have hidx : N.states Y N.routers[i].index = Y i := by
      rw [H.index i]; simp [Network.states, i.isLt]
    rw [hidx] at hx
    rcases (hY i).2 x hx hxP with hxb | ⟨he, rfl⟩
    · have := redistribute_bgpRoute (c := N.routers[i].config) (p := p) (pol := pol)
        (mech := nm.2) (good_bgp ((hY i).1 x hxb hxP))
      rw [this] at hred; cases hred
    · exact Or.inl ⟨he, H.redist i he p hp nm hnm pol hpol y hred⟩
  · obtain ⟨hk', hs, hadd, hgen, hip, hdA, hD, hadm⟩ := H.link i l hl
    have hkk : k = N.routers[l.sender] := by
      rw [Array.getElem?_eq_getElem hk'] at hk; exact (Option.some.inj hk).symm
    subst hkk
    have hst : N.states Y l.sender = Y ⟨l.sender, hk'⟩ := by simp [Network.states, hk']
    rw [hst] at hxs
    obtain ⟨x', hx', hexp⟩ := exports_from hxs (H.exp ⟨l.sender, hk'⟩) hadd hgen hx
    have hsent := export_spec hs hexp
    obtain ⟨b, nh, hb, hloop, hnh, rfl⟩ := import_spec hip himp
    obtain ⟨a, b', ha, hb', hpath, hcomm, hw, hlp⟩ := hsent.attrs
    rw [hb] at hb'; cases hb'
    have he : l.session.isEbgp = true := hs.ebgp
    refine Or.inr ⟨l, hl, hk', x', hx', ⟨a, _, ha, rfl, hpath, hw, hlp, rfl, rfl⟩, ?_, ?_⟩
    · simp [imported, he]
    · simp [imported, hsent.network]

end

theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem prefCmp_len {c s : Route} {ac as : BgpAttrs} (hc : c.bgp = some ac) (hs : s.bgp = some as)
    (hw : ac.weight = as.weight) (hlp : ac.localPreference = as.localPreference)
    (pc : c.protocol = .bgp) (ps : s.protocol = .bgp)
    (hlt : as.asPath.length < ac.asPath.length) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  have h1 : ¬ ac.asPath.length < as.asPath.length := by omega
  unfold Bgp.prefCmp
  simp [hc, hs, hw, hlp, pc, ps, Bgp.cmpHigher, Bgp.cmpLower, Bgp.aggregatePreference, hlt, h1]

theorem prefCmp_weight {c s : Route} {ac as : BgpAttrs} (hc : c.bgp = some ac) (hs : s.bgp = some as)
    (hw : ac.weight < as.weight) : Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  have h1 : ¬ as.weight < ac.weight := by omega
  unfold Bgp.prefCmp
  simp [hc, hs, Bgp.cmpHigher, hw, h1]

/-- More of the network, for liveness. -/
structure Hyp2 (N : Network) (P : Prefix) (e0 : Nat) (C0 R0 : Route) (D dA : Nat → Nat) : Prop where
  adv : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, l.session.reverse.advertiseInactive = true
  res : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, ∃ b ∈ N.routers[i].base,
    b.nonRouting = false ∧ ∃ len, ∃ hl : len < 33, b.network = Prefix.make l.session.remoteIp ⟨len, hl⟩
  uniq : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, ∀ l' ∈ N.routers[i].bgpLinks,
    l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender
  loop : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks,
    l.session.reverse.localAs ≠ l.session.localAs ∧ dA l.session.localAs = D i
  C0base : ∀ i : Fin N.size, i.val = e0 → C0 ∈ N.routers[i].base
  C0nr : C0.nonRouting = false
  C0admin : C0.admin = 0
  R0net : R0.network = P
  R0proto : R0.protocol = .bgp
  R0w : ∃ a, R0.bgp = some a ∧ 0 < a.weight ∧ a.receivedFrom = .self
  redistSome : ∀ i : Fin N.size, i.val = e0 → ∃ p, N.routers[i].bgp = some p ∧
    ∃ nm ∈ origination N.routers[i].config p, ∃ pol,
      nm.1.bind N.routers[i].config.routingPolicies.find? = some pol ∧
      Bgp.redistribute N.routers[i].config p pol nm.2 C0 = .ok (some R0)

section
variable {N : Network} {P : Prefix} {e0 : Nat} {C0 R0 : Route} {D dA : Nat → Nat}

theorem resolvable_of_ready (H2 : Hyp2 N P e0 C0 R0 D dA) (i : Fin N.size) {x : RouterState}
    (hready : Ready N.routers[i] x) (hfwd : AllFwd x) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) :
    Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true := by
  obtain ⟨rs, hm, hbase⟩ := hready
  obtain ⟨b, hb, hnr, len, hlen, hnet⟩ := H2.res i l hl
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨b, hbase b hb, rfl, hnr⟩
  have hyf : y.nonForwarding = false := (AllFwd.tables hfwd).1 y (hm ▸ hy)
  rw [hm]
  exact resolvable_mainRib hy hyf hlen (hyn.trans hnet)

/-- **One update of a router other than `e0`**: if it reads, over a link, a neighbor one
closer that is `Live`, it becomes `Live`. -/
theorem live_step (H : Hyp N P e0 C0 R0 D dA) (H2 : Hyp2 N P e0 C0 R0 D dA) (i : Fin N.size)
    (hne : i.val ≠ e0) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv P e0 C0 D dA k (Y k)) (hready : Ready N.routers[i] (Y i))
    (hfwd : AllFwd (Y i)) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) (hk : l.sender < N.size)
    (hD : D i = D l.sender + 1) (hlive : Live P (D l.sender) (Y ⟨l.sender, hk⟩)) :
    Live P (D i) (N.system.update i Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N H.step i Y #[] (by simp)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _, hm1, hm2, hloc⟩ := H.bgp i
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hidx : N.states Y N.routers[i].index = Y i := by
    rw [H.index i]; simp [Network.states, i.isLt]
  have hstk : N.states Y l.sender = Y ⟨l.sender, hk⟩ := by simp [Network.states, hk]
  -- What the neighbor sends.
  obtain ⟨hk', hs, hadd, hgen, hip, hdA, _, hadm⟩ := H.link i l hl
  obtain ⟨⟨x, hx, hxP⟩, hshort⟩ := hlive
  obtain ⟨_, _, a, ha, hcomm, _, hocc⟩ := (hY ⟨l.sender, hk⟩).1 x hx hxP
  obtain ⟨e, he⟩ := export_some hs ha hcomm
  have hsent := export_spec hs he
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl (k := N.routers[l.sender])
    (Array.getElem?_eq_getElem hk)
  rw [hstk] at hxs
  obtain ⟨pk, hpk, _⟩ := H.bgp ⟨l.sender, hk⟩
  have hexs : e ∈ xs := exports_mem' hxs hpk hadd (H2.adv i l hl) hx he
  obtain ⟨a', b, ha', hb, hpath, _, _, _⟩ := hsent.attrs
  rw [ha] at ha'; cases ha'
  obtain ⟨hloopA, hdAi⟩ := H2.loop i l hl
  have hnoloop : Bgp.AsPath.containsAs b.asPath l.session.localAs = false := by
    rw [hpath, contains_cons]
    have h1 : decide (l.session.localAs = l.session.reverse.localAs) = false := by
      simp [Ne.symm hloopA]
    rw [h1, Bool.false_or]
    cases hz : Bgp.AsPath.containsAs a.asPath l.session.localAs with
    | false => rfl
    | true =>
      have := hocc _ hz
      obtain ⟨a2, ha2, hlen2⟩ := hshort x hx hxP
      rw [ha] at ha2; cases ha2
      rw [hdAi] at this
      have hlen2' : a.asPath.length ≤ D l.sender := hlen2
      omega
  have hnh : e.nextHopIp? = some l.session.remoteIp := by
    simp [Route.nextHopIp?, hsent.nextHop, Bgp.Session.reverse]
  have himp := import_some (c := N.routers[i].config) hip hb hnoloop hnh
  have hresolved : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (imported l.session e b l.session.remoteIp) = true := by
    rw [hidx]
    simp [resolvedIn, imported, resolvable_of_ready H2 i hready hfwd hl]
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hc).2 l hl N.routers[l.sender]
    (Array.getElem?_eq_getElem hk) xs (by rw [hstk]; exact hxs) e hexs _ himp hresolved
  -- The candidate from the same source.
  have hy'P : y'.network = P := by
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this]; simp [imported, hsent.network, hxP]
  have hcases : ∀ c ∈ cands, c.network = P → ∃ l' ∈ N.routers[i].bgpLinks,
      ∃ hk : l'.sender < N.size, ∃ x ∈ (Y ⟨l'.sender, hk⟩).bgpBest, Received l' x c := by
    intro c hc' hcP
    rcases cand_cases H i Y hY hp hc hc' hcP with ⟨he0, _⟩ | h
    · exact absurd he0 hne
    · exact h
  have hy'short : ∃ a, y'.bgp = some a ∧ a.asPath.length ≤ D i := by
    obtain ⟨l', hl', hk'', x'', hx'', hrec⟩ := hcases y' hy' hy'P
    obtain ⟨a'', b'', ha'', hb'', hpath'', _, _, hrf, _⟩ := hrec.path
    have hrf' : l'.session.remoteIp = l.session.remoteIp := by
      have := congrArg (fun q => q.2.1) hkey
      simp [sourceKey, hb'', imported, hrf] at this; exact this
    have hsnd := H2.uniq i l hl l' hl' hrf'
    have hx''P : x''.network = P := hrec.network ▸ hy'P
    have hx''' : x'' ∈ (Y ⟨l.sender, hk⟩).bgpBest := by
      have : (⟨l'.sender, hk''⟩ : Fin N.size) = ⟨l.sender, hk⟩ := Fin.ext hsnd
      rw [← this]; exact hx''
    obtain ⟨a3, ha3, hlen3⟩ := hshort x'' hx''' hx''P
    rw [ha''] at ha3; cases ha3
    refine ⟨b'', hb'', ?_⟩
    rw [hpath'', len_cons]
    have hlen3' : a''.asPath.length ≤ D l.sender := hlen3
    omega
  unfold Live
  rw [show st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (N.states Y N.routers[i].index).bgp cands).2 by rw [← hres]]
  refine ⟨?_, ?_⟩
  · obtain ⟨b0, hb0, hb0n⟩ := selectBgp_nonempty hy'
    exact ⟨b0, hb0, hb0n.trans hy'P⟩
  · refine selectBgp_dominant ⟨y', hy', hy'P, hy'short⟩ ?_
    intro c hc' hcP hnS s hs' hsP hS igp arr
    obtain ⟨_, _, _, xc, _, hrc⟩ := hcases c hc' hcP
    obtain ⟨_, _, _, xs', _, hrs⟩ := hcases s hs' hsP
    obtain ⟨_, bc, _, hbc, _, hwc, hlpc, _, hmc⟩ := hrc.path
    obtain ⟨_, bs, _, hbs, _, hws, hlps, _, hms⟩ := hrs.path
    obtain ⟨as, has, hlens⟩ := hS
    rw [hbs] at has; cases has
    have hlt : bs.asPath.length < bc.asPath.length := by
      exact Nat.lt_of_not_le fun hge => hnS ⟨bc, hbc, by omega⟩
    obtain ⟨h1, h2⟩ := prefCmp_len hbc hbs (by rw [hwc, hws]) (by rw [hlpc, hlps])
      hrc.protocol hrs.protocol hlt
    exact Bgp.beats_of_prefCmp _ (by simp [hbs, BgpAttrs.isTrackableLocal, hms])
      (by simp [hbc, BgpAttrs.isTrackableLocal, hmc]) h1 h2 igp arr

end

def lbStep (p : BgpProcess) (acc : Array Route) (r : Route) : Array Route :=
  let mech := (r.bgp.map (·.originMechanism)).getD .learned
  match acc.findIdx? fun (o : Route) => o.network == r.network &&
      (o.bgp.map (·.originMechanism)).getD .learned == mech with
  | none => acc.push r
  | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc

theorem localBest_eq (p : BgpProcess) (rs : Array Route) : localBest p rs = rs.foldl (lbStep p) #[] := rfl

theorem lbStep_net (p : BgpProcess) (acc : Array Route) (r : Route) (m : Prefix)
    (hm : m ∈ acc.toList.map (·.network) ∨ m = r.network) :
    m ∈ (lbStep p acc r).toList.map (·.network) := by
  unfold lbStep
  simp only []
  split
  · rcases hm with hm | hm
    · simp only [Array.toList_push, List.map_append, List.mem_append]; exact Or.inl hm
    · simp [hm]
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hnet : acc[i].network = r.network := hpi.1
    have hmem : m ∈ acc.toList.map (·.network) := by
      rcases hm with hm | hm
      · exact hm
      · rw [hm, ← hnet]; exact List.mem_map_of_mem (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
    split
    · rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set, ← hnet]
      have : acc[i].network = (acc.toList.map (·.network))[i]'(by simpa using hlt) := by simp
      rw [this, List.set_getElem_self]; exact hmem
    · exact hmem

theorem localBest_network (p : BgpProcess) (rs : Array Route) {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  suffices h : x.network ∈ (localBest p rs).toList.map (·.network) by
    obtain ⟨y, hy, hyn⟩ := List.mem_map.mp h
    exact ⟨y, Array.mem_toList_iff.mp hy, hyn⟩
  rw [localBest_eq, ← Array.foldl_toList]
  have hx' := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx'
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (x.network ∈ acc.toList.map (·.network) ∨ x ∈ l) →
      x.network ∈ (l.foldl (lbStep p) acc).toList.map (·.network) from h l #[] (Or.inr hx')
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · exact Or.inl (lbStep_net p acc a _ (Or.inl h))
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact Or.inl (lbStep_net p acc x _ (Or.inr rfl))
      · exact Or.inr h

theorem originated_cand {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {nm : Option String × OriginMechanism} (hnm : nm ∈ origination r.config p) {pol : RoutingPolicy}
    (hpol : nm.1.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {y : Route} (hred : Bgp.redistribute r.config p pol nm.2 x = .ok (some y)) :
    ∃ y' ∈ cands, ∃ y1, sourceKey y' = sourceKey y1 ∧ y1.network = y.network ∧
      ∃ nm ∈ origination r.config p, ∃ pol, nm.1.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol nm.2 x = .ok (some y1) := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨name, mech⟩ := nm
  obtain ⟨zs, hzs0⟩ := collect_each horig hnm
  have hzs := hzs0
  simp only [] at hzs hpol
  rw [hpol] at hzs
  simp only [] at hzs
  have hyz : y ∈ zs := collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
    (by simp [hred, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hnm hzs0 hyz
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network p originated hyo
  obtain ⟨y2, hy2, hkey⟩ := evictSameSource_source (rs := localBest p originated ++
      (announced ++ received ++ external).filter (fun x => match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
        | _ => true) ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨y2, hy2, y1, hkey, hy1n, ?_⟩
  obtain ⟨⟨name', mech'⟩, hnm', zs', hzs', hy1'⟩ := mem_collect horig (mem_localBest hy1)
  simp only [] at hzs'
  split at hzs'
  · simp [pure, Except.pure] at hzs'; subst hzs'; simp at hy1'
  · rename_i pol' hpol'
    obtain ⟨x', hx', ws, hws, hy1''⟩ := mem_collect hzs' hy1'
    exact ⟨(name', mech'), hnm', pol', hpol', x', Array.mem_toList_iff.mp hx', mem_ret_toArray hws hy1''⟩

section
variable {N : Network} {P : Prefix} {e0 : Nat} {C0 R0 : Route} {D dA : Nat → Nat}

/-- **An update of `e0`** after one: it selects its own route. -/
theorem live_e0 (H : Hyp N P e0 C0 R0 D dA) (H2 : Hyp2 N P e0 C0 R0 D dA) (i : Fin N.size)
    (he : i.val = e0) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv P e0 C0 D dA k (Y k)) (hready : Ready N.routers[i] (Y i)) :
    Live P (D i) (N.system.update i Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N H.step i Y #[] (by simp)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _, hm1, hm2, hloc⟩ := H.bgp i
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hidx : N.states Y N.routers[i].index = Y i := by
    rw [H.index i]; simp [Network.states, i.isLt]
  -- The connected route is in the main RIB.
  have hC0 : C0 ∈ (Y i).main := by
    obtain ⟨rs, hm, hbase⟩ := hready
    have hin : C0 ∈ rs.filter (!·.nonRouting) :=
      Array.mem_filter.mpr ⟨hbase C0 (H2.C0base i he), by simp [H2.C0nr]⟩
    obtain ⟨y, hy, hyn, hpref⟩ := bestBy_least (key := Rib.mainPreference) hin
    have hy' : y ∈ (Y i).main := by rw [hm]; exact hy
    rcases (hY i).2 y hy' (hyn.trans H.C0net) with hyb | ⟨_, rfl⟩
    · exfalso
      have hnr : y.nonRouting = false := by
        have := (Array.mem_filter.mp (mem_bestBy hy)).2; simpa using this
      have hadm := (hY i).1 y hyb (hyn.trans H.C0net) |>.2.1 hnr
      simp [Rib.morePreferred, Rib.mainPreference, H2.C0admin] at hpref
      omega
    · exact hy'
  obtain ⟨p', hp', nm, hnm, pol, hpol, hred⟩ := H2.redistSome i he
  rw [hp] at hp'; cases hp'
  obtain ⟨y0, hy0, y1, hkey, hy1n, nm1, hnm1, pol1, hpol1, x1, hx1, hred1⟩ :=
    originated_cand hc hnm hpol (by rw [hidx]; exact hC0) hred
  have hx1P : x1.network = P := by rw [← redistribute_network hred1, hy1n, H2.R0net]
  rw [hidx] at hx1
  have hy1R : y1 = R0 := by
    rcases (hY i).2 x1 hx1 hx1P with hxb | ⟨_, rfl⟩
    · have := redistribute_bgpRoute (c := N.routers[i].config) (p := p) (pol := pol1)
        (mech := nm1.2) (good_bgp ((hY i).1 x1 hxb hx1P))
      rw [this] at hred1; cases hred1
    · exact H.redist i he p hp nm1 hnm1 pol1 hpol1 y1 hred1
  subst hy1R
  obtain ⟨a0, ha0, hw0, hrf0⟩ := H2.R0w
  obtain ⟨a0', ha0', _, hpath0⟩ := H.R0bgp
  rw [ha0] at ha0'; cases ha0'
  have hy0P : y0.network = P := by
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this, H2.R0net]
  have hy0R : y0 = y1 := by
    rcases cand_cases H i Y hY hp hc hy0 hy0P with ⟨_, h⟩ | ⟨l, hl, hk, x, hx, hrec⟩
    · exact h
    · exfalso
      obtain ⟨_, b, _, hb, _, _, _, hrf, _⟩ := hrec.path
      have := congrArg (fun q => q.2.1) hkey
      simp [sourceKey, hb, ha0, hrf, hrf0] at this
  subst hy0R
  have hDi : D i = 0 := by rw [he]; exact H.D0
  unfold Live
  rw [show st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (N.states Y N.routers[i].index).bgp cands).2 by rw [← hres]]
  refine ⟨?_, ?_⟩
  · obtain ⟨b0, hb0, hb0n⟩ := selectBgp_nonempty hy0
    exact ⟨b0, hb0, hb0n.trans hy0P⟩
  · refine selectBgp_dominant ⟨y0, hy0, hy0P, a0, ha0, by rw [hpath0]; simp [AsPath.length]⟩ ?_
    intro c hc' hcP hnS s hs' hsP hS igp arr
    have hsR : s = y0 := by
      rcases cand_cases H i Y hY hp hc hs' hsP with ⟨_, h⟩ | ⟨l, hl, hk, x, hx, hrec⟩
      · exact h
      · exfalso
        obtain ⟨_, b, _, hb, hpb, _⟩ := hrec.path
        obtain ⟨as, has, hlen⟩ := hS
        rw [hb] at has; cases has
        rw [hpb, len_cons] at hlen
        omega
    subst hsR
    rcases cand_cases H i Y hY hp hc hc' hcP with ⟨_, h⟩ | ⟨l, hl, hk, x, hx, hrec⟩
    · subst h
      exact absurd ⟨a0, ha0, by rw [hpath0]; simp [AsPath.length]⟩ hnS
    · obtain ⟨_, bc, _, hbc, _, hwc, _⟩ := hrec.path
      obtain ⟨h1, h2⟩ := prefCmp_weight hbc ha0 (by omega)
      have hl : (Bgp.ribSettings p).localOriginationTieBreaker = .noPreference := hloc
      refine ⟨?_, ?_⟩
      · rw [Bgp.comparePreference_eq_prefCmp _ igp arr c _ (by simp [hl]) (by omega)]; exact h1
      · rw [Bgp.comparePreference_eq_prefCmp _ igp arr _ c (by simp [hl]) (by omega)]; exact h2

end

end FatTreeTrial
