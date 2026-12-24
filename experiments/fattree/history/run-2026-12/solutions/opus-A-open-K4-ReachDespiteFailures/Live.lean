import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# One router's update: when it selects a route for the destination

* `update_mainOk`: after an update, the main RIB holds the router's base routes of distance
  and metric 0 (connected routes), so the next hops on its links resolve.
* `has_of_link`: a router selects a route for the destination after an update that reads a
  neighbor which selects one, over a link where everything it may select for the destination
  is exported and imported with a resolvable next hop.
* `has_of_origin`: the router that originates the destination selects a route for it.
-/

set_option linter.unusedSimpArgs false

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model FatTree Reasoning

/-- The block of networks of the destination. -/
def blk (p : Prefix) : Bool := p == dst

/-- The router selects a BGP route for the destination. -/
def Has (x : RouterState) : Prop := ∃ r ∈ x.bgpBest, r.network = dst ∧ r.protocol ≠ .connected

/-- The main RIB is computed from routes that include the router's base routes. -/
def MainOk (r : Router) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ r.base, c ∈ rs

theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs)
    (hnr : c.nonRouting = false) (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem update_mainOk (N : Network) (hc : N.stepCheck = true) (i : Fin N.size)
    (Y : N.system.States) (x : Input) (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) :
    MainOk N.routers[i] (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N hc i Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  exact ⟨_, hmain, fun c hc => Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hc))))⟩

/-- A base route of distance and metric 0 for a prefix containing `nh`. -/
def connB (r : Router) (nh : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting && c.admin == 0 && c.metric == 0 && !c.nonForwarding &&
    c.network == Prefix.make nh c.network.len

/-- The next hop of `z` resolves through a base route of the router. -/
def resolvedB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => connB r nh
  | _ => true

theorem resolvedIn_of {r : Router} {x : RouterState} (h : MainOk r x) {z : Route}
    (hz : resolvedB r z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold resolvedIn
  unfold resolvedB at hz
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [connB, Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hz
    obtain ⟨j, hj, ⟨⟨⟨⟨hnr, ha⟩, hm⟩, hf⟩, hnet⟩⟩ := hz
    obtain ⟨rs, hrs, hsub⟩ := h
    rw [hrs]
    have hres := resolvable_mainRib (mem_mainRib_zero (hsub _ (Array.getElem_mem hj)) hnr ha hm)
      hf (ip := nh) r.base[j].network.len.isLt hnet
    simp [hres]
  · rfl

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  simp only [pure, Except.pure, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i o ho
      split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h
        subst h
        rw [Policy.process_protocol ho]
        rfl
      · cases h

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y)) : y.protocol ≠ .connected := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure, bind, Except.bind] at h
  | some attrs =>
    cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs with
    | true => simp [hb, hc, pure, Except.pure, bind, Except.bind] at h
    | false =>
      cases hn : x.nextHopIp? with
      | none => simp [hb, hc, hn, pure, Except.pure, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw] at h
      | some nh =>
        simp only [hb, hc, hn, pure, Except.pure, bind, Except.bind,
          Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · simp only [Except.ok.injEq, Option.some.injEq] at h
          subst h
          split <;> simp
        · split at h
          · cases h
          · rename_i o ho
            simp only [Except.ok.injEq] at h
            split at h
            · simp only [Option.some.injEq] at h
              subst h
              rw [Policy.process_protocol ho]
              split <;> simp
            · cases h

/-- No announcement or aggregate of the router is for the destination. -/
def noDstOrigB (r : Router) : Bool :=
  r.announcements.all (fun a => a.network != dst) &&
  match r.bgp with
  | some p => p.aggregates.all (·.network != dst)
  | none => true

/-- The candidates for the destination are not connected routes. -/
theorem cands_protocol {net : Array Router} {r : Router} {p : BgpProcess} (hp : r.bgp = some p)
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hno : noDstOrigB r = true) {y : Route} (hy : y ∈ cands) (hyn : y.network = dst) :
    y.protocol ≠ .connected := by
  simp only [noDstOrigB, hp, Bool.and_eq_true, Array.all_eq_true', bne_iff_ne, ne_eq] at hno
  obtain ⟨hann, hagg⟩ := hno
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hr⟩ | ⟨a, ha, hr⟩ |
      ⟨l, _, k, _, xs, _, x, _, hr⟩ | ⟨a, _, e, _, hr⟩ | ⟨ys, hys, hy'⟩
  · rw [redistribute_protocol hr]; simp
  · exact absurd (hyn ▸ (announcementRoute_network hr).symm) (hann a ha)
  · exact importRoute_protocol hr
  · exact importRoute_protocol hr
  · obtain ⟨a, ha, hn⟩ := aggregateRoutes_network hys y hy'
    exact absurd (hyn ▸ hn.symm) (hagg a ha)

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths (`exports_mem`, without asking the route to be active). -/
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

/-- The check on a link `l` of router `r`: the sender `k` sends without add-path and
advertises inactive routes, and every route of `Uk` for the destination is exported over `l`
and imported by `r` with a next hop that resolves through a base route of `r`. -/
def linkOkB (net : Array Router) (r : Router) (l : BgpLink) (Uk : Array Route) : Bool :=
  r.bgp.isSome &&
  match net[l.sender]? with
  | some k =>
    k.bgp.isSome && !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    Uk.all fun x => !blk x.network || x.protocol == .connected ||
      (match Bgp.exportRoute k.config l.session.reverse x with
        | .ok (some y) => (match Bgp.importRoute r.config l.session y with
          | .ok (some z) => resolvedB r z
          | _ => false)
        | _ => false)
  | none => false

theorem states_eq (N : Network) (Y : Fin N.size → RouterState) {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  unfold Network.states; simp [hk]

/-- **A route for the destination crosses a link.** -/
theorem has_of_link (N : Network) (hc : N.stepCheck = true) (U : Nat → Array Route)
    (i : Fin N.size) (hidx : N.routers[i].index = i.val) (Y : N.system.States) (x : Input)
    (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true)
    {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) (hj : l.sender < N.size)
    (hblk : KeepsBlock blk (U l.sender) (Y ⟨l.sender, hj⟩)) (hhas : Has (Y ⟨l.sender, hj⟩))
    (hmain : MainOk N.routers[i] (Y i))
    (hcheck : linkOkB N.routers N.routers[i] l (U l.sender) = true)
    (hno : noDstOrigB N.routers[i] = true) :
    Has (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N hc i Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  simp only [linkOkB, Bool.and_eq_true, Option.isSome_iff_exists] at hcheck
  obtain ⟨⟨p, hp⟩, hcheck⟩ := hcheck
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hj
  rw [hk] at hcheck
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists,
    Array.all_eq_true'] at hcheck
  obtain ⟨⟨⟨⟨kp, hkp⟩, hadd⟩, hadv⟩, hall⟩ := hcheck
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨r0, hr0, hr0n, hr0p⟩ := hhas
  have hr0U : r0 ∈ U l.sender :=
    (Every.ofKeeps hblk).2.2.1 r0 hr0 (by show blk r0.network = true; simp [blk, hr0n])
  have h1 := hall r0 hr0U
  simp only [blk, hr0n, bne_self_eq_false, Bool.not_true, Bool.false_or,
    beq_false_of_ne hr0p] at h1
  have hY : N.states Y l.sender = Y ⟨l.sender, hj⟩ := states_eq N Y hj
  rw [hY] at hxs
  split at h1
  · rename_i y hy
    split at h1
    · rename_i z hz
      have hyx := exports_mem' hxs hkp hadd hadv hr0 hy
      have hown : N.states Y N.routers[i].index = Y i := by rw [hidx]; exact states_eq N Y i.isLt
      have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
        rw [hown]; exact resolvedIn_of hmain h1
      obtain ⟨c, hc, hck⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs (by rw [hY]; exact hxs)
        y hyx z hz hres
      have hcn : c.network = dst := by
        have : c.network = z.network := congrArg Prod.fst hck
        rw [this, (importRoute_network hz).1, (exportRoute_network hy).1, hr0n]
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
        (old := (N.states Y N.routers[i].index).bgp) hc
      refine ⟨b, ?_, hbn.trans hcn, cands_protocol hp hcands hno (mem_selectBgp (Or.inr hb))
        (hbn.trans hcn)⟩
      have : st.bgpBest = (selectBgp (Bgp.ribSettings p)
          (Rib.ofRoutes (N.states Y N.routers[i].index).main)
          (N.states Y N.routers[i].index).bgp cands).2 := congrArg Prod.snd hsel
      rw [this]; exact hb
    · cases h1
  · cases h1

theorem foldl_network {x : Route} (f : Array Route → Route → Array Route)
    (hf : ∀ acc r, (∃ y ∈ f acc r, y.network = r.network) ∧
      ∀ w ∈ acc, ∃ y ∈ f acc r, y.network = w.network) :
    ∀ (l : List Route) acc, (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    rcases h with h | ⟨w, hw, hwn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (hf acc x).1)
      · exact ih _ (Or.inl h)
    · obtain ⟨y, hy, hyn⟩ := (hf acc a).2 w hw
      exact ih _ (Or.inr ⟨y, hy, hyn.trans hwn⟩)

/-- `localBest` keeps a route of each network. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_network _ ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc r
  dsimp only
  split
  · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun w hw => ⟨w, Array.mem_push_of_mem _ hw, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hil, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    have hnet : acc[i].network = r.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
    split
    · simp only [Array.set!_eq_setIfInBounds]
      refine ⟨⟨r, Array.mem_setIfInBounds hil, rfl⟩, fun w hw => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hw
      by_cases hij : i = j
      · subst hij
        exact ⟨r, Array.mem_setIfInBounds hil, hnet.symm⟩
      · refine ⟨acc[j], ?_, rfl⟩
        rw [← Array.getElem_setIfInBounds_ne (a := r) hj hij]
        exact Array.getElem_mem _
    · exact ⟨⟨acc[i], Array.getElem_mem hil, hnet⟩, fun w hw => ⟨w, hw, rfl⟩⟩


/-- The check that router `r` originates the destination from one of its base routes of
distance and metric 0. -/
def origOkB (r : Router) : Bool :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => r.base.any fun c => !c.nonRouting && c.admin == 0 && c.metric == 0 &&
        blk c.network && (match Bgp.redistribute r.config p pol mech c with
          | .ok (some _) => true
          | _ => false)
    | none => false
  | none => false

/-- **The origin selects a route for the destination.** -/
theorem has_of_origin (N : Network) (hc : N.stepCheck = true)
    (i : Fin N.size) (hidx : N.routers[i].index = i.val) (Y : N.system.States) (x : Input)
    (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true)
    (hmain : MainOk N.routers[i] (Y i)) (hcheck : origOkB N.routers[i] = true)
    (hno : noDstOrigB N.routers[i] = true) :
    Has (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N hc i Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  unfold origOkB at hcheck
  split at hcheck
  case h_2 => cases hcheck
  rename_i p hp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hown : N.states Y N.routers[i].index = Y i := by rw [hidx]; exact states_eq N Y i.isLt
  simp only [List.any_eq_true] at hcheck
  obtain ⟨⟨name, mech⟩, hnm, hcheck⟩ := hcheck
  split at hcheck
  case h_2 => cases hcheck
  rename_i pol hpol
  simp only [Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcheck
  obtain ⟨j, hj, ⟨⟨⟨⟨hnr, ha⟩, hm⟩, hb⟩, hred⟩⟩ := hcheck
  split at hred
  case h_2 => cases hred
  rename_i y hy
  have hcm : N.routers[i].base[j] ∈ (N.states Y N.routers[i].index).main := by
    rw [hown]
    obtain ⟨rs, hrs, hsub⟩ := hmain
    rw [hrs]
    exact mem_mainRib_zero (hsub _ (Array.getElem_mem hj)) hnr ha hm
  have hcands0 := hcands
  unfold Router.bgpCandidates at hcands
  obtain ⟨originated, horig, h⟩ := bind_ok hcands
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  have hnm' : (name, mech) ∈ (if N.routers[i].config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hyo : y ∈ originated := by
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := N.routers[i].base[j]) (zs := #[y])
      (Array.mem_toList_iff.mpr hcm) (by
        have hy' : Bgp.redistribute N.routers[(i : Nat)].config p pol mech
          N.routers[(i : Nat)].base[j] = .ok (some y) := hy
        simp [hy', bind, Except.bind, pure, Except.pure])
      (by simp)
  obtain ⟨y', hy', hy'n⟩ := localBest_network (p := p) hyo
  have hyn : y.network = dst := by
    rw [redistribute_network hy]; simpa [blk] using hb
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy'))
  rw [← h] at hsel
  obtain ⟨b, hb', hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (old := (N.states Y N.routers[i].index).bgp) hc
  have hbn' : b.network = dst := by
    rw [hbn, show c.network = y'.network from congrArg Prod.fst hck, hy'n, hyn]
  have hbc : b ∈ cands := by rw [← h]; exact mem_selectBgp (Or.inr hb')
  refine ⟨b, ?_, hbn', cands_protocol hp hcands0 hno hbc hbn'⟩
  have := congrArg Prod.snd hsel
  simp only at this
  rw [this]; exact hb'

end FatTreeTrial
