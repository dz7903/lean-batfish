import experiments.fattree.runs.trial.Vcs
import experiments.fattree.runs.trial.Lemmas

/-!
# The invariant and the converged predicates, router by router

Facts about the network that mention no route are checked by `native_decide` (`routerOk`,
`hostsOk`). The routes enter through the interfaces `Iface` and the link conditions of `Vcs`.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-! ## Facts about the network, by computation -/

/-- The block: the destination prefix. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

theorem inBlock_iff {r : Route} : InBlock blk r ↔ r.network = FatTree.dst := by
  simp [InBlock, blk]

theorem hsize : network.size = 20 := by native_decide

/-- The checks on a BGP link `l` of router `v`. -/
def linkOk (v : Nat) (l : BgpLink) : Bool :=
  decide (l.sender < 20) && l.sender != v && !l.session.reverse.additionalPaths &&
  l.session.reverse.advertiseInactive &&
  l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network)

/-- The checks on router `v`: its processes, tables and links, none of which mentions a route
of the destination except `edge0_0`'s connected route. -/
def routerOk (v : Nat) (r : Router) : Bool :=
  r.index == v && r.config.exportBgpFromBgpRib &&
  (match r.bgp with
   | some p => !(Bgp.ribSettings p).multipath && p.aggregates.all (outsideB blk ·.network) &&
       (v != 12 || (p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
         p.independentNetworkPolicy.isNone))
   | none => false) &&
  r.announcements.isEmpty && r.externalPeers.isEmpty &&
  r.conditionalStatics.all (outsideB blk ·.network) &&
  r.vrf.generatedRoutes.all (outsideB blk ·.network) &&
  r.ospfLocal.all (outsideB blk ·.network) && r.isisLocal1.all (outsideB blk ·.network) &&
  r.isisLocal2.all (outsideB blk ·.network) &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty && fwdRouterB r &&
  r.bgpLinks.all (linkOk v) &&
  r.base.all (fun y => !blk y.network ||
    (v == 12 && y.protocol == .connected && y.bgp.isNone && !y.generated)) &&
  r.bgpLinks.all (fun l => r.base.any fun c =>
    c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ && !c.nonRouting) &&
  r.bgpLinks.all (fun l => r.bgpLinks.all fun l' =>
    (l.sender == l'.sender) == (l.session.remoteIp == l'.session.remoteIp)) &&
  (v != 12 || r.base.any fun c => blk c.network && !c.nonRouting)

theorem router_ok : ∀ v : Fin network.size, routerOk v network.routers[v] = true := by
  native_decide

/-- Router `v`'s configuration is the snapshot's `v`-th. -/
def hostOk (v : Nat) : Bool :=
  if h : v < snapshot.configs.size then
    uniqueHost snapshot snapshot.configs[v].hostname &&
      network.routers[v]!.config.hostname == snapshot.configs[v].hostname
  else false

theorem hosts_ok : ∀ v : Fin network.size, hostOk v = true := by native_decide

theorem cfg_eq (v : Fin network.size) : network.routers[v].config = configAt snapshot v := by
  have h := hosts_ok v
  unfold hostOk at h
  split at h
  · rename_i hj
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [configAt_eq, getElem!_pos snapshot.configs v.val hj]
    refine config_eq_of_hostname snapshot (config_mem_of_ofSnapshot snapshot (m := fun _ => true) v)
      hj h.1 ?_
    have := h.2
    rwa [getElem!_pos network.routers v.val v.isLt] at this
  · cases h

/-- The router at index `w`, for `w < 20`. -/
theorem lt_size {w : Nat} (h : w < 20) : w < network.size := hsize ▸ h

theorem states_eq (Y : Fin network.size → RouterState) (w : Fin network.size) :
    network.states Y w.val = Y w := by
  simp [Network.states, w.isLt]

/-! ## The link conditions, link by link -/

theorem getElem!_routers (v : Fin network.size) : network.routers[v.val]! = network.routers[v] :=
  getElem!_pos network.routers v.val v.isLt

theorem mem_links_aux {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {s : LinkSpec Label}
    (hs : s ∈ (let base : LinkSpec Label :=
        { sender := l.sender, receiver := v.val, session := l.session,
          label := (dist l.sender, dist v.val, 0) }
      [base] ++
      (if dist v.val = dist l.sender + 1 then [{ base with label := (dist l.sender, dist v.val, 1) }]
        else []) ++
      (if l.sender = 12 then [{ base with main := true, label := (0, dist v.val, 2) }] else []))) :
    s ∈ table.links := by
  simp only [table, links, List.mem_flatMap, List.mem_range]
  refine ⟨v.val, hsize ▸ v.isLt, l, ?_, hs⟩
  rw [getElem!_routers]
  exact Array.mem_toList_iff.mpr hl

theorem mem_links0 {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    (⟨l.sender, v.val, l.session, false, (dist l.sender, dist v.val, 0)⟩ : LinkSpec Label) ∈
      table.links :=
  mem_links_aux hl (by simp)

theorem mem_links1 {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hd : dist v.val = dist l.sender + 1) :
    (⟨l.sender, v.val, l.session, false, (dist l.sender, dist v.val, 1)⟩ : LinkSpec Label) ∈
      table.links :=
  mem_links_aux hl (by simp [hd])

theorem mem_links2 {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (h12 : l.sender = 12) :
    (⟨l.sender, v.val, l.session, true, (0, dist v.val, 2)⟩ : LinkSpec Label) ∈ table.links :=
  mem_links_aux hl (by simp [h12])

/-- The invariant over a link. -/
theorem vc_inv {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {x : Route} (hn : x.network = FatTree.dst) (hx : Pre (dist l.sender, dist v, 0) x) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
      (fun o => ∀ z, o = some z → Iface (dist v) z ∧ z.protocol = .bgp ∧
        (z.bgp.getD {}).receivedFrom = .ip l.session.remoteIp) (fun _ => True) :=
  links_ok _ (mem_links0 hl) x (fun p hp => by cases hp; exact hn) hx

/-- The delivery over a link one step away from `edge0_0`. -/
theorem vc_deliver {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hd : dist v = dist l.sender + 1)
    {x : Route} (hn : x.network = FatTree.dst) (hx : Pre (dist l.sender, dist v, 1) x) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
      (fun o => ∃ z, o = some z ∧ Short (dist v) z ∧
        (z.bgp.getD {}).receivedFrom = .ip l.session.remoteIp ∧ z.nextHop = .ip l.session.remoteIp)
      (fun _ => False) :=
  links_ok _ (mem_links1 hl hd) x (fun p hp => by cases hp; exact hn) hx

/-- The direct export of `edge0_0`'s connected route. -/
theorem vc_main {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (h12 : l.sender = 12)
    {x : Route} (hn : x.network = FatTree.dst) (hx : Conn x) :
    Triple (transferMain (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
      (fun o => ∀ z, o = some z → Short (dist v) z ∧
        (z.bgp.getD {}).receivedFrom = .ip l.session.remoteIp) (fun _ => True) :=
  links_ok _ (mem_links2 hl h12) x (fun p hp => by cases hp; exact hn) hx

/-! ## What the checks say -/

/-- The facts `routerOk` checks, as propositions. -/
structure RFacts (v : Fin network.size) (r : Router) : Prop where
  index : r.index = v.val
  ebgpRib : r.config.exportBgpFromBgpRib = true
  bgp : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
    p.aggregates.all (outsideB blk ·.network) = true ∧
    (v.val = 12 → p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
      p.independentNetworkPolicy = none)
  ann : r.announcements.isEmpty = true
  ext : r.externalPeers.isEmpty = true
  statics : r.conditionalStatics.all (outsideB blk ·.network) = true
  gens : r.vrf.generatedRoutes.all (outsideB blk ·.network) = true
  ospfLocal : r.ospfLocal.all (outsideB blk ·.network) = true
  isis1 : r.isisLocal1.all (outsideB blk ·.network) = true
  isis2 : r.isisLocal2.all (outsideB blk ·.network) = true
  ospf : r.ospf = none
  isis : r.isis = none
  ospfLinks : r.ospfLinks.isEmpty = true
  isisLinks : r.isisLinks.isEmpty = true
  fwd : fwdRouterB r = true
  links : ∀ l ∈ r.bgpLinks, linkOk v l = true
  base : ∀ y ∈ r.base, blk y.network = true → v.val = 12 ∧ Conn y
  res : ∀ l ∈ r.bgpLinks, ∃ c ∈ r.base,
    c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧ c.nonRouting = false
  ips : ∀ l ∈ r.bgpLinks, ∀ l' ∈ r.bgpLinks,
    (l.sender = l'.sender ↔ l.session.remoteIp = l'.session.remoteIp)
  conn : v.val = 12 → ∃ c ∈ r.base, c.network = FatTree.dst ∧ c.nonRouting = false

theorem facts (v : Fin network.size) : RFacts v network.routers[v] := by
  have h := router_ok v
  simp only [routerOk, Bool.and_eq_true, beq_iff_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10, by simpa using h11, by simpa using h12, h13, h14,
    h15, Array.all_eq_true'.mp h16, ?_, ?_, ?_, ?_⟩
  · revert h3
    split
    · rename_i p hp
      intro h3
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq,
        beq_iff_eq, Option.isNone_iff_eq_none] at h3
      refine ⟨p, hp, h3.1.1, h3.1.2, fun h12 => ?_⟩
      rcases h3.2 with h | h
      · exact absurd h12 h
      · exact h
    · intro h; cases h
  · intro y hy hb
    have := (Array.all_eq_true'.mp h17) y hy
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · intro l hl
    have := (Array.all_eq_true'.mp h18) l hl
    simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    exact this
  · intro l hl l' hl'
    have := (Array.all_eq_true'.mp ((Array.all_eq_true'.mp h19) l hl)) l' hl'
    have h2 := Bool.eq_iff_iff.mp (beq_iff_eq.mp this)
    simp only [beq_iff_eq] at h2
    exact h2
  · intro h12
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Array.any_eq_true', Bool.and_eq_true,
      Bool.not_eq_true'] at h20
    rcases h20 with h | ⟨c, hc, hb, hn⟩
    · exact absurd h12 h
    · exact ⟨c, hc, by simpa [blk] using hb, hn⟩

theorem link_facts {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size ∧ l.sender ≠ v.val ∧ l.session.reverse.additionalPaths = false ∧
      l.session.reverse.advertiseInactive = true ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) = true := by
  have := (facts v).links l hl
  simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at this
  exact ⟨lt_size this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

theorem sender_router {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    k = network.routers[(⟨l.sender, (link_facts hl).1⟩ : Fin network.size)] := by
  rw [getElem?_pos network.routers l.sender (link_facts hl).1] at hk
  exact (Option.some.inj hk).symm

/-! ## Interfaces -/

theorem dist_zero {w : Nat} (h : dist w = 0) : w = 12 := by
  unfold dist at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> omega

theorem dist_pos {w : Nat} (h : w ≠ 12) : 1 ≤ dist w := by
  unfold dist
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem dist_le (w : Nat) : dist w ≤ 4 := by
  unfold dist
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem dist_12 : dist 12 = 0 := rfl

theorem iface_bgp {D : Nat} (hD : 1 ≤ D) {x : Route} (h : Iface D x) : x.isBgpRoute = true := by
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  obtain ⟨_, hg, a, ha, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem own_bgp {x : Route} (h : Own x) : x.isBgpRoute = true := by
  obtain ⟨_, _, hg, a, ha, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem iface_local {D : Nat} (hD : 1 ≤ D) {x : Route} (h : Iface D x) :
    (x.bgp.getD {}).isTrackableLocal = false := by
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  obtain ⟨_, _, a, ha, h⟩ := h
  simp [ha, BgpAttrs.isTrackableLocal, h.2.2.1]

theorem pre0_of {d dv : Nat} {x : Route} (h : Iface d x) (hb : x.bgp ≠ none) :
    Pre (d, dv, 0) x := by
  cases d with
  | zero =>
    rcases h with h | h
    · exact absurd h.2.1 hb
    · simpa [Pre] using h
  | succ d => simpa [Pre] using h

theorem pre1_of {d dv : Nat} {x : Route} (h : Short d x) (hb : x.bgp ≠ none) :
    Pre (d, dv, 1) x := by
  cases d with
  | zero =>
    rcases h.1 with h | h
    · exact absurd h.2.1 hb
    · simpa [Pre] using h
  | succ d => simpa [Pre] using h

theorem short0 {x : Route} (h : Iface 0 x) : Short 0 x := by
  refine ⟨h, ?_⟩
  rcases h with h | ⟨_, _, _, a, ha, hl, _⟩
  · simp [h.2.1, AsPath.length]
  · simp [ha, hl]

/-! ## The invariant -/

/-- The invariant of router `v`: it keeps the destination in its interface, and all its routes
are usable for forwarding. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop :=
  KeepsBlockP blk (Iface (dist v)) x ∧ AllFwd x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy
  simp [RouterState.routes] at hy

theorem inv_empty (v : Fin network.size) : Inv v {} := ⟨keepsBlockP_empty, allFwd_empty⟩

/-- What a neighbor sends of a route of its interface fits the receiver's interface. -/
theorem send_inv {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route}
    (hx : Iface (dist l.sender) x) (hin : InBlock blk x) :
    SendFitsP blk (Iface (dist v)) k l.session.reverse network.routers[v].config l.session x := by
  have hn := inBlock_iff.mp hin
  rw [cfg_eq v]
  refine sendFitsP_of_main (cu := configAt snapshot l.sender)
    (by rw [sender_router hl hk, cfg_eq]) ?_ ?_
  · by_cases hb : x.bgp = none
    · exact triple_bgp_none hb
    · exact triple_mono (vc_inv hl hn (pre0_of hx hb)) fun o h z hz => (h z hz).1
  · intro hnb
    by_cases h12 : l.sender = 12
    · rw [h12, dist_12] at hx
      rcases hx with hx | hx
      · refine ⟨hx.2.2, ?_⟩
        exact triple_mono (vc_main hl h12 hn hx) fun o h z hz => (h z hz).1.1
      · rw [own_bgp hx] at hnb; cases hnb
    · rw [iface_bgp (dist_pos h12) hx] at hnb; cases hnb

/-- Only `edge0_0` originates a route for the destination, and it is its own route. -/
theorem origin_redist (v : Fin network.size) {p : BgpProcess}
    (hp : network.routers[v.val].bgp = some p) {name : Option String} {mech : OriginMechanism}
    (hmem : (name, mech) ∈ bgpOrigination network.routers[v.val].config p) {pol : RoutingPolicy}
    (hpol : name.bind network.routers[v.val].config.routingPolicies.find? = some pol)
    {x : Route} (hx : Iface (dist v.val) x) (hin : InBlock blk x) {y : Route}
    (hy : Bgp.redistribute network.routers[v.val].config p pol mech x = .ok (some y)) :
    v.val = 12 ∧ Own y := by
  have F := facts v
  simp only [Fin.getElem_fin] at F
  obtain ⟨p', hp', _, _, h12p⟩ := F.bgp
  rw [hp] at hp'; cases hp'
  by_cases h12 : v.val = 12
  · have hd : dist v.val = 0 := by rw [h12]; rfl
    rw [hd] at hx
    rcases hx with hx | hx
    · obtain ⟨hrp, hnp⟩ := h12p h12
      simp only [bgpOrigination, F.ebgpRib, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hrp] at hpol
        have hcfg : network.routers[v.val].config = configAt snapshot 12 := by
          have := cfg_eq v
          simp only [Fin.getElem_fin] at this
          rw [this, h12]
        rw [hcfg] at hpol hy
        have ht := redist_vc p x (inBlock_iff.mp hin) hx
        simp only [Option.bind_some] at hpol
        rw [hpol, Option.get!_some] at ht
        obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok ht
        rw [ho] at hy
        cases hy
        exact ⟨h12, hz⟩
      · rw [hnp] at hpol; cases hpol
    · rw [redistribute_bgp (own_bgp hx)] at hy; cases hy
  · rw [redistribute_bgp (iface_bgp (dist_pos h12) hx)] at hy; cases hy

/-- The conditions of `step_blockP` on each router. -/
theorem block_router (v : Fin network.size) :
    BlockRouterP network blk (fun i => Iface (dist i)) (fun _ _ _ => False) network.routers[v] := by
  have F := facts v
  simp only [Fin.getElem_fin] at F ⊢
  obtain ⟨p, hp, hmp, hagg, h12p⟩ := F.bgp
  have hidx := F.index
  refine ⟨?_, F.statics, F.gens, F.ospfLocal, F.isis1, F.isis2, ?_, ?_, ?_⟩
  · intro y hy hin
    obtain ⟨h12, hc⟩ := F.base y hy hin
    simp only [hidx]
    rw [h12]
    exact (Or.inl hc : Iface 0 y)
  · simp [OspfOwnP, F.ospf]
  · simp [IsisOwnP, F.isis]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Array.isEmpty_iff.mp F.ann]
    · intro p' hp'
      rw [hp] at hp'; cases hp'; exact hagg
    · intro p' hp' name mech hmem pol hpol x hx hin
      rw [hp] at hp'; cases hp'
      simp only [hidx] at hx ⊢
      intro y hy _
      obtain ⟨h12, hy⟩ := origin_redist v hp hmem hpol hx hin hy
      rw [h12]
      exact (Or.inr hy : Iface 0 y)
    · intro ip s hs
      simp [Array.isEmpty_iff.mp F.ext] at hs
    · intro l hl k hk
      exact (link_facts hl).2.2.1
    · intro l hl k hk
      exact (link_facts hl).2.2.2.2
    · intro l hl k hk x hx hin
      simp only [hidx]
      exact send_inv hl hk hx hin

theorem allFwd_states (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).2
  · exact allFwd_empty

/-- **Updates keep the invariant.** -/
theorem inv_step (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) #[] = .ok st) : Inv v st := by
  have F := facts v
  simp only [Fin.getElem_fin] at F h ⊢
  have hidx := F.index
  refine ⟨?_, step_fwd h F.fwd (allFwd_states Y hY) (by simp)⟩
  have := step_blockP (block := blk) (P := fun i => Iface (dist i)) (M := fun _ _ _ => False) h
    (block_router v) ?_ (by simp) ?_ ?_ ?_
  · simpa [hidx] using this
  · simp only [hidx, states_eq]; exact (hY v).1
  · intro l hl; simp [Array.isEmpty_iff.mp F.ospfLinks] at hl
  · intro l hl; simp [Array.isEmpty_iff.mp F.isisLinks] at hl
  · intro l hl
    have := states_eq Y ⟨l.sender, (link_facts hl).1⟩
    simp only at this
    rw [this]
    exact (hY _).1

end FatTree.Plain.K4.Sol
