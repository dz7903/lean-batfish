import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.runs.trial.E00
import experiments.fattree.runs.trial.Dom
import experiments.fattree.runs.trial.Links0
import experiments.fattree.runs.trial.Links1
import experiments.fattree.runs.trial.Links2

/-!
# The CB-graph of the fat tree and its verification conditions
-/

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory Std.WP

abbrev n : Nat := network.size

/-! ## Basic facts -/

theorem getElem_fin (N : Network) (i : Fin N.size) : N.routers[i] = N.routers[i.val]! := by
  rw [getElem!_pos N.routers i.val i.isLt]; rfl

theorem mem_getElem! (N : Network) (v : Nat) (h : v < N.size) : N.routers[v]! ∈ N.routers := by
  rw [getElem!_pos N.routers v h]; exact Array.getElem_mem _

theorem R_mem (v : Nat) (h : v < n) : R v ∈ network.routers := mem_getElem! network v h

theorem inj_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, h, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (hab ▸ List.mem_map_of_mem h2) h.1
    · subst h2; exact absurd (hab.symm ▸ List.mem_map_of_mem h1) h.1
    · exact inj_of_nodup_map h.2 h1 h2 hab

theorem chk (i : Nat) (hi : i < n) :
    cProc i = true ∧ cLinks i = true ∧ cConn i = true ∧ cBase i = true ∧
      cHost i = true ∧ cDist i = true := by
  have h : cAll i = true := List.all_eq_true.mp cAll_range i
    (List.mem_range.mpr (by have := size_eq; unfold n at hi; omega))
  simp only [cAll, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem index_eq (i : Nat) (hi : i < n) : (R i).index = i := by
  have h := (chk i hi).1
  simp only [cProc, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1

theorem cfg_eq (i : Nat) (hi : i < n) : (R i).config = configAt snapshot i := by
  have h := (chk i hi).2.2.2.2.1
  simp only [cHost, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hlt, hname⟩, hu⟩ := h
  rw [getElem!_pos snapshot.configs i hlt] at hname hu
  have hmem : (R i).config ∈ snapshot.configs := by
    have := config_mem_of_ofSnapshot snapshot (m := fun _ => true) ⟨i, hi⟩
    have h2 := getElem_fin network ⟨i, hi⟩
    unfold R; rw [← h2]; exact this
  rw [configAt_eq, getElem!_pos snapshot.configs i hlt]
  exact config_eq_of_hostname snapshot hmem hlt hu hname

/-- What the links of router `i` satisfy. -/
theorem links_ok (i : Nat) (hi : i < n) {l : BgpLink} (hl : l ∈ (R i).bgpLinks) :
    l.sender < n ∧ l.sender ≠ i ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
    l.session.reverse.advertiseInactive = true ∧ (R l.sender).bgp.isSome = true := by
  have h := (chk i hi).2.1
  simp only [cLinks, Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq] at h
  have h1 := h.1.1 l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h1
  obtain ⟨⟨⟨⟨⟨hs, hne⟩, hadd⟩, hgen⟩, hadv⟩, hbgp⟩ := h1
  exact ⟨by have := size_eq; unfold n; omega, hne, hadd, Array.all_eq_true'.mpr hgen, hadv, hbgp⟩

theorem links_inj_sender (i : Nat) (hi : i < n) {l l' : BgpLink} (hl : l ∈ (R i).bgpLinks)
    (hl' : l' ∈ (R i).bgpLinks) (h : l.sender = l'.sender) : l = l' := by
  have hc := (chk i hi).2.1
  simp only [cLinks, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact inj_of_nodup_map hc.2 (Array.mem_toList_iff.mpr hl) (Array.mem_toList_iff.mpr hl') h

theorem links_inj_ip (i : Nat) (hi : i < n) {l l' : BgpLink} (hl : l ∈ (R i).bgpLinks)
    (hl' : l' ∈ (R i).bgpLinks) (h : l.session.remoteIp = l'.session.remoteIp) : l = l' := by
  have hc := (chk i hi).2.1
  simp only [cLinks, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact inj_of_nodup_map hc.1.2 (Array.mem_toList_iff.mpr hl) (Array.mem_toList_iff.mpr hl') h

theorem proc_ok (i : Nat) (hi : i < n) :
    (R i).ospf = none ∧ (R i).isis = none ∧ (R i).ospfLinks = #[] ∧
    (R i).isisLinks = #[] ∧ (R i).externalPeers = #[] ∧
    (R i).announcements.all (outsideB block ·.network) = true ∧
    (R i).conditionalStatics.all (outsideB block ·.network) = true ∧
    (R i).vrf.generatedRoutes.all (outsideB block ·.network) = true ∧
    (R i).ospfLocal.all (outsideB block ·.network) = true ∧
    (R i).isisLocal1.all (outsideB block ·.network) = true ∧
    (R i).isisLocal2.all (outsideB block ·.network) = true ∧
    ∃ p, (R i).bgp = some p ∧ p.aggregates.all (outsideB block ·.network) = true ∧
      (Bgp.ribSettings p).multipath = false := by
  have h := (chk i hi).1
  simp only [cProc, Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ho⟩, hi⟩, hol⟩, hil⟩, hext⟩, hann⟩, hst⟩, hgen⟩, hoL⟩, hi1⟩, hi2⟩, hb⟩ := h
  refine ⟨ho, hi, hol, hil, hext, hann, hst, hgen, hoL, hi1, hi2, ?_⟩
  revert hb
  cases (R i).bgp with
  | none => simp
  | some p =>
    intro hb
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact ⟨p, rfl, hb.1, by simp [Bgp.ribSettings, hb.2]⟩

theorem inBlock_iff {r : Route} : InBlock block r ↔ r.network = FatTree.dst := by
  simp [InBlock, block]

theorem base_ok (i : Nat) (hi : i < n) :
    (dist i = 0 → ∀ b ∈ (R i).base, b.network = FatTree.dst → b.bgp = none ∧
      b.generated = false ∧ b.nonRouting = false ∧ b.admin = 0 ∧ b.metric = 0 ∧
      b.protocol = .connected) ∧
    (dist i = 0 → ∃ b ∈ (R i).base, b.network = FatTree.dst) ∧
    (dist i ≠ 0 → (R i).base.all (outsideB block ·.network) = true) := by
  have h := (chk i hi).2.2.2.1
  unfold cBase at h
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  · simp only [hd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Array.all_eq_true',
      Bool.or_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none, Bool.not_eq_true',
      beq_iff_eq] at h
    intro b hb hn
    rcases h.1 b hb with h1 | h1
    · exact absurd hn h1
    · obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h1
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  · simp only [hd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Array.any_eq_true',
      beq_iff_eq] at h
    exact h.2
  · simpa [hd] using h

theorem dist_zero (i : Nat) (hi : i < n) : dist i = 0 ↔ i = 108 := by
  have h := (chk i hi).2.2.2.2.2
  simp only [cDist, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  have h1 := h.1
  by_cases ha : dist i = 0 <;> by_cases hb : i = 108 <;> simp_all

theorem conn_ok (i : Nat) (hi : i < n) {l : BgpLink} (hl : l ∈ (R i).bgpLinks) :
    ∃ b ∈ (R i).base, b.nonRouting = false ∧ b.nonForwarding = false ∧ b.admin = 0 ∧
      b.metric = 0 ∧ b.network = Prefix.make l.session.remoteIp b.network.len := by
  have h := (chk i hi).2.2.1
  simp only [cConn, Array.all_eq_true', Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  obtain ⟨b, hb, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩ := h l hl
  exact ⟨b, hb, h1, h2, h3, h4, h5⟩

/-! ## The link tables hold every link -/

theorem mem_allSpecs (i : Nat) (hi : i < n) {l : BgpLink} (hl : l ∈ (R i).bgpLinks) :
    ({ sender := l.sender, receiver := i, session := l.session,
       label := (dist l.sender, dist i) } : LinkSpec (Nat × Nat)) ∈ table0.links := by
  rw [show table0.links = allSpecs by unfold table0; dsimp only]
  unfold allSpecs
  rw [List.mem_flatMap]
  refine ⟨R i, Array.mem_toList_iff.mpr (R_mem i hi), ?_⟩
  rw [List.mem_map]
  exact ⟨l, Array.mem_toList_iff.mpr hl, by rw [index_eq i hi]⟩

theorem mem_mainSpecs (i : Nat) (hi : i < n) {l : BgpLink} (hl : l ∈ (R i).bgpLinks)
    (hd : dist l.sender = 0) :
    ({ sender := l.sender, receiver := i, session := l.session, main := true,
       label := (0, dist i) } : LinkSpec (Nat × Nat)) ∈ table2.links := by
  rw [show table2.links = mainSpecs by unfold table2; dsimp only]
  unfold mainSpecs
  rw [List.mem_flatMap]
  refine ⟨R i, Array.mem_toList_iff.mpr (R_mem i hi), ?_⟩
  rw [List.mem_map]
  exact ⟨l, List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hl, by simp [hd]⟩, by rw [index_eq i hi]⟩

theorem mem_treeSpecs (i : Nat) (hi : i < n) {l : BgpLink} (hl : parentLink (R i) = some l) :
    ({ sender := l.sender, receiver := i, session := l.session,
       label := (dist l.sender, dist i) } : LinkSpec (Nat × Nat)) ∈ table1.links := by
  rw [show table1.links = treeSpecs by unfold table1; dsimp only]
  unfold treeSpecs
  rw [List.mem_filterMap]
  refine ⟨R i, Array.mem_toList_iff.mpr (R_mem i hi), ?_⟩
  rw [hl, Option.map_some, index_eq i hi]

theorem parentLink_spec {v : Router} {l : BgpLink} (h : parentLink v = some l) :
    l ∈ v.bgpLinks ∧ dist l.sender + 1 = dist v.index := by
  unfold parentLink at h
  refine ⟨Array.mem_of_find?_eq_some h, ?_⟩
  have := Array.find?_some h
  simpa using this

/-! ## What a link carries -/

theorem vc0 (i : Nat) (hi : i < n) {l : BgpLink} (hl : l ∈ (R i).bgpLinks) (r : Route)
    (hn : r.network = FatTree.dst) (hx : Iface (dist l.sender) r) (hb : ∃ a, r.bgp = some a) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot i) l.session r) True
      (fun o => ∀ z, o = some z → Iface (dist i) z ∧ rf z = some (.ip l.session.remoteIp))
      (fun _ => True) := by
  have h := links0 _ (mem_allSpecs i hi hl)
  unfold LinkTable.Vc table0 at h
  dsimp only [xfer] at h
  exact h r (fun p hp => by cases hp; exact hn) ⟨hx, hb⟩

theorem vc2 (i : Nat) (hi : i < n) {l : BgpLink} (hl : l ∈ (R i).bgpLinks)
    (hd : dist l.sender = 0) (r : Route) (hn : r.network = FatTree.dst) (hb : r.bgp = none)
    (hg : r.generated = false) :
    Triple (transferMain (configAt snapshot l.sender) (configAt snapshot i) l.session r) True
      (fun o => ∀ z, o = some z → Iface (dist i) z ∧ len z = dist i ∧
        rf z = some (.ip l.session.remoteIp))
      (fun _ => True) := by
  have h := links2 _ (mem_mainSpecs i hi hl hd)
  unfold LinkTable.Vc table2 at h
  dsimp only [xfer] at h
  exact h r (fun p hp => by cases hp; exact hn) ⟨hb, hg⟩

theorem vc1 (i : Nat) (hi : i < n) {l : BgpLink} (hl : parentLink (R i) = some l) (r : Route)
    (hn : r.network = FatTree.dst) (hx : Iface (dist l.sender) r) (hlen : len r = dist l.sender)
    (hre : if dist l.sender = 0 then True else
      (reD (dist l.sender)).find (r.bgp.getD {}).asPath.render = true)
    (hb : ∃ a, r.bgp = some a) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot i) l.session r) True
      (fun o => ∃ z, o = some z ∧ Deliv (dist i) z ∧ rf z = some (.ip l.session.remoteIp) ∧
        z.nextHop = .ip l.session.remoteIp)
      (fun _ => False) := by
  have h := links1 _ (mem_treeSpecs i hi hl)
  unfold LinkTable.Vc table1 at h
  dsimp only [xfer] at h
  exact h r (fun p hp => by cases hp; exact hn) ⟨hx, hlen, hre, hb⟩


/-- What a neighbor sends of a route of its interface fits the receiver's interface, and says
which neighbor it came from. -/
theorem send_rf (i : Nat) (hi : i < n) {l : BgpLink} (hl : l ∈ (R i).bgpLinks) (x : Route)
    (hx : Iface (dist l.sender) x) (hnet : x.network = FatTree.dst) :
    SendFitsP block (fun z => Iface (dist i) z ∧ rf z = some (.ip l.session.remoteIp))
      (R l.sender) l.session.reverse (R i).config l.session x := by
  obtain ⟨hs, -, -, -, -, -⟩ := links_ok i hi hl
  have hcu : (R l.sender).config = configAt snapshot l.sender := cfg_eq l.sender hs
  have hcv := cfg_eq i hi
  refine ⟨?_, ?_⟩
  · intro y hy z hz _
    cases hb : x.bgp with
    | none => rw [exportRoute_bgp_none hb] at hy; cases hy
    | some a =>
      have ht := vc0 i hi hl x hnet hx ⟨a, hb⟩
      rw [hcu] at hy; rw [hcv] at hz
      exact of_triple ht (transfer_of_ok hy hz) z rfl
  · intro hbgp y hy z hz _
    by_cases hd : dist l.sender = 0
    · have hx' : P0 x := by simpa [Iface, hd] using hx
      obtain ⟨hg, _⟩ := hx'
      have hbn : x.bgp = none := by
        cases hb : x.bgp with
        | none => rfl
        | some a => simp [Route.isBgpRoute, hb, hg] at hbgp
      have ht := vc2 i hi hl hd x hnet hbn hg
      rw [exportMainRibRoute_not_generated hg, hcu] at hy
      rw [hcv] at hz
      have := of_triple ht (transferMain_of_ok hy hz) z rfl
      exact ⟨this.1, this.2.2⟩
    · have hx' : Cd (dist l.sender) x := by simpa [Iface, hd] using hx
      obtain ⟨a, hb, hg, _⟩ := hx'
      simp [Route.isBgpRoute, hb, hg] at hbgp

theorem get_of_getElem? {N : Network} {v : Nat} {k : Router} (h : N.routers[v]? = some k) :
    k = N.routers[v]! := by
  obtain ⟨hv, hk⟩ := Array.getElem?_eq_some_iff.mp h
  rw [getElem!_pos N.routers v hv, hk]

theorem states_eq (Y : Fin n → RouterState) (k : Nat) (hk : k < n) :
    network.states Y k = Y ⟨k, hk⟩ := by
  unfold Network.states; rw [dif_pos hk]

theorem P0_of {r : Route} (h : Iface 0 r) : P0 r := by simpa [Iface] using h

theorem Cd_of {d : Nat} (hd : d ≠ 0) {r : Route} (h : Iface d r) : Cd d r := by
  simpa [Iface, hd] using h

theorem isBgp_of_Cd {d : Nat} {r : Route} (h : Cd d r) : r.isBgpRoute = true := by
  obtain ⟨a, hb, hg, _⟩ := h
  simp [Route.isBgpRoute, hb, hg]

/-- The facts about `edge0_0`'s BGP process. -/
theorem e00_proc {p : BgpProcess} (hp : (R 108).bgp = some p) :
    p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    p.independentNetworkPolicy = none ∧ p.routerId = ⟨2886729770⟩ ∧ p.ebgpAdminCost = 20 := by
  have h := cE_ok
  unfold cE at h
  rw [hp] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem cfg108 : (R 108).config = cfgE := by
  rw [cfg_eq 108 (by have := size_eq; unfold n; omega), configAt_eq, cfgE_eq]

/-- What `edge0_0` originates from its main RIB fits its interface. -/
theorem origin_ok (i : Nat) (hi : i < n) {p : BgpProcess} (hp : (R i).bgp = some p)
    {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination (R i).config p) {pol : RoutingPolicy}
    (hpol : name.bind (R i).config.routingPolicies.find? = some pol) (x : Route)
    (hx : Iface (dist i) x) (hin : InBlock block x) :
    FitsOptP block (Iface (dist i)) (Bgp.redistribute (R i).config p pol mech x) := by
  by_cases hd : dist i = 0
  · have h108 := (dist_zero i hi).mp hd
    subst h108
    obtain ⟨hg, _⟩ := P0_of (hd ▸ hx)
    cases hb : x.bgp with
    | some a =>
      rw [redistribute_bgp (by simp [Route.isBgpRoute, hb, hg])]
      intro y hy; cases hy
    | none =>
      obtain ⟨hr, hn, hrid, hadm⟩ := e00_proc hp
      rw [cfg108] at hnm hpol ⊢
      simp only [bgpOrigination, cfgE_export, ↓reduceIte, hr, hn, List.mem_cons, Prod.mk.injEq,
        List.mem_nil_iff, or_false] at hnm
      rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Option.bind_some, polE_eq, Option.some.injEq] at hpol
        subst hpol
        refine fitsOptP_of_triple (triple_mono (e00_redist p hrid hadm _ x
          (inBlock_iff.mp hin) hb hg) fun o h z hz => ?_)
        rw [hd]; exact (by simpa [Iface] using (h z hz).1)
      · simp at hpol
  · rw [redistribute_bgp (isBgp_of_Cd (Cd_of hd hx))]
    intro y hy; cases hy

/-- The conditions of `step_blockP` at every router. -/
theorem blockRouter (i : Nat) (hi : i < n) :
    BlockRouterP network block (fun k => Iface (dist k)) (fun _ _ _ => False) (R i) := by
  obtain ⟨hospf, hisis, _, _, hext, hann, hst, hgen, hoL, hi1, hi2, p, hp, hagg, _⟩ := proc_ok i hi
  obtain ⟨hb0, -, hb1⟩ := base_ok i hi
  have hidx := index_eq i hi
  refine ⟨?_, hst, hgen, hoL, hi1, hi2, ?_, ?_, ?_⟩
  · intro y hy hin
    show Iface (dist (R i).index) y
    rw [hidx]
    have hn := inBlock_iff.mp hin
    by_cases hd : dist i = 0
    · obtain ⟨hb, hg, -⟩ := hb0 hd y hy hn
      rw [hd]
      simp only [Iface, ↓reduceIte]
      exact ⟨hg, fun a ha => by rw [hb] at ha; cases ha⟩
    · exact absurd hin (outside_of_outsideB (Array.all_eq_true'.mp (hb1 hd) y hy))
  · unfold OspfOwnP; rw [hospf]; trivial
  · unfold IsisOwnP; rw [hisis]; trivial
  · refine ⟨hann, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'; rw [hp] at hp'; cases hp'; exact hagg
    · intro p' hp' name mech hnm pol hpol x hx hin
      show FitsOptP block (Iface (dist (R i).index)) _
      rw [hidx] at hx ⊢
      exact origin_ok i hi hp' hnm hpol x hx hin
    · intro ip s hs; rw [hext] at hs; simp at hs
    · intro l hl k _; exact (links_ok i hi hl).2.2.1
    · intro l hl k _; exact (links_ok i hi hl).2.2.2.1
    · intro l hl k hk x hx hin
      rw [get_of_getElem? hk]
      show SendFitsP block (Iface (dist (R i).index)) (R l.sender) _ _ _ _
      rw [hidx]
      exact SendFitsP.mono (send_rf i hi hl x hx (inBlock_iff.mp hin)) (fun z hz => hz.1)

/-- The invariant of a router. -/
def Inv (v : Fin n) (X : RouterState) : Prop := KeepsBlockP block (Iface (dist v.val)) X

/-- An update succeeds and keeps the invariant. -/
theorem inv_step (v : Fin n) (Y : Fin n → RouterState) (x : Input) (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) :
    ∃ st, (R v.val).step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st ∧ Inv v st := by
  have hx' : x = #[] := hx
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok v Y x (by simp [hx'])
  rw [getElem_fin] at hst
  refine ⟨st, hst, hup, ?_⟩
  have hidx := index_eq v.val v.isLt
  have := step_blockP (P := fun k => Iface (dist k)) (M := fun _ _ _ => False) hst
    (blockRouter v.val v.isLt) ?_ ?_ ?_ ?_ ?_
  · show KeepsBlockP block (Iface (dist v.val)) st
    rw [← hidx]; exact this
  · show KeepsBlockP block (Iface (dist (R v.val).index)) _
    rw [hidx, states_eq Y v.val v.isLt]; exact hY v
  · intro a ha; rw [hx'] at ha; simp at ha
  · intro l hl; have := (proc_ok v.val v.isLt).2.2.1; rw [this] at hl; simp at hl
  · intro l hl; have := (proc_ok v.val v.isLt).2.2.2.1; rw [this] at hl; simp at hl
  · intro l hl
    have hs := (links_ok v.val v.isLt hl).1
    show KeepsBlockP block (Iface (dist l.sender)) _
    rw [states_eq Y l.sender hs]; exact hY ⟨l.sender, hs⟩

/-! ## The converged predicates -/

/-- Index 0: the main RIB resolves the neighbors' addresses, and at `edge0_0` it holds a
connected route for the destination. -/
def Conn (v : Nat) (X : RouterState) : Prop :=
  (∀ l ∈ (R v).bgpLinks, Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
  (dist v = 0 → ∃ b ∈ X.main, b.network = FatTree.dst ∧ b.bgp = none ∧ b.generated = false ∧
    b.protocol = .connected)

/-- Index 1: the router selects a route for the destination, and its routes for the
destination in its main RIB and best paths are shortest paths. -/
def Sel (v : Nat) (X : RouterState) : Prop :=
  (∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ ∃ a, r.bgp = some a) ∧
  (∀ r ∈ X.main, r.network = FatTree.dst → len r = dist v) ∧
  (∀ r ∈ X.bgpBest, r.network = FatTree.dst → len r = dist v)

def Q (v : Fin n) (i : Nat) (X : RouterState) : Prop := if i = 0 then Conn v.val X else Sel v.val X

theorem mem6 {A B C D E F : Array Route} {b : Route} (h : b ∈ A) : b ∈ A ++ B ++ C ++ D ++ E ++ F :=
  Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ h))))

theorem conn_update (v : Fin n) (Y : Fin n → RouterState) (x : Input) (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) : Conn v.val (network.system.update v Y x) := by
  obtain ⟨st, hst, hup, _⟩ := inv_step v Y x hx hY
  rw [hup]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  constructor
  · intro l hl
    obtain ⟨b, hb, hnr, hnf, ha, hm, hnet⟩ := conn_ok v.val v.isLt hl
    rw [hmain]
    exact resolvable_mainRib (mem_mainRib_of_zero (mem6 hb) hnr ha hm) hnf
      b.network.len.isLt hnet
  · intro hd
    obtain ⟨b, hb, hn⟩ := (base_ok v.val v.isLt).2.1 hd
    obtain ⟨hbb, hbg, hnr, ha, hm, hbp⟩ := (base_ok v.val v.isLt).1 hd b hb hn
    rw [hmain]
    exact ⟨b, mem_mainRib_of_zero (mem6 hb) hnr ha hm, hn, hbb, hbg, hbp⟩

theorem len_P0 {r : Route} (h : P0 r) : len r = 0 := by
  obtain ⟨_, h2⟩ := h
  unfold len
  cases hb : r.bgp with
  | none => rfl
  | some a => simp [(h2 a hb).2.1]

/-- A route that redistribution originates gives a candidate of its network. -/
theorem cand_of_redist {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands) {name : Option String}
    {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x z : Route}
    (hx : x ∈ old.main) (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hzin : z ∈ zs := by
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem horig hnm' hzs hzin
  obtain ⟨y, hy, hyn⟩ := localBest_network (p := p) hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hyn]

theorem e00_lt : 108 < n := by have := size_eq; unfold n; omega

def e00 : Fin n := ⟨108, e00_lt⟩

/-- The root at `edge0_0`: it selects its own route. -/
theorem e00_update (Y : Fin n → RouterState) (x : Input) (hx : Quiet network e00 x)
    (hY : ∀ w, Inv w (Y w)) (hc : Conn 108 (Y e00)) : Sel 108 (network.system.update e00 Y x) := by
  obtain ⟨st, hst, hup, hinv⟩ := inv_step e00 Y x hx hY
  rw [hup]
  rw [show (e00 : Fin n).val = 108 from rfl] at hst
  have hd : dist 108 = 0 := (dist_zero 108 e00_lt).mpr rfl
  have hev := Every.ofKeepsP hinv
  refine ⟨?_, fun r hr hn => ?_, fun r hr hn => ?_⟩
  rotate_left
  · have := hev.1 r hr (inBlock_iff.mpr hn)
    show len r = dist 108
    rw [hd]; exact len_P0 (P0_of (hd ▸ this))
  · have := hev.2.2.1 r hr (inBlock_iff.mpr hn)
    show len r = dist 108
    rw [hd]; exact len_P0 (P0_of (hd ▸ this))
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, p, hp, -, -⟩ := proc_ok 108 e00_lt
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨b, hbm, hbn, hbb, hbg, hbp⟩ := hc.2 hd
  obtain ⟨hr, _, hrid, hadm⟩ := e00_proc hp
  have ht := e00_redist_some p hrid hadm b hbn hbb hbg hbp
  obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok ht
  have hidx := index_eq 108 e00_lt
  have hold : network.states Y (R 108).index = Y e00 := by rw [hidx, states_eq Y 108 e00_lt]; rfl
  rw [hold] at hcands heq
  have hfit0 : Every (FitsP block (fun z => Iface 0 z ∧ ∃ a, z.bgp = some a)) cands := by
    obtain ⟨-, -, -, -, hext, hann, -, -, -, -, -, p', hp', hagg, -⟩ := proc_ok 108 e00_lt
    rw [hp] at hp'; cases hp'
    refine bgpCandidates_fits (Pold := Iface 0) (Pk := fun w => Iface (dist w))
      (M := fun _ _ => False) hcands hann hagg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro name mech hnm pol hpol x hx hin
      obtain ⟨hg, _⟩ := P0_of hx
      cases hxb : x.bgp with
      | some a =>
        rw [redistribute_bgp (by simp [Route.isBgpRoute, hxb, hg])]
        intro y hy; cases hy
      | none =>
        rw [cfg108] at hnm hpol ⊢
        simp only [bgpOrigination, cfgE_export, ↓reduceIte, hr, List.mem_cons, Prod.mk.injEq,
          List.mem_nil_iff, or_false] at hnm
        rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Option.bind_some, polE_eq, Option.some.injEq] at hpol
          subst hpol
          refine fitsOptP_of_triple (triple_mono (e00_redist p hrid hadm _ x
            (inBlock_iff.mp hin) hxb hg) fun o h z hz => ?_)
          exact ⟨by simpa [Iface] using (h z hz).1, (h z hz).2⟩
        · rw [(e00_proc hp).2.1] at hpol; simp at hpol
    · intro ip s hs; rw [hext] at hs; simp at hs
    · intro l hl k _; exact (links_ok 108 e00_lt hl).2.2.1
    · intro l hl k _; exact (links_ok 108 e00_lt hl).2.2.2.1
    · intro l hl k hk y hy hin
      rw [get_of_getElem? hk]
      refine SendFitsP.mono (send_rf 108 e00_lt hl y hy (inBlock_iff.mp hin)) (fun z hz => ?_)
      refine ⟨hd ▸ hz.1, ?_⟩
      have h2 := hz.2
      unfold rf at h2
      cases hzb : z.bgp with
      | none => rw [hzb] at h2; cases h2
      | some a => exact ⟨a, rfl⟩
    · have := (Every.ofKeepsP (hY e00)).1
      intro y hy hin; exact hd ▸ this y hy hin
    · intro a ha; rw [show x = #[] from hx] at ha; simp at ha
    · intro l hl y hy hin
      have hs := (links_ok 108 e00_lt hl).1
      rw [states_eq Y l.sender hs] at hy
      exact (Every.ofKeepsP (hY ⟨l.sender, hs⟩)).1 y hy hin
    · intro l hl y hy hin
      have hs := (links_ok 108 e00_lt hl).1
      rw [states_eq Y l.sender hs] at hy
      exact (Every.ofKeepsP (hY ⟨l.sender, hs⟩)).2.2.1 y hy hin
  obtain ⟨y, hy, hyn⟩ := cand_of_redist hcands (name := p.redistributionPolicy)
    (mech := .redistribute) (pol := polE)
    (by rw [cfg108]; simp [bgpOrigination, cfgE_export])
    (by rw [cfg108, hr]; simpa using polE_eq) hbm (by rw [cfg108]; exact ho)
  obtain ⟨c, hc, hcn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y e00).main) (old := (Y e00).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y e00).main) (Y e00).bgp
      cands).2 := by rw [← heq]
  have hcc : c ∈ cands := mem_selectBgp (Or.inr hc)
  have hcb := (hfit0 c hcc (inBlock_iff.mpr (by rw [hcn, hyn, hzn]))).2
  exact ⟨c, hbest ▸ hc, by rw [hcn, hyn, hzn], hcb⟩

/-! ## The CB-edges of the tree -/

theorem Iface_of_Deliv {d : Nat} (hd : d ≠ 0) {z : Route} (h : Deliv d z) : Iface d z := by
  obtain ⟨a, hb, hg, hp, hw, hlp, hm, hna, hne, hl, hc, hre⟩ := h
  simp only [Iface, hd, ↓reduceIte]
  exact ⟨a, hb, hg, hp, hw, hlp, hm, hna, hne, by omega, hc, fun _ => hre⟩

theorem len_of_Deliv {d : Nat} {z : Route} (h : Deliv d z) : len z = d := by
  obtain ⟨a, hb, -, -, -, -, -, -, -, hl, -⟩ := h
  simp [len, hb, hl]

theorem getElem?_some (N : Network) (v : Nat) (hv : v < N.size) :
    N.routers[v]? = some N.routers[v]! := by
  rw [getElem!_pos N.routers v hv]
  exact Array.getElem?_eq_getElem hv

/-- A route of a shortest path at the parent gives the receiver's interface, and a shortest
path when it comes from the parent. -/
theorem tree_send (v : Nat) (hv : v < n) {l : BgpLink} (hpl : parentLink (R v) = some l)
    (hl : l ∈ (R v).bgpLinks) (hdist : dist l.sender + 1 = dist v) (y : Route)
    (hy : Iface (dist l.sender) y) (hlen : len y = dist l.sender) (hn : y.network = FatTree.dst) :
    SendFitsP block
      (fun z => Iface (dist v) z ∧ (rf z = some (.ip l.session.remoteIp) → len z = dist v))
      (R l.sender) l.session.reverse (R v).config l.session y := by
  obtain ⟨hs, -, -, -, -, -⟩ := links_ok v hv hl
  have hcu : (R l.sender).config = configAt snapshot l.sender := cfg_eq l.sender hs
  have hcv := cfg_eq v hv
  have hdv : dist v ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · intro e he z hz _
    cases hb : y.bgp with
    | none => rw [exportRoute_bgp_none hb] at he; cases he
    | some a =>
      have hre : if dist l.sender = 0 then True else
          (reD (dist l.sender)).find (y.bgp.getD {}).asPath.render = true := by
        split
        · trivial
        · rename_i hd
          obtain ⟨a', hb', -, -, -, -, -, -, -, -, -, himp⟩ := Cd_of hd hy
          have hl' : a'.asPath.length = dist l.sender := by simpa [len, hb'] using hlen
          simpa [hb'] using himp hl'
      have ht := vc1 v hv hpl y hn hy hlen hre ⟨a, hb⟩
      rw [hcu] at he; rw [hcv] at hz
      obtain ⟨o, ho, z', rfl, hD, _, _⟩ := of_triple_ok ht
      rw [transfer_of_ok he hz] at ho
      cases ho
      exact ⟨Iface_of_Deliv hdv hD, fun _ => len_of_Deliv hD⟩
  · intro hbgp e he z hz _
    by_cases hd : dist l.sender = 0
    · obtain ⟨hg, _⟩ := P0_of (hd ▸ hy)
      have hbn : y.bgp = none := by
        cases hb : y.bgp with
        | none => rfl
        | some a => simp [Route.isBgpRoute, hb, hg] at hbgp
      have ht := vc2 v hv hl hd y hn hbn hg
      rw [exportMainRibRoute_not_generated hg, hcu] at he
      rw [hcv] at hz
      have := of_triple ht (transferMain_of_ok he hz) z rfl
      exact ⟨this.1, fun _ => this.2.1⟩
    · simp [isBgp_of_Cd (Cd_of hd hy)] at hbgp

/-- The CB-edge from the parent: the router selects shortest paths. -/
theorem edge_update (v : Fin n) {l : BgpLink} (hpl : parentLink (R v.val) = some l)
    (hs : l.sender < n) (Y : Fin n → RouterState) (x : Input) (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) (hsel : Sel l.sender (Y ⟨l.sender, hs⟩)) (hc : Conn v.val (Y v)) :
    Sel v.val (network.system.update v Y x) := by
  obtain ⟨hl, hdist⟩ := parentLink_spec hpl
  have hidx := index_eq v.val v.isLt
  rw [hidx] at hdist
  have hdv : dist v.val ≠ 0 := by omega
  obtain ⟨st, hst, hup, hinv⟩ := inv_step v Y x hx hY
  rw [hup]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨-, -, hol, hil, hext, hann, -, -, -, -, -, p, hp, hagg, hmp⟩ := proc_ok v.val v.isLt
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  have hold : network.states Y (R v.val).index = Y v := by rw [hidx, states_eq Y v.val v.isLt]
  rw [hold] at hcands heq
  have hbest : st.bgpBest =
      (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    rw [← heq]
  have hYu : ∀ (k : Nat) (hk : k < n), k = l.sender → Y ⟨k, hk⟩ = Y ⟨l.sender, hs⟩ := by
    intro k hk e; subst e; rfl
  -- Every candidate fits the interface, and is a shortest path when it comes from the parent.
  have hfit : Every (FitsP block (fun y => Iface (dist v.val) y ∧
      (rf y = some (.ip l.session.remoteIp) → len y = dist v.val))) cands := by
    refine bgpCandidates_fits (Pold := Iface (dist v.val))
      (Pk := fun w => if w = l.sender then (fun z => Iface (dist w) z ∧ len z = dist w)
        else Iface (dist w))
      (M := fun _ _ => False) hcands hann hagg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro name mech _ pol _ y hy _
      rw [redistribute_bgp (isBgp_of_Cd (Cd_of hdv hy))]
      intro z hz; cases hz
    · intro ip s hs'; rw [hext] at hs'; simp at hs'
    · intro l' hl' k _; exact (links_ok v.val v.isLt hl').2.2.1
    · intro l' hl' k _; exact (links_ok v.val v.isLt hl').2.2.2.1
    · intro l' hl' k hk y hy hin
      rw [get_of_getElem? hk]
      by_cases he : l'.sender = l.sender
      · have hll : l' = l := links_inj_sender v.val v.isLt hl' hl he
        subst hll
        simp only [↓reduceIte] at hy
        exact tree_send v.val v.isLt hpl hl' hdist y hy.1 hy.2 (inBlock_iff.mp hin)
      · simp only [he, ↓reduceIte] at hy
        refine SendFitsP.mono (send_rf v.val v.isLt hl' y hy (inBlock_iff.mp hin))
          (fun z hz => ⟨hz.1, fun hrf => ?_⟩)
        have hip : l'.session.remoteIp = l.session.remoteIp := by
          have := hz.2.symm.trans hrf
          simpa using this
        exact absurd (congrArg BgpLink.sender (links_inj_ip v.val v.isLt hl' hl hip)) he
    · exact (Every.ofKeepsP (hY v)).1
    · intro a ha; rw [show x = #[] from hx] at ha; simp at ha
    · intro l' hl' y hy hin
      have hs' := (links_ok v.val v.isLt hl').1
      rw [states_eq Y l'.sender hs'] at hy
      by_cases he : l'.sender = l.sender
      · have hll : l' = l := links_inj_sender v.val v.isLt hl' hl he
        subst hll
        simp only [↓reduceIte]
        exact ⟨(Every.ofKeepsP (hY ⟨l'.sender, hs'⟩)).1 y hy hin, hsel.2.1 y hy (inBlock_iff.mp hin)⟩
      · simp only [he, ↓reduceIte]
        exact (Every.ofKeepsP (hY ⟨l'.sender, hs'⟩)).1 y hy hin
    · intro l' hl' y hy hin
      have hs' := (links_ok v.val v.isLt hl').1
      rw [states_eq Y l'.sender hs'] at hy
      by_cases he : l'.sender = l.sender
      · have hll : l' = l := links_inj_sender v.val v.isLt hl' hl he
        subst hll
        simp only [↓reduceIte]
        exact ⟨(Every.ofKeepsP (hY ⟨l'.sender, hs'⟩)).2.2.1 y hy hin, hsel.2.2 y hy (inBlock_iff.mp hin)⟩
      · simp only [he, ↓reduceIte]
        exact (Every.ofKeepsP (hY ⟨l'.sender, hs'⟩)).2.2.1 y hy hin
  -- The parent's route, sent over the link of the tree, is a candidate's source.
  obtain ⟨r, hr, hrn, hrb⟩ := hsel.1
  have hrI : Iface (dist l.sender) r :=
    (Every.ofKeepsP (hY ⟨l.sender, hs⟩)).2.2.1 r hr (inBlock_iff.mpr hrn)
  have hrlen : len r = dist l.sender := hsel.2.2 r hr hrn
  obtain ⟨-, -, hap, -, hadv, hbs⟩ := links_ok v.val v.isLt hl
  obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.mp hbs
  have hk : network.routers[l.sender]? = some (R l.sender) := getElem?_some network l.sender hs
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hre : if dist l.sender = 0 then True else
      (reD (dist l.sender)).find (r.bgp.getD {}).asPath.render = true := by
    split
    · trivial
    · rename_i hd
      obtain ⟨a', hb', -, -, -, -, -, -, -, -, -, himp⟩ := Cd_of hd hrI
      have hl' : a'.asPath.length = dist l.sender := by simpa [len, hb'] using hrlen
      simpa [hb'] using himp hl'
  have ht := vc1 v.val v.isLt hpl r hrn hrI hrlen hre hrb
  obtain ⟨e, he, z, hz, hD, hrf, hnh⟩ := through_of_triple ht
  have hcu : (R l.sender).config = configAt snapshot l.sender := cfg_eq l.sender hs
  have hcv := cfg_eq v.val v.isLt
  rw [← hcu] at he
  rw [← hcv] at hz
  have hr' : r ∈ (network.states Y l.sender).bgpBest := by rw [states_eq Y l.sender hs]; exact hr
  have hexp : e ∈ xs := exports_mem' hxs hpu hap hadv hr' he
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn; rw [hnh]; simp [hc.1 l hl]
  obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hcands).2 l hl (R l.sender) hk xs hxs e hexp z hz hres
  have hzn : z.network = FatTree.dst := by
    rw [(Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hrn]
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hkey; simp only [sourceKey] at this; rw [this, hzn]
  have hyrf : rf y = some (.ip l.session.remoteIp) := by
    have := congrArg (fun k => k.2.1) hkey; simp only [sourceKey] at this
    unfold rf; rw [this]; exact hrf
  have hylen : len y = dist v.val := (hfit y hy (inBlock_iff.mpr hyn)).2 hyrf
  -- Shortest paths win.
  have hC : ∀ c ∈ cands, c.network = FatTree.dst → Cd (dist v.val) c :=
    fun c hc hcn => Cd_of hdv (hfit c hc (inBlock_iff.mpr hcn)).1
  have hloc : ∀ c, Cd (dist v.val) c → (c.bgp.getD {}).isTrackableLocal = false := by
    intro c hc
    obtain ⟨a, hb, -, -, -, -, hm, -⟩ := hc
    simp [hb, BgpAttrs.isTrackableLocal, hm]
  have hdom := selectBgp_dominant_of (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) hC hloc ⟨y, hy, hyn, hylen⟩ (dom (dist v.val))
  obtain ⟨c, hcm, hcn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbestS : ∀ r ∈ st.bgpBest, r.network = FatTree.dst → len r = dist v.val := by
    intro r hr hrn; rw [hbest] at hr; exact hdom r hr hrn
  refine ⟨⟨c, hbest ▸ hcm, by rw [hcn, hyn], ?_⟩, ?_, hbestS⟩
  · obtain ⟨a, hb, _⟩ := hC c (mem_selectBgp (Or.inr hcm)) (by rw [hcn, hyn])
    exact ⟨a, hb⟩
  · -- The main RIB's routes for the destination are best paths.
    obtain ⟨others, hothers, hm⟩ := step_main_blockP (P := fun k => Iface (dist k))
      (M := fun _ _ _ => False) hst (blockRouter v.val v.isLt) ((base_ok v.val v.isLt).2.2 hdv)
      (by show KeepsBlockP block (Iface (dist (R v.val).index)) _
          rw [hidx, states_eq Y v.val v.isLt]; exact hY v)
      (by intro l hl; rw [hol] at hl; simp at hl)
      (by intro l hl; rw [hil] at hl; simp at hl)
    intro r hr hrn
    rw [hm] at hr
    have hr := mem_mainRib hr
    rcases Array.mem_append.mp hr with hr | hr
    · exact absurd (inBlock_iff.mpr hrn) (hothers r hr)
    · have hr := (Array.mem_filter.mp hr).1
      rw [hp] at hr
      simp only [exposed, Bgp.ribSettings] at hr
      have hmp' : (p.multipathEbgp || p.multipathIbgp) = false := by
        simpa [Bgp.ribSettings] using hmp
      simp only [hmp', Bool.not_false, ↓reduceIte] at hr
      exact hbestS r hr hrn

end FatTree.Plain.K12.Trial
