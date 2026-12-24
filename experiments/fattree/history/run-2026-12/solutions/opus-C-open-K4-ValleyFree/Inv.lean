import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Vcs
import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Lemmas

/-!
# The invariant: every router keeps the destination in its interface

`step_blockP` with the conditions of each router (`BlockRouterP`): the conditions about the
routes the links carry come from the solver (`links_vc`, `orig_keep`), what peers outside the
network announce is refused by the cores' import policies (`rejectsNet`), and the rest is
structural (`Facts.lean`).
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

theorem inBlock_iff {r : Route} : InBlock block r ↔ r.network = FatTree.dst := by
  simp [InBlock, block]

/-- The parts of `routerChk`. -/
theorem chk_parts (i : Fin network.size) :
    let r := network.routers[i]
    r.index < 20 ∧
    r.announcements.all (outsideB block ·.network) = true ∧
    (match r.bgp with
      | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
      | none => false) = true ∧
    r.conditionalStatics.all (outsideB block ·.network) = true ∧
    r.vrf.generatedRoutes.all (outsideB block ·.network) = true ∧
    r.ospfLocal.all (outsideB block ·.network) = true ∧
    r.isisLocal1.all (outsideB block ·.network) = true ∧
    r.isisLocal2.all (outsideB block ·.network) = true ∧
    r.ospf.isNone = true ∧ r.isis.isNone = true ∧ r.ospfLinks.isEmpty = true ∧
    r.isisLinks.isEmpty = true ∧
    r.bgpLinks.all (fun l => decide (l.sender < 20) && !l.session.reverse.additionalPaths &&
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network)) = true ∧
    r.externalPeers.all (fun e => rejectsNet FatTree.dst r.config e.2) = true ∧
    r.config.exportBgpFromBgpRib = true ∧
    r.base.all (fun y => (outsideB block y.network ||
        (r.index == 12 && y.bgp.isNone && !y.generated && y.metric == 0)) &&
      !y.nonRouting && y.admin == 0 && y.metric == 0) = true ∧
    (r.index == 12 || r.base.all (outsideB block ·.network)) = true ∧
    r.bgpLinks.all (fun l => r.base.any fun y =>
      !y.nonForwarding && y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩) = true := by
  have h := chk i
  simp only [routerChk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h

theorem fin_lt (i : Fin network.size) : i.val < 20 := by
  have h := size_eq; have := i.isLt; omega

/-- The router at index `k < 20`. -/
def fin (k : Nat) : Fin network.size := ⟨k % 20, by rw [size_eq]; exact Nat.mod_lt _ (by decide)⟩

theorem fin_val {k : Nat} (h : k < 20) : (fin k).val = k := Nat.mod_eq_of_lt h

theorem sender_lt {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    l.sender < network.size := by
  have h := (chk_parts i).2.2.2.2.2.2.2.2.2.2.2.2.1
  have := Array.all_eq_true'.mp h l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [size_eq]; exact this.1.1

theorem sender_router {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    k = network.routers[(⟨l.sender, sender_lt hl⟩ : Fin network.size)] := by
  rw [Array.getElem?_eq_getElem (sender_lt hl)] at hk
  exact (Option.some.inj hk).symm

/-! ## The links' conditions, in the form the proofs use -/

theorem mem_keep (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v.val, session := l.session,
       label := ((false, false), iface l.sender, iface v.val) } : LinkSpec Lbl) ∈ table.links := by
  simp only [table, keepLinks, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  left; left
  refine ⟨v.val, fin_lt v, l, ?_, rfl⟩
  rw [getElem!_pos network.routers v.val v.isLt]
  exact Array.mem_toList_iff.mpr hl

theorem mem_main (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (h12 : l.sender = 12) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main := true,
       label := ((false, true), iface l.sender, iface v.val) } : LinkSpec Lbl) ∈ table.links := by
  simp only [table, mainLinks, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter]
  left; right
  refine ⟨v.val, fin_lt v, l, ⟨?_, by simp [h12]⟩, rfl⟩
  rw [getElem!_pos network.routers v.val v.isLt]
  exact Array.mem_toList_iff.mpr hl

theorem mem_deliver (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (he : (l.sender, v.val) ∈ cbEdges) :
    ({ sender := l.sender, receiver := v.val, session := l.session,
       label := ((true, false), iface l.sender, iface v.val) } : LinkSpec Lbl) ∈ table.links := by
  simp only [table, deliverLinks, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter]
  right
  refine ⟨v.val, fin_lt v, l, ⟨?_, by simpa using he⟩, rfl⟩
  rw [getElem!_pos network.routers v.val v.isLt]
  exact Array.mem_toList_iff.mpr hl

theorem keep_vc {u v : Nat} {s : Bgp.Session}
    (hmem : (LinkSpec.mk u v s false ((false, false), iface u, iface v)) ∈ table.links)
    {x : Route} (hn : x.network = FatTree.dst) (hx : Bmk (iface u) x) :
    Triple (transfer (configAt snapshot u) (configAt snapshot v) s x) True
      (fun o => ∀ z, o = some z → Bmk (iface v) z) (fun _ => True) := by
  have := links_vc _ hmem x (fun p hp => by simp only [table, Option.some.injEq] at hp; rw [hn, hp])
    (by simpa only [table, Bool.false_eq_true, ↓reduceIte] using hx)
  simpa only [table, xfer, Bool.false_eq_true, ↓reduceIte] using this

theorem main_vc {u v : Nat} {s : Bgp.Session}
    (hmem : (LinkSpec.mk u v s true ((false, true), iface u, iface v)) ∈ table.links)
    {x : Route} (hn : x.network = FatTree.dst) (hx : Plain0 x) :
    Triple (transferMain (configAt snapshot u) (configAt snapshot v) s x) True
      (fun o => ∀ z, o = some z → Bmk (iface v) z) (fun _ => True) := by
  have := links_vc _ hmem x (fun p hp => by simp only [table, Option.some.injEq] at hp; rw [hn, hp])
    (by simpa only [table, ↓reduceIte] using hx)
  simpa only [table, xfer, Bool.false_eq_true, ↓reduceIte] using this

theorem deliver_vc {u v : Nat} {s : Bgp.Session}
    (hmem : (LinkSpec.mk u v s false ((true, false), iface u, iface v)) ∈ table.links)
    {x : Route} (hn : x.network = FatTree.dst) (hx : Bmk (iface u) x) :
    Triple (transfer (configAt snapshot u) (configAt snapshot v) s x) True
      (fun o => ∃ z, o = some z ∧ Bmk (iface v) z ∧ z.nextHop = .ip s.remoteIp) (fun _ => False) := by
  have := links_vc _ hmem x (fun p hp => by simp only [table, Option.some.injEq] at hp; rw [hn, hp])
    (by simpa only [table, Bool.false_eq_true, ↓reduceIte] using hx)
  simpa only [table, xfer, ↓reduceIte] using this

theorem isBgp_of_bmk {i : Iface} {x : Route} (hx : Bmk i x) : x.isBgpRoute = true := by
  obtain ⟨a, ha, -, -, -, -, hg, -⟩ := hx
  simp [Route.isBgpRoute, ha, hg]

/-- What a neighbor sends of a route of its interface fits the receiver's interface. -/
theorem send_fits (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (Bmk (iface v.val)) k l.session.reverse network.routers[v].config l.session x := by
  have hn : x.network = FatTree.dst := inBlock_iff.mp hin
  have hkc : k.config = configAt snapshot l.sender := by
    rw [sender_router hl hk, config_eq]
  rw [config_eq v]
  refine sendFitsP_of_main hkc ?_ ?_
  · rcases hx with hb | ⟨_, hp0⟩
    · exact keep_vc (mem_keep v hl) hn hb
    · exact triple_bgp_none hp0.1
  · intro hnb
    rcases hx with hb | ⟨h12, hp0⟩
    · rw [isBgp_of_bmk hb] at hnb; cases hnb
    · exact ⟨hp0.2.1, main_vc (mem_main v hl h12) hn hp0⟩

/-! ## Origination -/

/-- What a router originates from a main-RIB route of its interface fits `Bmk` of its
interface. -/
theorem origin_fits (i : Fin network.size) (p : BgpProcess) (hp : network.routers[i].bgp = some p)
    (name : Option String) (mech : OriginMechanism)
    (hm : (name, mech) ∈ bgpOrigination network.routers[i].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[i].config.routingPolicies.find? = some pol)
    (x : Route) (hx : P network.routers[i].index x) (hin : InBlock block x) :
    FitsOptP block (Bmk (iface network.routers[i].index))
      (Bgp.redistribute network.routers[i].config p pol mech x) := by
  have hn : x.network = FatTree.dst := inBlock_iff.mp hin
  rcases hx with hb | ⟨h12, hp0⟩
  · intro y hy
    rw [redistribute_bgp (isBgp_of_bmk hb)] at hy
    cases hy
  · rw [index_eq] at h12
    have hi : i = fin 12 := Fin.ext (by rw [h12, fin_val (by decide)])
    subst hi
    have h1 := r12_chk.1
    rw [getElem!_pos network.routers 12 (by rw [← Network.size, size_eq]; decide)] at h1
    have hfin : network.routers[fin 12] = network.routers[12]'(by rw [← Network.size, size_eq]; decide) :=
      rfl
    rw [hfin] at hp
    rw [hp] at h1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
    have hexp := (chk_parts (fin 12)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h1.1] at hpol
      rw [config_eq] at hpol ⊢
      have hpol' : pol = redistPol := by
        simp only [Option.bind_some] at hpol
        rw [fin_val (by decide)] at hpol
        simp [redistPol, hpol]
      subst hpol'
      rw [index_eq, fin_val (by decide)]
      exact fitsOptP_of_triple (orig_keep p x hp0.1 hp0.2.1 hp0.2.2 hn)
    · rw [h1.2] at hpol
      cases hpol

/-! ## Each router's conditions -/

theorem blockRouterP (i : Fin network.size) :
    BlockRouterP network block P (fun _ _ _ => True) network.routers[i] := by
  obtain ⟨_, hann, hbgp, hstat, hgen, hol, hil1, hil2, hospf, hisis, _, _, hlinks, hext, _,
    hbase, _, _⟩ := chk_parts i
  have hbgp' : ∀ p, network.routers[i].bgp = some p →
      p.aggregates.all (outsideB block ·.network) = true := by
    intro p hp
    rw [hp] at hbgp
    simp only [Bool.and_eq_true] at hbgp
    exact hbgp.1
  refine ⟨?_, hstat, hgen, hol, hil1, hil2, ?_, ?_, ?_⟩
  · intro y hy hyin
    have := Array.all_eq_true'.mp hbase y hy
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at this
    rcases this.1.1.1 with h | ⟨⟨⟨h12, hb⟩, hg⟩, hm⟩
    · exact absurd hyin (outside_of_outsideB h)
    · exact Or.inr ⟨h12, hb, hg, hm⟩
  · unfold OspfOwnP
    simp only [Option.isNone_iff_eq_none] at hospf
    rw [hospf]; trivial
  · unfold IsisOwnP
    simp only [Option.isNone_iff_eq_none] at hisis
    rw [hisis]; trivial
  · refine ⟨hann, hbgp', ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp name mech hm pol hpol x hx hin y hy hyin
      exact Or.inl (origin_fits i p hp name mech hm pol hpol x hx hin y hy hyin)
    · intro ip s hs x _ hin y hy
      have := Array.all_eq_true'.mp hext (ip, s) hs
      exact (import_none_of_rejects this (inBlock_iff.mp hin) hy).elim
    · intro l hl k _
      have := Array.all_eq_true'.mp hlinks l hl
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.2
    · intro l hl k _
      have := Array.all_eq_true'.mp hlinks l hl
      simp only [Bool.and_eq_true] at this
      exact this.2
    · intro l hl k hk x hx hin
      rw [index_eq]
      exact (send_fits i hl hk hx hin).mono fun z hz => Or.inl hz

end FatTree.Open.K4.Sol
