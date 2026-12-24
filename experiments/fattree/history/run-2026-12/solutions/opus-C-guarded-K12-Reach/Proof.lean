import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Origin

/-!
# The invariant and the CB-graph of the fat tree with 12 pods, policy `guarded`

* The invariant of router `v` is `KeepsBlockP block (P v)`: the routes it holds for the
  destination satisfy the interface of its role (`iface`, in `Table.lean`).
* The converged predicates (indexed by `Bool`): `Q v false` (*conn*) says that router `v`'s main
  RIB holds its connected routes, so that the next hops of its BGP neighbors resolve;
  `Q v true` (*sel*) says that `v` selects a route for the destination that it advertises.
* CB-roots: every router reaches *conn* in any update; `edge0_0` reaches *sel* once it has
  *conn*. CB-edges: over every link of the table with a `deliver` condition, the receiver
  reaches *sel* once the sender is in *sel* and the receiver in *conn*.

The checks by `native_decide` (`structOk`) are about the configurations and the topology only.
-/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory Std.WP



attribute [local irreducible] FatTree.Guarded.K12.network FatTree.Guarded.K12.snapshot

/-- The destination, as a block of prefixes. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- The interface of router `i`. -/
def P (i : Nat) : Route → Prop := iface (roleOf i)

/-! ## Checks on the configurations and the topology -/

def outside (p : Prefix) : Bool := outsideB block p

/-- A connected route of the router's own for the next hop of each of its BGP sessions. -/
def connOk (r : Router) (l : BgpLink) : Bool :=
  r.base.any fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
    c.network == Prefix.make l.session.remoteIp c.network.len

/-- `edge0_0`'s connected route for the destination. -/
def dstConnOk (r : Router) : Bool :=
  r.base.any fun c => c.network == FatTree.dst && c.bgp.isNone && c.protocol == .connected &&
    c.admin == 0 && c.metric == 0 && !c.nonRouting

def e00Ok (r : Router) (i : Nat) : Bool :=
  if i == e00 then
    (roleOf i == .e00) && r.base.all (fun c => c.bgp.isNone && !c.generated) && dstConnOk r &&
    (match r.bgp with
      | some p => p.redistributionPolicy == some redistName && p.independentNetworkPolicy.isNone
      | none => false)
  else roleOf i != .e00 && r.base.all (outside ·.network)

def routerOk (r : Router) (i : Nat) : Bool :=
  r.index == i && i < snapshot.configs.size &&
  r.config.hostname == (configAt snapshot i).hostname &&
  uniqueHost snapshot (configAt snapshot i).hostname &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.conditionalStatics.all (outside ·.network) && r.vrf.generatedRoutes.all (outside ·.network) &&
  r.ospfLocal.all (outside ·.network) && r.isisLocal1.all (outside ·.network) &&
  r.isisLocal2.all (outside ·.network) && r.announcements.all (outside ·.network) &&
  r.externalPeers.isEmpty && r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p => p.aggregates.all (outside ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.bgpLinks.all (fun l => decide (l.sender < network.size) && l.sender != i &&
    !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outside ·.network) && connOk r l) &&
  e00Ok r i

def structOk : Bool :=
  network.size == snapshot.configs.size && decide (e00 < network.size) &&
  (List.finRange network.size).all fun i => routerOk network.routers[i] i.val

theorem structOk_true : structOk = true := by native_decide

theorem routerOk_of (i : Fin network.size) : routerOk network.routers[i] i.val = true := by
  have h := structOk_true
  simp only [structOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 i (List.mem_finRange i)

theorem e00_lt : e00 < network.size := by
  have h := structOk_true
  simp only [structOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

section
variable (i : Fin network.size)



theorem rok : network.routers[i].index = i.val ∧ i.val < snapshot.configs.size ∧
    network.routers[i].config.hostname = (configAt snapshot i).hostname ∧
    uniqueHost snapshot (configAt snapshot i).hostname = true ∧
    network.routers[i].ospf = none ∧ network.routers[i].isis = none ∧ network.routers[i].ospfLinks = #[] ∧ network.routers[i].isisLinks = #[] ∧
    network.routers[i].conditionalStatics.all (outside ·.network) = true ∧
    network.routers[i].vrf.generatedRoutes.all (outside ·.network) = true ∧
    network.routers[i].ospfLocal.all (outside ·.network) = true ∧ network.routers[i].isisLocal1.all (outside ·.network) = true ∧
    network.routers[i].isisLocal2.all (outside ·.network) = true ∧ network.routers[i].announcements.all (outside ·.network) = true ∧
    network.routers[i].externalPeers = #[] ∧ network.routers[i].config.exportBgpFromBgpRib = true ∧
    (match network.routers[i].bgp with
      | some p => p.aggregates.all (outside ·.network) && !(Bgp.ribSettings p).multipath
      | none => false) = true ∧
    (∀ l ∈ network.routers[i].bgpLinks, l.sender < network.size ∧ l.sender ≠ i.val ∧
      l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outside ·.network) = true ∧
      connOk network.routers[i] l = true) ∧
    e00Ok network.routers[i] i.val = true := by
  have h := routerOk_of i
  simp only [routerOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff,
    Option.isNone_iff_eq_none, Array.all_eq_true', bne_iff_ne, ne_eq, Bool.not_eq_true', and_assoc] at h ⊢
  exact h
end

/-! ## The routers' configurations are the snapshot's -/

theorem network_eq : network = Network.ofSnapshot snapshot := by
  unfold FatTree.Guarded.K12.network; rfl

theorem idx (i : Fin network.size) : network.routers[i].index = i.val := (rok i).1

set_option maxRecDepth 100000 in
theorem cfg (i : Fin network.size) : network.routers[i].config = configAt snapshot i := by
  obtain ⟨_, hlt, hh, hu, _⟩ := rok i
  have key : ∀ (M : Network), M = Network.ofSnapshot snapshot → ∀ j : Fin M.size,
      M.routers[j].config ∈ snapshot.configs := by
    intro M hM j; subst hM; exact config_mem_of_ofSnapshot snapshot j
  have hc : configAt snapshot i = snapshot.configs[i.val] := by
    rw [configAt_eq]; exact getElem!_pos snapshot.configs i.val hlt
  rw [hc] at hh hu ⊢
  exact config_eq_of_hostname snapshot (key network network_eq i) hlt hu hh

theorem cfg' {k : Nat} {r : Router} (h : network.routers[k]? = some r) :
    r.config = configAt snapshot k := by
  by_cases hk : k < network.size
  · rw [Array.getElem?_eq_getElem hk] at h
    cases h
    exact cfg ⟨k, hk⟩
  · rw [Array.getElem?_eq_none (by simpa using hk)] at h; cases h

/-! ## Interfaces -/

theorem net_of_inBlock {x : Route} (h : InBlock block x) : x.network = FatTree.dst := by
  simpa [InBlock, block] using h

theorem inBlock_of_net {x : Route} (h : x.network = FatTree.dst) : InBlock block x := by
  simp [InBlock, block, h]

/-- Outside `edge0_0`, the routes of an interface are BGP routes. -/
theorem iface_bgp {ρ : Role} (hρ : ρ ≠ .e00) {x : Route} (hx : iface ρ x) :
    x.isBgpRoute = true ∧ x.nonRouting = false := by
  cases ρ with
  | e00 => exact absurd rfl hρ
  | e => exact ⟨hx.2, hx.1⟩
  | a0 => exact ⟨hx.2.2.2.2, hx.2.2.2.1⟩
  | a => exact ⟨hx.2.2.2.2, hx.2.2.2.1⟩
  | c => exact ⟨hx.2.2.2.2, hx.2.2.2.1⟩

/-- A route of `edge0_0`'s interface that is not a BGP route has no BGP attributes. -/
theorem iface_e00_bgp {x : Route} (hx : iface .e00 x) (hb : x.isBgpRoute = false) :
    x.bgp = none ∧ x.generated = false := by
  have hg : x.generated = false := hx.2.2.2.1
  refine ⟨?_, hg⟩
  cases h : x.bgp with
  | none => rfl
  | some a => simp [Route.isBgpRoute, h, hg] at hb

theorem roleOf_e00 : roleOf e00 = .e00 := by
  have h := (rok ⟨e00, e00_lt⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [e00Ok, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem roleOf_ne {i : Fin network.size} (h : i.val ≠ e00) : roleOf i ≠ .e00 := by
  have h' := (rok i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [e00Ok, beq_iff_eq, h, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at h'
  exact h'.1

theorem roleOf_eq {i : Fin network.size} (h : roleOf i = .e00) : i.val = e00 := by
  by_cases h' : i.val = e00
  · exact h'
  · exact absurd h (roleOf_ne h')

theorem idx' (i : Fin network.size) : (network.routers[i.val]'i.isLt).index = i.val := idx i

/-! ## The link conditions, from the table -/

theorem keep_mem (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    ({ sender := l.sender, receiver := i.val, session := l.session,
       label := ⟨.keep, roleOf l.sender, roleOf i⟩ } : LinkSpec Label) ∈ table.links := by
  simp only [table, linkSpecs, List.mem_flatMap, Array.mem_toList_iff]
  refine ⟨network.routers[i], Array.getElem_mem _, l, hl, ?_⟩
  simp [idx' i]

theorem keepMain_mem (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (he : roleOf l.sender = .e00) :
    ({ sender := l.sender, receiver := i.val, session := l.session, main := true,
       label := ⟨.keepMain, roleOf l.sender, roleOf i⟩ } : LinkSpec Label) ∈ table.links := by
  simp only [table, linkSpecs, List.mem_flatMap, Array.mem_toList_iff]
  refine ⟨network.routers[i], Array.getElem_mem _, l, hl, ?_⟩
  simp [idx' i, he]

theorem deliver_mem (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (hd : delivers (roleOf l.sender) (roleOf i) = true) :
    ({ sender := l.sender, receiver := i.val, session := l.session,
       label := ⟨.deliver, roleOf l.sender, roleOf i⟩ } : LinkSpec Label) ∈ table.links := by
  simp only [table, linkSpecs, List.mem_flatMap, Array.mem_toList_iff]
  refine ⟨network.routers[i], Array.getElem_mem _, l, hl, ?_⟩
  simp [idx' i, hd]

theorem vc_of {l : LinkSpec Label} (hl : l ∈ table.links) {x : Route} (hn : x.network = FatTree.dst)
    (hpre : Pre l.label x) :
    Triple (xfer l.main (configAt snapshot l.sender) (configAt snapshot l.receiver) l.session x) True
      (Post l.label l.session.remoteIp) (Err l.label) :=
  table_vc l hl x (fun p hp => by simp only [table, Option.some.injEq] at hp; rw [hn, hp]) hpre

theorem role_e00_of_not_bgp {k : Nat} {x : Route} (hx : P k x) (hb : x.isBgpRoute = false) :
    roleOf k = .e00 := by
  cases h : roleOf k with
  | e00 => rfl
  | _ =>
    have := (iface_bgp (by simp [h]) (show iface (roleOf k) x from hx)).1
    rw [hb] at this; cases this

theorem iface_e00_of {k : Nat} {x : Route} (hx : P k x) (he : roleOf k = .e00) : iface .e00 x := by
  have h2 : iface (roleOf k) x := hx
  rw [he] at h2; exact h2

/-- What a neighbor sends of the routes of its interface stays in the receiver's. -/
theorem sendFits' (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (fun z => P network.routers[i].index z ∧ z.isBgpRoute = true) k l.session.reverse
      network.routers[i].config
      l.session x := by
  rw [idx i, cfg i]
  have hn := net_of_inBlock hin
  refine sendFitsP_of_main (cfg' hk) ?_ ?_
  · cases hb : x.isBgpRoute with
    | true =>
      have ht := vc_of (keep_mem i hl) hn ⟨hx, hb⟩
      exact triple_mono ht fun o ho z hz => ho z hz
    | false =>
      have he := role_e00_of_not_bgp hx hb
      exact triple_bgp_none (iface_e00_bgp (iface_e00_of hx he) hb).1
  · intro hb
    have he := role_e00_of_not_bgp hx hb
    have hx' : iface .e00 x := iface_e00_of hx he
    refine ⟨(iface_e00_bgp hx' hb).2, ?_⟩
    have ht := vc_of (keepMain_mem i hl he) hn ⟨hx, hb⟩
    exact triple_mono ht fun o ho z hz => ho z hz

theorem sendFits (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (P network.routers[i].index) k l.session.reverse network.routers[i].config
      l.session x :=
  (sendFits' i hl hk hx hin).mono fun _ h => h.1

/-! ## Each router's conditions for the invariant -/

/-- No route comes from outside the network. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

theorem e00Ok_of (i : Fin network.size) : e00Ok network.routers[i] i.val = true :=
  (rok i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem e00_facts (i : Fin network.size) (h : i.val = e00) :
    (∀ c ∈ network.routers[i].base, c.bgp = none ∧ c.generated = false) ∧
    dstConnOk network.routers[i] = true ∧
    ∃ p, network.routers[i].bgp = some p ∧ p.redistributionPolicy = some redistName ∧
      p.independentNetworkPolicy = none := by
  have he := e00Ok_of i
  simp only [e00Ok, h, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Array.all_eq_true'] at he
  obtain ⟨⟨⟨_, hb⟩, hd⟩, hp⟩ := he
  refine ⟨fun c hc => by simpa using hb c hc, hd, ?_⟩
  revert hp
  cases network.routers[i].bgp with
  | none => intro hp; cases hp
  | some p =>
    intro hp
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hp
    exact ⟨p, rfl, hp⟩

theorem base_outside (i : Fin network.size) (h : i.val ≠ e00) :
    ∀ c ∈ network.routers[i].base, outside c.network = true := by
  have he := e00Ok_of i
  simp only [e00Ok, beq_iff_eq, h, ↓reduceIte, Bool.and_eq_true, Array.all_eq_true'] at he
  exact he.2

theorem iface_e00_nobgp {y : Route} (hb : y.bgp = none) (hg : y.generated = false) :
    iface .e00 y := by
  simp only [iface, Clean, Route.asPath, Route.communities, hb, Option.map_none, Option.getD_none,
    hg]
  refine ⟨rfl, ?_, ⟨?_, ?_⟩, trivial, fun a h => by cases h⟩ <;> simp [CommunitySet.contains]

theorem fits_base (i : Fin network.size) :
    ∀ y ∈ network.routers[i].base, FitsP block (P network.routers[i].index) y := by
  intro y hy hin
  rw [idx i]
  by_cases h : i.val = e00
  · obtain ⟨hb, -⟩ := e00_facts i h
    show iface (roleOf i) y
    rw [h, roleOf_e00]
    exact iface_e00_nobgp (hb y hy).1 (hb y hy).2
  · have := base_outside i h y hy
    simp [outside, outsideB, InBlock] at this hin
    rw [this] at hin; cases hin

theorem bgp_of (i : Fin network.size) : ∃ p, network.routers[i].bgp = some p ∧
    p.aggregates.all (outside ·.network) = true ∧ (Bgp.ribSettings p).multipath = false := by
  have h := (rok i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  revert h
  cases network.routers[i].bgp with
  | none => intro h; cases h
  | some p =>
    intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨p, rfl, h⟩

theorem link_facts (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    l.sender < network.size ∧ l.sender ≠ i.val ∧ l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outside ·.network) = true ∧
      connOk network.routers[i] l = true :=
  (rok i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl

theorem origination (i : Fin network.size) : ∀ p, network.routers[i].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination network.routers[i].config p →
    ∀ pol, name.bind network.routers[i].config.routingPolicies.find? = some pol →
    ∀ x, P network.routers[i].index x → InBlock block x →
    FitsOptP block (P network.routers[i].index)
      (Bgp.redistribute network.routers[i].config p pol mech x) := by
  intro p hp name mech hmem pol hpol x hx hin
  rw [idx i] at hx ⊢
  by_cases h : i.val = e00
  · obtain ⟨-, -, p', hp', hred, hind⟩ := e00_facts i h
    rw [hp] at hp'; cases hp'
    have hexp := (rok i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hred, cfg i] at hpol
      simp only [Option.bind_some] at hpol
      have hpol' : pol = pol00 := by
        rw [h] at hpol; simp [pol00, hpol]
      subst hpol'
      have hro : roleOf i = .e00 := by rw [h]; exact roleOf_e00
      have hx' : iface .e00 x := iface_e00_of hx hro
      rw [cfg i, h]
      have ht := e00_keep p x (net_of_inBlock hin) hx'
      refine fitsOptP_of_triple (triple_mono ht fun o ho z hz => ?_)
      show iface (roleOf e00) z
      rw [roleOf_e00]; exact (ho z hz).1
    · rw [hind] at hpol; cases hpol
  · have := (iface_bgp (roleOf_ne h) hx).1
    rw [redistribute_bgp this]
    intro y hy; cases hy

theorem blockRouter (i : Fin network.size) : BlockRouterP network block P M network.routers[i] where
  base := fits_base i
  statics := (rok i).2.2.2.2.2.2.2.2.1
  generated := (rok i).2.2.2.2.2.2.2.2.2.1
  ospfLocal := (rok i).2.2.2.2.2.2.2.2.2.2.1
  isisLocal1 := (rok i).2.2.2.2.2.2.2.2.2.2.2.1
  isisLocal2 := (rok i).2.2.2.2.2.2.2.2.2.2.2.2.1
  ospfOwn := by
    have h1 : network.routers[i.val].ospf = none := (rok i).2.2.2.2.1
    simp [OspfOwnP, h1]
  isisOwn := by
    have h1 : network.routers[i.val].isis = none := (rok i).2.2.2.2.2.1
    simp [IsisOwnP, h1]
  bgp := {
    announcements := (rok i).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    aggregates := by
      intro p hp
      obtain ⟨p', hp', hagg, -⟩ := bgp_of i
      rw [hp] at hp'; cases hp'; exact hagg
    origination := origination i
    external := by
      intro ip s hs
      rw [(rok i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hs; simp at hs
    addPaths := fun l hl _ _ => (link_facts i hl).2.2.1
    generated := fun l hl _ _ => (link_facts i hl).2.2.2.1
    send := fun l hl k hk x hx hin => sendFits i hl hk hx hin }

/-! ## The invariant -/

def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP block (P v.val) x

theorem states_keeps {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP block (P k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

theorem step_keeps (i : Fin network.size) {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (h : network.routers[i].step network.routers (network.states Y) #[] = .ok st) :
    KeepsBlockP block (P i) st := by
  have := step_blockP h (blockRouter i) (by rw [idx i]; exact states_keeps hY i) (by simp)
    (fun l hl => by rw [(rok i).2.2.2.2.2.2.1] at hl; simp at hl)
    (fun l hl => by rw [(rok i).2.2.2.2.2.2.2.1] at hl; simp at hl)
    (fun l _ => states_keeps hY l.sender)
  rwa [idx i] at this

theorem stepCheck_true : network.stepCheck = true := by native_decide

theorem update_eq (i : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[i].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network stepCheck_true i Y #[] (by simp)

end FatTree.Guarded.K12.Proof
