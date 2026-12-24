import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.runs.trial.Origin

/-!
# The CB-graph of the network

The invariant of router `v` is `KeepsBlockP blk (P v)`: its routes for the destination satisfy
the predicate of its tier (`PT`). The converged predicates are

* `conn`: the addresses of the router's BGP neighbors resolve in its main RIB (a CB-root: the
  connected routes of the links);
* `orig`: `edge0_0`'s main RIB holds its connected route for the destination (a CB-root);
* `sel`: the router has a best path for the destination, a BGP route: at `edge0_0` a CB-root,
  from `orig`; elsewhere a CB-edge from a neighbor's `sel` over a link that delivers a route
  (`delivers`), with the router's own `conn`.

The conditions about the routes the links carry are the hypothesis `hvc` (proved by
`link_classes`), and those about what `edge0_0` originates are `redist_fits` and `redist_some`
(proved by `route_vc`). The facts checked by `native_decide` are about the structure of the
network: indices, processes, sessions, connected routes and configurations.
-/

attribute [local irreducible] FatTree.Irregular.K12.network FatTree.Irregular.K12.snapshot

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
  LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The block: the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

theorem inBlock_iff {r : Route} : InBlock blk r ↔ r.network = FatTree.dst := by
  simp [InBlock, blk]

/-- The routes router `i` may hold for the destination. -/
def P (i : Nat) : Route → Prop := PT (tierOf i)

/-- The invariant. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (P v.val) x

/-- The converged predicates. -/
inductive Pr
  | conn
  | orig
  | sel
  deriving DecidableEq

def Q (v : Fin network.size) : Pr → RouterState → Prop
  | .conn, x => ∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .orig, x => ∃ y ∈ x.main, OrigOk y
  | .sel, x => ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ ∃ a, r.bgp = some a

/-! ## Checks on the structure of the network -/

/-- What is checked of a BGP link of router `r`: the sender is a router, the session has no
add-path and advertises inactive routes, generates nothing in the block, and a connected route
of `r` covers the sender's address. -/
def linkOk (r : Router) (l : BgpLink) : Bool :=
  decide (l.sender < network.size) && !l.session.reverse.additionalPaths &&
  l.session.reverse.advertiseInactive &&
  l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
  r.base.any (fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
    decide (c.network = Prefix.make l.session.remoteIp c.network.len))

/-- What is checked of `edge0_0`: its redistribution policies, and its connected route for the
destination. -/
def e00Ok (r : Router) : Bool :=
  (match r.bgp with
    | some p => p.redistributionPolicy == some redistName && p.independentNetworkPolicy.isNone
    | none => false) &&
  r.base.any (fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting &&
    decide (c.network = FatTree.dst) && c.protocol == .connected && c.bgp.isNone && !c.generated)

/-- A check on every router. -/
def allR (p : Fin network.size → Router → Bool) : Bool :=
  (List.finRange network.size).all fun i => p i network.routers[i]

theorem of_allR {p : Fin network.size → Router → Bool} (h : allR p = true) (i : Fin network.size) :
    p i network.routers[i] = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem chk_index : allR (fun i r => r.index == i.val) = true := by native_decide

theorem chk_proc : allR (fun _ r => r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty &&
    r.isisLinks.isEmpty && r.externalPeers.isEmpty && r.announcements.isEmpty) = true := by
  native_decide

theorem chk_statics : allR (fun _ r => r.conditionalStatics.all (outsideB blk ·.network)) = true := by
  native_decide

theorem chk_gen : allR (fun _ r => r.vrf.generatedRoutes.all (outsideB blk ·.network)) = true := by
  native_decide

theorem chk_ospfLocal : allR (fun _ r => r.ospfLocal.all (outsideB blk ·.network)) = true := by
  native_decide

theorem chk_isis1 : allR (fun _ r => r.isisLocal1.all (outsideB blk ·.network)) = true := by
  native_decide

theorem chk_isis2 : allR (fun _ r => r.isisLocal2.all (outsideB blk ·.network)) = true := by
  native_decide

theorem chk_bgp : allR (fun _ r => match r.bgp with
    | some p => p.aggregates.all (outsideB blk ·.network)
    | none => false) = true := by native_decide

theorem chk_base : allR (fun _ r => r.base.all (fun c => c.bgp.isNone && !c.generated)) = true := by
  native_decide

theorem chk_baseOut : allR (fun i r => tierOf i == .e00 || r.base.all (outsideB blk ·.network)) =
    true := by native_decide

theorem chk_e00 : allR (fun i _ => tierOf i != .e00 || i.val == i00) = true := by native_decide

theorem chk_links : allR (fun _ r => r.bgpLinks.all (linkOk r)) = true := by native_decide

theorem chk_cfg : allR (fun i r => decide (i.val < snapshot.configs.size) &&
    uniqueHost snapshot snapshot.configs[i.val]!.hostname &&
    r.config.hostname == snapshot.configs[i.val]!.hostname) = true := by native_decide

theorem tier_i00 : tierOf i00 = .e00 := by native_decide

theorem i00_lt : i00 < network.size := by native_decide

/-- `edge0_0`. -/
def e00 : Fin network.size := ⟨i00, i00_lt⟩

theorem e00_ok : e00Ok network.routers[e00] = true := by native_decide

/-! ## Facts from the checks -/

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  simpa using of_allR chk_index i

theorem network_eq : network = Network.ofSnapshot snapshot (fun _ => true) := by
  unfold FatTree.Irregular.K12.network; rfl

theorem config_mem (i : Fin network.size) : network.routers[i].config ∈ snapshot.configs := by
  have key : ∀ N : Network, N = Network.ofSnapshot snapshot (fun _ => true) →
      ∀ i : Fin N.size, N.routers[i].config ∈ snapshot.configs := by
    intro N hN i; subst hN; exact config_mem_of_ofSnapshot snapshot i
  exact key network network_eq i

theorem config_eq (i : Fin network.size) :
    network.routers[i].config = configAt snapshot i.val := by
  have h := of_allR chk_cfg i
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hlt, hu⟩, hname⟩ := h
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hlt]
  rw [getElem!_pos snapshot.configs i.val hlt] at hu hname
  exact config_eq_of_hostname snapshot (config_mem i) hlt hu hname

theorem tier_e00 {i : Fin network.size} (h : tierOf i.val = .e00) : i = e00 := by
  have := of_allR chk_e00 i
  simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  rcases this with h' | h'
  · exact absurd h h'
  · exact Fin.ext h'

theorem link_ok {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    linkOk network.routers[i] l = true :=
  Array.all_eq_true'.mp (of_allR chk_links i) l hl

theorem link_sender_lt {i : Fin network.size} {l : BgpLink}
    (hl : l ∈ network.routers[i].bgpLinks) : l.sender < network.size := by
  have h := link_ok hl
  simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

theorem get?_some {j : Nat} {k : Router} (hk : network.routers[j]? = some k) :
    ∃ h : j < network.size, network.routers[(⟨j, h⟩ : Fin network.size)] = k := by
  obtain ⟨h, hk⟩ := Array.getElem?_eq_some_iff.mp hk
  exact ⟨h, hk⟩

theorem ospf_none (i : Fin network.size) : network.routers[i].ospf = none ∧
    network.routers[i].isis = none ∧ network.routers[i].ospfLinks = #[] ∧
    network.routers[i].isisLinks = #[] ∧ network.routers[i].externalPeers = #[] ∧
    network.routers[i].announcements = #[] := by
  have h := of_allR chk_proc i
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem bgp_some (i : Fin network.size) : ∃ p, network.routers[i].bgp = some p ∧
    p.aggregates.all (outsideB blk ·.network) = true := by
  have h := of_allR chk_bgp i
  revert h
  cases network.routers[i].bgp with
  | none => intro h; cases h
  | some p => intro h; exact ⟨p, rfl, h⟩

/-! ## Interfaces -/

theorem bgp_of_PT {t : Tier} (ht : t ≠ .e00) {r : Route} (h : PT t r) :
    r.generated = false ∧ ∃ a, r.bgp = some a := by
  cases t with
  | e00 => exact absurd rfl ht
  | a0 => obtain ⟨hg, a, ha, -⟩ := h; exact ⟨hg, a, ha⟩
  | core => obtain ⟨hg, a, ha, -⟩ := h; exact ⟨hg, a, ha⟩
  | ap => obtain ⟨hg, a, ha, -⟩ := h; exact ⟨hg, a, ha⟩
  | edge => exact h

theorem isBgp_of_PT {t : Tier} (ht : t ≠ .e00) {r : Route} (h : PT t r) : r.isBgpRoute = true := by
  obtain ⟨hg, a, ha⟩ := bgp_of_PT ht h
  simp [Route.isBgpRoute, ha, hg]

theorem generated_of_PT {t : Tier} {r : Route} (h : PT t r) : r.generated = false := by
  cases t <;> exact h.1

theorem PT_of_PR {t : Tier} {r : Route} (h : PR t r) : PT t r := by
  cases t <;> first | exact h.elim | exact h

/-! ## The link conditions -/

theorem spec_mem {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    ({ sender := l.sender, receiver := i.val, session := l.session,
       label := labelOf l.sender i.val } : LinkSpec Label) ∈ table.links ∧
    (tierOf l.sender = .e00 →
      ({ sender := l.sender, receiver := i.val, session := l.session, main := true,
         label := { labelOf l.sender i.val with deliver := false } } : LinkSpec Label) ∈
        table.links) := by
  have hr : network.routers[i] ∈ network.routers.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem _)
  have hidx := index_eq i
  constructor
  · show _ ∈ links
    refine List.mem_flatMap.mpr ⟨_, hr, List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩⟩
    rw [hidx]
    split <;> simp
  · intro he
    show _ ∈ links
    refine List.mem_flatMap.mpr ⟨_, hr, List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩⟩
    rw [hidx]
    simp [he]

theorem triple_imp {α : Type} {x : EvalM α} {Q R : α → Prop} {E F : String → Prop}
    (ht : Triple x True Q E) (hQ : ∀ a, Q a → R a) (hE : ∀ e, E e → F e) : Triple x True R F := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQ a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => hE m (Triple.iff.mp ht trivial)

theorem post_fits {t : EvalM (Option Route)} {lab : Label} {ip : Ip}
    (h : Triple t True (Post lab ip) (Err lab)) :
    Triple t True (fun o => ∀ z, o = some z → PR lab.dst z) (fun _ => True) := by
  unfold Post at h
  split at h
  · refine triple_imp h ?_ (fun _ _ => trivial)
    rintro o ⟨z, rfl, -, hz⟩ z' hz'
    cases hz'
    exact hz
  · exact triple_imp h (fun _ h => h) (fun _ _ => trivial)

section

variable (hvc : ∀ l ∈ table.links, table.Vc l)
include hvc

/-- The condition of a BGP link, on a route of the sender's interface. -/
theorem link_triple {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {x : Route} (hnet : x.network = FatTree.dst) (hpre : PT (tierOf l.sender) x)
    (hb : ∃ a, x.bgp = some a) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot i.val) l.session x) True
      (Post (labelOf l.sender i.val) l.session.remoteIp) (Err (labelOf l.sender i.val)) := by
  refine hvc _ (spec_mem hl).1 x (fun p hp => by cases hp; exact hnet) ?_
  show if (labelOf l.sender i.val).deliver then _ else _
  split
  · exact ⟨hpre, hb⟩
  · exact hpre

/-- The condition of the direct export of a main-RIB route by `edge0_0`. -/
theorem main_triple {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (he : tierOf l.sender = .e00) {x : Route} (hnet : x.network = FatTree.dst)
    (hpre : PT (tierOf l.sender) x) :
    Triple (transferMain (configAt snapshot l.sender) (configAt snapshot i.val) l.session x) True
      (fun o => ∀ z, o = some z → PR (tierOf i.val) z) (fun _ => True) := by
  have h := hvc _ ((spec_mem hl).2 he) x (fun p hp => by cases hp; exact hnet) hpre
  exact triple_imp h (fun _ h => h) (fun _ _ => trivial)

/-- What a router sends over a link of router `i` fits what `i` may receive. -/
theorem send_fits {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (PR (tierOf i.val)) k l.session.reverse network.routers[i].config l.session x := by
  obtain ⟨hlt, rfl⟩ := get?_some hk
  have hnet := inBlock_iff.mp hin
  have hcu := config_eq ⟨l.sender, hlt⟩
  rw [config_eq i]
  refine sendFitsP_of_main hcu ?_ ?_
  · cases hxb : x.bgp with
    | none => exact triple_bgp_none hxb
    | some a => exact post_fits (link_triple hvc hl hnet hx ⟨a, hxb⟩)
  · intro hnb
    by_cases he : tierOf l.sender = .e00
    · exact ⟨generated_of_PT hx, main_triple hvc hl he hnet hx⟩
    · rw [isBgp_of_PT he hx] at hnb; cases hnb

end

/-! ## The invariant -/

theorem states_keeps {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP blk (P k) (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact hY ⟨k, h⟩
  · exact keepsBlockP_empty

theorem states_self (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

/-- What `edge0_0` originates for the destination: a route of its interface, with BGP
attributes. -/
theorem e00_origination (i : Fin network.size) (ht : tierOf i.val = .e00) {p : BgpProcess}
    (hp : network.routers[i].bgp = some p) {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination network.routers[i].config p) {pol : RoutingPolicy}
    (hpol : name.bind network.routers[i].config.routingPolicies.find? = some pol) {x : Route}
    (hin : InBlock blk x) :
    FitsOptP blk (fun z => PT .e00 z ∧ ∃ a, z.bgp = some a)
      (Bgp.redistribute network.routers[i].config p pol mech x) := by
  have hi := tier_e00 ht
  subst hi
  have he := e00_ok
  unfold e00Ok at he
  rw [hp] at he
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at he
  obtain ⟨⟨hred, hind⟩, -⟩ := he
  have hcfg : network.routers[e00].config = cfg108 := (config_eq e00).trans cfg108_eq
  rw [hcfg] at hnm hpol ⊢
  unfold bgpOrigination at hnm
  have hname : name = some redistName ∧ mech = .redistribute := by
    split at hnm <;> simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
    · rcases hnm with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact ⟨h1.trans hred, h2⟩
      · rw [h1, hind] at hpol; cases hpol
    · exact ⟨hnm.1.trans hred, hnm.2⟩
  obtain ⟨rfl, rfl⟩ := hname
  simp only [Option.bind_some, pol108_eq, Option.some.injEq] at hpol
  subst hpol
  exact fitsOptP_of_triple (redist_fits p x (inBlock_iff.mp hin))

/-- The conditions of `step_blockP` on router `i`. -/
theorem blockRouter (hvc : ∀ l ∈ table.links, table.Vc l) (i : Fin network.size) :
    BlockRouterP network blk P (fun _ _ _ => False) network.routers[i] := by
  obtain ⟨hospf, hisis, -, -, hext, hann⟩ := ospf_none i
  simp only [Fin.getElem_fin] at hospf hisis hext hann
  have hidx := index_eq i
  refine ⟨?_, of_allR chk_statics i, of_allR chk_gen i, of_allR chk_ospfLocal i,
    of_allR chk_isis1 i, of_allR chk_isis2 i, ?_, ?_, ?_⟩
  · intro y hy hin
    rw [hidx]
    have hb := Array.all_eq_true'.mp (of_allR chk_base i) y hy
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hb
    by_cases ht : tierOf i.val = .e00
    · show PT (tierOf i.val) y
      rw [ht]
      exact ⟨hb.2, fun a ha => by rw [hb.1] at ha; cases ha⟩
    · have ho := of_allR chk_baseOut i
      simp only [Bool.or_eq_true, beq_iff_eq, ht, false_or] at ho
      have := Array.all_eq_true'.mp ho y hy
      simp only [outsideB, Bool.not_eq_true'] at this
      rw [InBlock, this] at hin; cases hin
  · simp only [OspfOwnP, Fin.getElem_fin, hospf]
  · simp only [IsisOwnP, Fin.getElem_fin, hisis]
  · refine ⟨by simp only [Fin.getElem_fin, hann]; simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨p', hp', hagg⟩ := bgp_some i
      rw [hp] at hp'; cases hp'; exact hagg
    · intro p hp name mech hnm pol hpol x hx hin
      rw [hidx] at hx ⊢
      by_cases ht : tierOf i.val = .e00
      · intro z hz hzin
        have := e00_origination i ht hp hnm hpol hin z hz hzin
        show PT (tierOf i.val) z
        rw [ht]; exact this.1
      · intro y hy
        rw [redistribute_bgp (isBgp_of_PT ht hx)] at hy
        cases hy
    · intro ip s hs
      simp only [Fin.getElem_fin, hext] at hs; simp at hs
    · intro l hl k _
      have h := link_ok hl
      simp only [linkOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.1.1.1.2
    · intro l hl k _
      have h := link_ok hl
      simp only [linkOk, Bool.and_eq_true] at h
      exact h.1.2
    · intro l hl k hk x hx hin
      rw [hidx]
      exact (send_fits hvc hl hk hx hin).mono fun z hz => PT_of_PR hz

theorem update_eq (Y : Fin network.size → RouterState) (i : Fin network.size) :
    ∃ st, network.routers[i].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network stepCheck_ok i Y #[] (by simp)

theorem inv_update (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  obtain ⟨st, hst, hupd⟩ := update_eq Y v
  rw [hupd]
  obtain ⟨-, -, hol, hil, -, -⟩ := ospf_none v
  have h := step_blockP hst (blockRouter hvc v) (states_keeps hY _) (by simp)
    (by rw [hol]; simp) (by rw [hil]; simp) (fun l _ => states_keeps hY _)
  rw [index_eq] at h
  exact h

/-! ## CB-roots -/

theorem mem_offered {r : Router} {c : Route} (hc : c ∈ r.base) (stat gens o i e : Array Route) :
    c ∈ r.base ++ stat ++ gens ++ o ++ i ++ e :=
  Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hc))))

/-- **Root `conn`**: after any update, the connected routes of the links resolve the addresses
of the BGP neighbors. -/
theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) :
    Q v .conn (network.system.update v Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_eq Y v
  rw [hupd]
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  intro l hl
  have h := link_ok hl
  simp only [linkOk, Bool.and_eq_true, Array.any_eq_true', beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨c, hc, ⟨⟨⟨⟨hadm, hmet⟩, hnr⟩, hnf⟩, hnet⟩⟩ := h.2
  show Bgp.resolvable (Rib.ofRoutes st.main) l.session.remoteIp = true
  rw [hmain]
  refine resolvable_mainRib (mem_mainRib_zero (mem_offered hc _ _ _ _ _) hnr hadm hmet) hnf
    c.network.len.isLt ?_
  exact hnet

/-- **Root `orig`**: after any update, `edge0_0`'s main RIB holds its connected route for the
destination. -/
theorem orig_update (Y : Fin network.size → RouterState) :
    Q e00 .orig (network.system.update e00 Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_eq Y e00
  rw [hupd]
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  have h := e00_ok
  unfold e00Ok at h
  simp only [Bool.and_eq_true, Array.any_eq_true', beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨c, hc, ⟨⟨⟨⟨⟨⟨hadm, hmet⟩, hnr⟩, hnet⟩, hprot⟩, hbgp⟩, hgen⟩⟩ := h.2
  refine ⟨c, ?_, hnet, hprot, hbgp, hgen⟩
  show c ∈ st.main
  rw [hmain]
  exact mem_mainRib_zero (mem_offered hc _ _ _ _ _) hnr hadm hmet

section
variable (hvc : ∀ l ∈ table.links, table.Vc l)
include hvc

/-- **Root `sel` of `edge0_0`**: once its main RIB holds its connected route for the
destination, `edge0_0` selects a route it originates. -/
theorem sel_e00 (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (horig : Q e00 .orig (Y e00)) : Q e00 .sel (network.system.update e00 Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_eq Y e00
  rw [hupd]
  obtain ⟨_, _, _, _, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨p, hp, hagg⟩ := bgp_some e00
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨y, hy, hyok⟩ := horig
  have he := e00_ok
  unfold e00Ok at he
  rw [hp] at he
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at he
  obtain ⟨⟨hred, -⟩, -⟩ := he
  have hcfg : network.routers[e00].config = cfg108 := (config_eq e00).trans cfg108_eq
  have hnm : (some redistName, OriginMechanism.redistribute) ∈
      bgpOrigination network.routers[e00].config p := by
    unfold bgpOrigination; split <;> simp [hred]
  have hpol : (some redistName).bind network.routers[e00].config.routingPolicies.find? =
      some pol108 := by
    rw [hcfg]; simp [pol108_eq]
  obtain ⟨o, ho, z, rfl⟩ := of_triple_ok (redist_some p y hyok)
  have ho' : Bgp.redistribute network.routers[e00].config p pol108 .redistribute y =
      .ok (some z) := by rw [hcfg]; exact ho
  have hidx := index_eq e00
  have hyold : y ∈ (network.states Y network.routers[e00].index).main := by
    rw [hidx, states_self]; exact hy
  obtain ⟨c, hcm, hcn⟩ := bgpCandidates_orig hc hnm hpol hyold ho'
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hcm
  have hbdst : b.network = FatTree.dst := by
    rw [hbn, hcn, Reasoning.redistribute_network ho']; exact hyok.1
  -- Every candidate for the destination is a BGP route: `edge0_0` originates them, and its
  -- neighbors send it none.
  have hfits := bgpCandidates_fits (Q := fun c => ∃ a, c.bgp = some a) (Pk := P)
    (M := fun _ _ => False) hc (by rw [(ospf_none e00).2.2.2.2.2]; simp) hagg
    (fun name mech hnm pol hpol x _ hin z hz hzin =>
      (e00_origination e00 tier_i00 hp hnm hpol hin z hz hzin).2)
    (fun ip s hs => by rw [(ospf_none e00).2.2.2.2.1] at hs; simp at hs)
    (fun l hl k _ => by
      have h := link_ok hl
      simp only [linkOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.1.1.1.2)
    (fun l hl k _ => by
      have h := link_ok hl
      simp only [linkOk, Bool.and_eq_true] at h
      exact h.1.2)
    (fun l hl k hk x hx hin => (send_fits hvc hl hk hx hin).mono fun z hz => by
      have hz' : PR (tierOf i00) z := hz
      rw [tier_i00] at hz'
      exact hz'.elim)
    (Every.ofKeepsP (states_keeps hY network.routers[e00].index)).1
    (by simp)
    (fun l _ => (Every.ofKeepsP (states_keeps hY _)).1)
    (fun l _ => (Every.ofKeepsP (states_keeps hY _)).2.2.1)
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbbest : b ∈ st.bgpBest := by
    have h2 : st.bgpBest = _ := congrArg Prod.snd heq
    rw [h2]; exact hb
  exact ⟨b, hbbest, hbdst, hfits b hbc (inBlock_iff.mpr hbdst)⟩

/-- **CB-edge `sel`**: over a link from `u` to `v` that delivers a route, once `u` has a best
path for the destination and `v`'s connected routes resolve its neighbors, `v` selects a route
for the destination. -/
theorem sel_edge (u v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hsu : l.sender = u.val) (hdel : delivers (tierOf u.val) (tierOf v.val) = true)
    (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) (hsrc : Q u .sel (Y u))
    (hconn : Q v .conn (Y v)) : Q v .sel (network.system.update v Y #[]) := by
  obtain ⟨b, hb, hbn, a, hba⟩ := hsrc
  have hPb : P u.val b := ((Every.ofKeepsP (hY u)).2.2.1 b hb) (inBlock_iff.mpr hbn)
  have hinv : Inv v (network.system.update v Y #[]) := inv_update hvc v Y #[] rfl hY
  obtain ⟨st, hst, hupd⟩ := update_eq Y v
  rw [hupd] at hinv ⊢
  obtain ⟨_, _, _, _, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨p, hp, -⟩ := bgp_some v
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [hsu]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hd : (labelOf l.sender v.val).deliver = true := by simp [labelOf, hsu, hdel]
  have ht := link_triple hvc hl hbn (by rw [hsu]; exact hPb) ⟨a, hba⟩
  unfold Post at ht
  rw [if_pos hd] at ht
  obtain ⟨e', he', z, hz, hznh, -⟩ := through_of_triple
    (triple_imp ht (fun _ h => h) (fun _ h => by simp [Err, hd] at h))
  have hku : network.routers[u].config = configAt snapshot l.sender := by rw [config_eq, hsu]
  obtain ⟨pu, hpu, -⟩ := bgp_some u
  have hlk := link_ok hl
  simp only [linkOk, Bool.and_eq_true, Bool.not_eq_true'] at hlk
  have hbs : b ∈ (network.states Y l.sender).bgpBest := by rw [hsu, states_self]; exact hb
  have hmem := exports_mem_adv hxs hpu hlk.1.1.1.2 hlk.1.1.2 hbs (by rw [hku]; exact he')
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z =
      true := by
    unfold resolvedIn
    rw [hznh]
    simp only [Bool.or_eq_true]
    right
    rw [index_eq, states_self]
    exact hconn l hl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e' hmem z
    (by rw [config_eq v]; exact hz) hres
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he').1, hbn]
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty hy
  have hbbest : b' ∈ st.bgpBest := by
    have h2 : st.bgpBest = _ := congrArg Prod.snd heq
    rw [h2]; exact hb'
  have hPb' := ((Every.ofKeepsP hinv).2.2.1 b' hbbest) (inBlock_iff.mpr (hb'n.trans hyn))
  have htv : tierOf v.val ≠ .e00 := fun h => by
    rw [h] at hdel; cases tierOf u.val <;> simp [delivers] at hdel
  exact ⟨b', hbbest, hb'n.trans hyn, (bgp_of_PT htv hPb').2⟩

end

/-! ## The CB-graph -/

def roots : List (Root network.size Pr) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
  [{ router := e00, concl := .orig }, { router := e00, own := [.orig], concl := .sel }]

def edgesOf (v : Fin network.size) : List (Edge network.size Pr) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if delivers (tierOf l.sender) (tierOf v.val) then
        some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none
    else none

def edges : List (Edge network.size Pr) := (List.finRange network.size).flatMap edgesOf

theorem mem_edges {e : Edge network.size Pr} (he : e ∈ edges) :
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
      delivers (tierOf e.src.val) (tierOf e.dst.val) = true ∧ e.prem = .sel ∧
      e.own = [.conn] ∧ e.concl = .sel := by
  obtain ⟨v, -, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp he
  split at hle
  · split at hle
    · rename_i h hdel
      cases hle
      exact ⟨l, Array.mem_toList_iff.mp hl, rfl, hdel, rfl, rfl, rfl⟩
    · cases hle
  · cases hle

theorem delivers_ne {t : Tier} : delivers t t = false := by cases t <;> rfl

/-- The CB-graph. -/
def G (hvc : ∀ l ∈ table.links, table.Vc l) :
    SystemCBGraph network.system (FatTree.Quiet network) Pr (show network.system.State from {}) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨l, hl, hs, hdel, -⟩ := mem_edges he
    intro heq
    rw [heq, delivers_ne] at hdel
    cases hdel
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update hvc v Y x hx hY
  root_update r hr Y x hx hY hown := by
    unfold FatTree.Quiet at hx
    subst hx
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨v, rfl⟩ | rfl | rfl
    · exact conn_update v Y
    · exact orig_update Y
    · exact sel_e00 hvc Y hY (hown .orig (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    unfold FatTree.Quiet at hx
    subst hx
    obtain ⟨l, hl, hs, hdel, hprem, hownl, hconcl⟩ := mem_edges he
    rw [hconcl]
    rw [hprem] at hsrc
    exact sel_edge hvc e.src e.dst hl hs hdel Y hY hsrc (hown .conn (by simp [hownl]))

/-- The predicates the property needs: every router selects a route. -/
def targets : List (Fin network.size × Pr) := (List.finRange network.size).map (·, Pr.sel)

theorem chk_conn : (List.finRange network.size).all
    (fun v => decide ((v, Pr.sel) ∈ closure roots edges 10)) = true := by native_decide

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

theorem reach_of (hvc : ∀ l ∈ table.links, table.Vc l) :
    network.system.EventuallyStable (FatTree.Quiet network) network.init
      (FatTree.Reach.Requirement network) := by
  refine (G hvc).eventuallyStable (fun _ => keepsBlockP_empty) targets ?_ _ ?_
  · intro f hf
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hf
    exact connected_of_mem_closure
      (of_decide_eq_true (List.all_eq_true.mp chk_conn v (List.mem_finRange v)))
  · intro Y _ hQ i
    obtain ⟨r, hr, hn, -⟩ := hQ (i, .sel) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    exact ⟨r, hr, hn⟩

end FatTree.Irregular.K12.Sol
