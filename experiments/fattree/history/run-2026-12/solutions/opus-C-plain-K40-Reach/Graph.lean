import experiments.fattree.runs.trial.Tables
import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.spec.Properties.Reach

/-!
# The CB-graph of a fat tree under the policy `plain`

For a network `N` whose links and routers pass the verification conditions and checks in
`Hyps` (proved for the fat tree with 40 pods in `Solution.lean`):

* the invariant of router `v` keeps the destination in its interface (`KeepsBlockP` with
  `Iface` of its class);
* each router has two converged predicates: `false`, its main RIB resolves the addresses of its
  neighbors (and, at `edge0_0`, holds its connected route for the destination), reached in any
  update (a CB-root); and `true`, it selects a route for the destination: at `edge0_0` the one it
  originates (a CB-root that needs its own predicate `false`), elsewhere a shortest-path route,
  over a CB-edge from a neighbor one step closer.
-/

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
open IndexedCBGraph Std.WP

/-- The block of the destination. -/
def blk (q : Prefix) : Bool := q == dst

theorem inBlock_iff {r : Route} : InBlock blk r ↔ r.network = dst := by
  simp [InBlock, blk]

variable (N : Network)

/-- The interface of router `i`. -/
def P (i : Nat) : Route → Prop := Iface (clsAt N i)

/-- A connected route of `edge0_0`'s kind, by computation on a configuration literal. -/
def connB (y : Route) : Bool :=
  y.protocol == .connected && y.bgp.isNone && !y.generated && y.metric == 0 && !y.nonRouting

/-- The structural checks of router `r` at index `v`: on the topology and the configuration
literals. -/
def routerCheck (v : Nat) (r : Router) : Bool :=
  r.index == v &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.all (outsideB blk ·.network)
    | none => false) &&
  r.config.exportBgpFromBgpRib &&
  r.conditionalStatics.all (outsideB blk ·.network) &&
  r.vrf.generatedRoutes.all (outsideB blk ·.network) &&
  r.ospfLocal.all (outsideB blk ·.network) &&
  r.isisLocal1.all (outsideB blk ·.network) &&
  r.isisLocal2.all (outsideB blk ·.network) &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.announcements.all (outsideB blk ·.network) && r.externalPeers.isEmpty &&
  r.bgpLinks.all (fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
    decide (l.sender < N.size) && l.sender != v) &&
  r.base.all (fun y => outsideB blk y.network || (clsOf r.config.hostname == 0 && connB y)) &&
  r.bgpLinks.all (fun l => r.base.any fun s => !s.nonRouting && !s.nonForwarding &&
    s.admin == 0 && s.metric == 0 && s.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩) &&
  (clsOf r.config.hostname != 0 ||
    r.base.any fun s => s.network == dst && connB s && s.admin == 0) &&
  r.bgpLinks.all (fun l1 => r.bgpLinks.all fun l2 =>
    (l1.session.remoteIp == l2.session.remoteIp) == (l1.sender == l2.sender))

/-- The checks of every router. -/
def routersCheck : Bool :=
  (List.range N.size).all fun v => match N.routers[v]? with
    | some r => routerCheck N v r
    | none => true

/-- What a proof for network `N` needs: the structural checks, the verification conditions of
the links (`invTable`, `delTable`), of the selection (`Dominates`) and of `edge0_0`'s
redistribution. -/
structure Hyps : Prop where
  step : N.stepCheck = true
  checks : routersCheck N = true
  inv : ∀ l ∈ (invTable N).links, (invTable N).Vc l
  del : ∀ l ∈ (delTable N).links, (delTable N).Vc l
  dom : ∀ c, 0 < c → c ≤ 5 → Smt.Dominates (Learned c) (Good c)
  redist : ∀ i : Fin N.size, clsAt N i = 0 → ∀ p, N.routers[i].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination N.routers[i].config p →
    ∀ pol, name.bind N.routers[i].config.routingPolicies.find? = some pol →
    ∀ x, Conn x → x.network = dst →
    Triple (Bgp.redistribute N.routers[i].config p pol mech x) True
      (fun o => ∀ y, o = some y → Orig y) (fun _ => True)
  redistSome : ∀ i : Fin N.size, clsAt N i = 0 → ∀ p, N.routers[i].bgp = some p →
    ∃ name mech, (name, mech) ∈ bgpOrigination N.routers[i].config p ∧
    ∃ pol, name.bind N.routers[i].config.routingPolicies.find? = some pol ∧
    ∀ x, Conn x → x.network = dst →
    Triple (Bgp.redistribute N.routers[i].config p pol mech x) True
      (fun o => ∃ y, o = some y ∧ Orig y) (fun _ => False)

variable {N}

theorem clsOf_le (h : String) : clsOf h ≤ 5 := by
  unfold clsOf; (repeat' split) <;> omega

theorem check_of (H : Hyps N) (v : Fin N.size) : routerCheck N v N.routers[v] = true := by
  have := H.checks
  simp only [routersCheck, List.all_eq_true, List.mem_range] at this
  have h := this v.val v.isLt
  simp only [Fin.getElem?_fin, Array.getElem?_eq_getElem v.isLt] at h
  exact h

theorem cfgOf_eq (v : Fin N.size) : cfgOf N v = N.routers[v].config := by
  simp [cfgOf, Array.getElem?_eq_getElem v.isLt]

theorem clsAt_eq (v : Fin N.size) : clsAt N v = clsOf N.routers[v].config.hostname := by
  simp [clsAt, cfgOf_eq]

theorem linksAt_eq (v : Fin N.size) : linksAt N v = N.routers[v].bgpLinks.toList := by
  simp [linksAt, Array.getElem?_eq_getElem v.isLt]

/-- What the checks give about router `r` at index `v`. -/
structure RouterOk (N : Network) (v : Nat) (r : Router) : Prop where
  index : r.index = v
  bgp : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
    p.aggregates.all (outsideB blk ·.network) = true
  fromRib : r.config.exportBgpFromBgpRib = true
  statics : ∀ x ∈ r.conditionalStatics, outsideB blk x.network = true
  generated : ∀ x ∈ r.vrf.generatedRoutes, outsideB blk x.network = true
  ospfLocal : ∀ x ∈ r.ospfLocal, outsideB blk x.network = true
  isisLocal1 : ∀ x ∈ r.isisLocal1, outsideB blk x.network = true
  isisLocal2 : ∀ x ∈ r.isisLocal2, outsideB blk x.network = true
  ospf : r.ospf = none
  isis : r.isis = none
  ospfLinks : r.ospfLinks = #[]
  isisLinks : r.isisLinks = #[]
  announcements : ∀ x ∈ r.announcements, outsideB blk x.network = true
  externalPeers : r.externalPeers = #[]
  links : ∀ l ∈ r.bgpLinks, l.session.reverse.additionalPaths = false ∧
    (∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true) ∧
    l.sender < N.size ∧ l.sender ≠ v
  base : ∀ y ∈ r.base, outsideB blk y.network = true ∨ (clsOf r.config.hostname = 0 ∧ connB y = true)
  resolve : ∀ l ∈ r.bgpLinks, ∃ s ∈ r.base, s.nonRouting = false ∧ s.nonForwarding = false ∧
    s.admin = 0 ∧ s.metric = 0 ∧ s.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩
  dstConn : clsOf r.config.hostname ≠ 0 ∨
    ∃ s ∈ r.base, s.network = dst ∧ connB s = true ∧ s.admin = 0
  ips : ∀ l1 ∈ r.bgpLinks, ∀ l2 ∈ r.bgpLinks, l1.session.remoteIp = l2.session.remoteIp ↔
    l1.sender = l2.sender

theorem routerOk_of {v : Nat} {r : Router} (h : routerCheck N v r = true) : RouterOk N v r := by
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', Array.any_eq_true',
    Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, Array.isEmpty_iff,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hbgp⟩, hrib⟩, hst⟩, hgen⟩, hol⟩, hil1⟩, hil2⟩, hospf⟩, hisis⟩,
    hol'⟩, hil'⟩, hann⟩, hext⟩, hlinks⟩, hbase⟩, hres⟩, hdst⟩, hips⟩ := h
  refine ⟨hidx, ?_, hrib, hst, hgen, hol, hil1, hil2, hospf, hisis, hol', hil', hann, hext,
    ?_, ?_, ?_, ?_, ?_⟩
  · revert hbgp
    split
    · rename_i p hp
      intro h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨p, hp, h.1, h.2⟩
    · intro h; cases h
  · intro l hl
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hlinks l hl
    exact ⟨by simpa using h1, h2, h3, h4⟩
  · intro y hy
    rcases hbase y hy with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  · intro l hl
    obtain ⟨s, hs, h⟩ := hres l hl
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨s, hs, h1, h2, h3, h4, h5⟩
  · rcases hdst with h | ⟨s, hs, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, h.1.1, h.1.2, h.2⟩
  · intro l1 h1 l2 h2
    have h := hips l1 h1 l2 h2
    rw [← beq_iff_eq, h, beq_iff_eq]

theorem ok (H : Hyps N) (v : Fin N.size) : RouterOk N v N.routers[v] :=
  routerOk_of (check_of H v)

/-! ## The invariant -/

variable (N) in
/-- The invariant of router `v`: what it holds for the destination is in its interface. -/
def Inv (v : Fin N.size) (x : RouterState) : Prop := KeepsBlockP blk (P N v) x

theorem states_eq (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) (k : Nat) :
    KeepsBlockP blk (P N k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, ‹_›⟩
  · exact keepsBlockP_empty

theorem learned_bgp {c : Nat} {x : Route} (h : Learned c x) : x.isBgpRoute = true := by
  obtain ⟨_, _, _, _, hg, a, ha, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem orig_bgp {x : Route} (h : Orig x) : x.isBgpRoute = true := by
  obtain ⟨_, hg, _, _, a, ha, _⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem conn_of_connB {y : Route} (h : connB y = true) : Conn y := by
  simp only [connB, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem conn_bgp {x : Route} (h : Conn x) : x.isBgpRoute = false := by
  simp [Route.isBgpRoute, h.2.1]

theorem good_learned {c : Nat} (hc : c ≠ 0) {x : Route} (h : Good c x) : Learned c x := by
  simp only [Good, hc, ↓reduceIte] at h
  exact h.1

theorem iface_learned {c : Nat} (hc : c ≠ 0) {x : Route} (h : Iface c x) : Learned c x := by
  simpa [Iface, hc] using h

theorem mem_invLinks {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) (k : Nat)
    (hk : k = 0 ∨ (clsAt N l.sender = 0 ∧ k = 1)) :
    { sender := l.sender, receiver := v, session := l.session, main := decide (k = 1),
      label := (clsAt N l.sender, clsAt N v, k) } ∈ invLinks N := by
  simp only [invLinks, List.mem_flatMap, List.mem_range]
  refine ⟨v.val, v.isLt, l, by rw [linksAt_eq]; exact Array.mem_toList_iff.mpr hl, ?_⟩
  rcases hk with rfl | ⟨h0, rfl⟩
  · simp
  · simp [h0]

/-- The triple of a link of the invariant's table. -/
theorem inv_triple (H : Hyps N) {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (k : Nat) (hk : k = 0 ∨ (clsAt N l.sender = 0 ∧ k = 1)) (x : Route) (hx : x.network = dst)
    (hpre : PreInv (clsAt N l.sender) k x) :
    Triple (xfer (decide (k = 1)) (cfgOf N l.sender) (cfgOf N v) l.session x) True
      (fun o => ∀ z, o = some z → PostInv (clsAt N l.sender) (clsAt N v) l.session.remoteIp z)
      (fun _ => True) :=
  H.inv _ (mem_invLinks hl k hk) x (fun p hp => by cases hp; exact hx) hpre

/-- What a neighbor sends of its interface, imported, is in `PostInv`. -/
theorem send_inv (H : Hyps N) {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    {k : Router} (hk : N.routers[l.sender]? = some k) {x : Route} (hx : P N l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (PostInv (clsAt N l.sender) (clsAt N v) l.session.remoteIp) k l.session.reverse
      N.routers[v].config l.session x := by
  have hnet : x.network = dst := inBlock_iff.mp hin
  have hw : l.sender < N.size := ((ok H v).links l hl).2.2.1
  have hkc : k.config = cfgOf N l.sender := by
    have : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hw
    rw [hk] at this
    cases this
    simp [cfgOf, Array.getElem?_eq_getElem hw]
  rw [← cfgOf_eq v]
  by_cases hc : clsAt N l.sender = 0
  · have hx' : Conn x ∨ Orig x := by simpa [P, Iface, hc] using hx
    rcases hx' with hx' | hx'
    · refine sendFitsP_of_main hkc (triple_bgp_none hx'.2.1) fun _ => ⟨hx'.2.2.1, ?_⟩
      have := inv_triple H hl 1 (Or.inr ⟨hc, rfl⟩) x hnet (by simp [PreInv, hc, hx'])
      simpa [xfer] using this
    · refine sendFitsP_of_bgp hkc (orig_bgp hx') ?_
      have := inv_triple H hl 0 (Or.inl rfl) x hnet (by simp [PreInv, hc, hx'])
      simpa [xfer] using this
  · have hx' : Learned (clsAt N l.sender) x := iface_learned hc hx
    refine sendFitsP_of_bgp hkc (learned_bgp hx') ?_
    have := inv_triple H hl 0 (Or.inl rfl) x hnet (by simp only [PreInv, hc, ↓reduceIte]; exact hx)
    simpa [xfer] using this

theorem postInv_iface {cw cv : Nat} {ip : Ip} {z : Route} (h : PostInv cw cv ip z) : Iface cv z := by
  unfold PostInv at h
  split at h
  · exact h.elim
  · exact h.1

/-- The conditions of the block invariant at router `v`. -/
theorem blockRouter (H : Hyps N) (v : Fin N.size) :
    BlockRouterP N blk (P N) (fun _ _ _ => False) N.routers[v] := by
  have hok := ok H v
  have hidx : N.routers[v].index = v := hok.index
  refine ⟨?_, Array.all_eq_true'.mpr hok.statics, Array.all_eq_true'.mpr hok.generated,
    Array.all_eq_true'.mpr hok.ospfLocal, Array.all_eq_true'.mpr hok.isisLocal1,
    Array.all_eq_true'.mpr hok.isisLocal2, ?_, ?_, ?_⟩
  · intro y hy hin
    rcases hok.base y hy with h | ⟨h0, hcy⟩
    · exact absurd hin (outside_of_outsideB h)
    · rw [hidx]
      have : clsAt N v = 0 := by rw [clsAt_eq]; exact h0
      simp only [P, Iface, this, ↓reduceIte]
      exact Or.inl (conn_of_connB hcy)
  · have hospf : N.routers[v.val].ospf = none := hok.ospf
    simp [OspfOwnP, hospf]
  · have hisis : N.routers[v.val].isis = none := hok.isis
    simp [IsisOwnP, hisis]
  refine ⟨Array.all_eq_true'.mpr hok.announcements, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', _, h⟩ := hok.bgp
    rw [hp] at hp'; cases hp'
    exact h
  · intro p hp name mech hn pol hpol x hx hin y hy hyin
    rw [hidx] at hx ⊢
    by_cases hc : clsAt N v = 0
    · have hx' : Conn x ∨ Orig x := by simpa [P, Iface, hc] using hx
      rcases hx' with hx' | hx'
      · have := H.redist v hc p hp name mech hn pol hpol x hx' (inBlock_iff.mp hin)
        have hy' := of_triple this hy y rfl
        simp only [P, Iface, hc, ↓reduceIte]
        exact Or.inr hy'
      · rw [redistribute_bgp (orig_bgp hx')] at hy; cases hy
    · have hx' := iface_learned hc hx
      rw [redistribute_bgp (learned_bgp hx')] at hy; cases hy
  · intro ip s hs
    rw [hok.externalPeers] at hs
    simp at hs
  · intro l hl k _
    exact ((hok.links l hl).1)
  · intro l hl k _
    exact Array.all_eq_true'.mpr (hok.links l hl).2.1
  · intro l hl k hk x hx hin
    rw [hidx]
    exact (send_inv H hl hk hx hin).mono fun z hz => postInv_iface hz

theorem quiet_input {v : Fin N.size} {x : Input} (hx : Quiet N v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  simp only [Quiet] at hx
  subst hx
  simp

/-- **Updates keep the invariant.** -/
theorem inv_update (H : Hyps N) (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N v x) (hY : ∀ w, Inv N w (Y w)) : Inv N v (N.system.update v Y x) := by
  obtain ⟨st, hst, hup⟩ := update_ok N H.step v Y x (quiet_input hx)
  rw [hup]
  have hidx : N.routers[v].index = v := (ok H v).index
  have := step_blockP (M := fun _ _ _ => False) hst (blockRouter H v)
    (by rw [hidx]; exact states_keeps hY _)
    (by simp only [Quiet] at hx; subst hx; simp)
    (by intro l hl; rw [(ok H v).ospfLinks] at hl; simp at hl)
    (by intro l hl; rw [(ok H v).isisLinks] at hl; simp at hl)
    (fun l _ => states_keeps hY _)
  rw [hidx] at this
  exact this

/-! ## The converged predicates -/

variable (N) in
/-- Predicate `false`: the main RIB resolves the addresses of the router's neighbors, and at
`edge0_0` holds its connected route for the destination. -/
def QConn (v : Fin N.size) (x : RouterState) : Prop :=
  (∀ l ∈ N.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (clsAt N v = 0 → ∃ c ∈ x.main, c.network = dst ∧ Conn c)

variable (N) in
/-- Predicate `true`: the router selects a route for the destination; `edge0_0` its own, the
others shortest-path routes only, active in their main RIBs. -/
def QRoute (v : Fin N.size) (x : RouterState) : Prop :=
  if clsAt N v = 0 then ∃ b ∈ x.bgpBest, b.network = dst ∧ Orig b
  else (∀ r ∈ x.bgpBest, InBlock blk r → Good (clsAt N v) r) ∧
    (∀ r ∈ x.main, InBlock blk r → Good (clsAt N v) r) ∧
    ∃ b ∈ x.bgpBest, b.network = dst ∧ (Rib.ofRoutes x.main).isActive b = true

variable (N) in
def Q (v : Fin N.size) : Bool → RouterState → Prop
  | false => QConn N v
  | true => QRoute N v

/-- The parts of an update. -/
theorem update_parts (H : Hyps N) (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st ∧
      ∃ p, N.routers[v].bgp = some p ∧ ∃ cands,
        N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
          .ok cands ∧
        (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands
      ∧ ∃ ospfRes isisRes stat gens, st.main = mainRib (N.routers[v].base ++ stat ++ gens ++
        ospfRes ++ isisRes ++ (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter (!·.nonRouting)) := by
  obtain ⟨st, hst, hup⟩ := update_ok N H.step v Y x (quiet_input hx)
  obtain ⟨p, hp, _, _⟩ := (ok H v).bgp
  refine ⟨st, hst, hup, p, hp, ?_⟩
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hst
  have hidx : N.routers[v].index = v := (ok H v).index
  rw [hidx, states_eq] at hbgp
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨cands, hc, heq, ospfRes.2.2.2.2, isisRes.2.2, stat, gens, ?_⟩
  rw [hmain]
  simp only [hp]

/-- **CB-root**: every update gives predicate `false`. -/
theorem conn_root (H : Hyps N) (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N v x) : QConn N v (N.system.update v Y x) := by
  obtain ⟨st, _, hup, p, hp, cands, _, _, ospfRes, isisRes, stat, gens, hmain⟩ :=
    update_parts H v Y x hx
  rw [hup]
  have hok := ok H v
  refine ⟨fun l hl => ?_, fun hc => ?_⟩ <;> rw [hmain]
  · obtain ⟨s, hs, hnr, hnf, ha, hm, hnet⟩ := hok.resolve l hl
    exact resolvable_mainRib (mem_mainRib_zero (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hs))))) hnr ha hm) hnf (by decide) hnet
  · rcases hok.dstConn with h | ⟨s, hs, hnet, hcs, ha⟩
    · exact absurd (by rw [← clsAt_eq]; exact hc) h
    · have hc' := conn_of_connB hcs
      exact ⟨s, mem_mainRib_zero (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hs))))) hc'.2.2.2.2 ha hc'.2.2.2.1, hnet, hc'⟩

theorem inv_main {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) (k : Nat) :
    Every (FitsP blk (P N k)) (N.states Y k).main :=
  (Every.ofKeepsP (states_keeps hY k)).1

theorem inv_best {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) (k : Nat) :
    Every (FitsP blk (P N k)) (N.states Y k).bgpBest :=
  (Every.ofKeepsP (states_keeps hY k)).2.2.1

/-- **CB-root of `edge0_0`**: once its main RIB holds its connected route, an update selects
the route it originates. -/
theorem orig_root (H : Hyps N) (v : Fin N.size) (hc : clsAt N v = 0)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N w (Y w))
    (hown : QConn N v (Y v)) : QRoute N v (N.system.update v Y x) := by
  obtain ⟨st, _, hup, p, hp, cands, hcands, hsel, _⟩ := update_parts H v Y x hx
  rw [hup]
  simp only [QRoute, hc, ↓reduceIte]
  have hok := ok H v
  have hidx : N.routers[v].index = v := hok.index
  -- Every candidate for the destination is the route `edge0_0` originates.
  have hfit : Every (FitsP blk Orig) cands := by
    refine bgpCandidates_fits (Pold := P N v) (Pk := P N) (M := fun _ _ => False) hcands
      (Array.all_eq_true'.mpr hok.announcements) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · obtain ⟨p', hp', _, h⟩ := hok.bgp
      rw [hp] at hp'; cases hp'
      exact h
    · intro name mech hn pol hpol y hy hin z hz _
      have hy' : Conn y ∨ Orig y := by simpa [P, Iface, hc] using hy
      rcases hy' with hy' | hy'
      · exact of_triple (H.redist v hc p hp name mech hn pol hpol y hy' (inBlock_iff.mp hin)) hz z rfl
      · rw [redistribute_bgp (orig_bgp hy')] at hz; cases hz
    · intro ip s hs
      rw [hok.externalPeers] at hs
      simp at hs
    · intro l hl k _
      exact (hok.links l hl).1
    · intro l hl k _
      exact Array.all_eq_true'.mpr (hok.links l hl).2.1
    · intro l hl k hk y hy hin
      refine (send_inv H hl hk hy hin).mono fun z hz => ?_
      simp only [PostInv, hc, ↓reduceIte] at hz
    · have := (Every.ofKeepsP (hY v)).1
      exact this
    · simp only [Quiet] at hx; subst hx; simp
    · exact fun l _ => inv_main hY l.sender
    · exact fun l _ => inv_best hY l.sender
  -- `edge0_0` originates its route from its connected route.
  obtain ⟨c, hcm, hcn, hcc⟩ := hown.2 hc
  obtain ⟨name, mech, hn, pol, hpol, ht⟩ := H.redistSome v hc p hp
  obtain ⟨o, ho, y, rfl, hy⟩ := of_triple_ok (ht c hcc hcn)
  obtain ⟨z, hz, hzn⟩ := bgpCandidates_orig hcands hn hpol hcm ho
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hz
  have hbst : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  have hbnet : b.network = dst := by
    rw [hbn, hzn, Reasoning.redistribute_network ho, hcn]
  exact ⟨b, hbst, hbnet, hfit b (mem_selectBgp (Or.inr hb)) (inBlock_iff.mpr hbnet)⟩

theorem mem_delLinks {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (hd : dist (clsAt N l.sender) + 1 = dist (clsAt N v)) :
    { sender := l.sender, receiver := v, session := l.session, main := false,
      label := (clsAt N l.sender, clsAt N v, 0) } ∈ delLinks N := by
  simp only [delLinks, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨v.val, v.isLt, l, by rw [linksAt_eq]; exact Array.mem_toList_iff.mpr hl, ?_⟩
  simp [hd]

theorem sender_lt (H : Hyps N) {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    l.sender < N.size := ((ok H v).links l hl).2.2.1

theorem router_of (H : Hyps N) {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    {k : Router} (hk : N.routers[l.sender]? = some k) : k = N.routers[l.sender]'(sender_lt H hl) := by
  rw [Array.getElem?_eq_getElem (sender_lt H hl)] at hk
  cases hk; rfl

theorem cfg_of (H : Hyps N) {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    {k : Router} (hk : N.routers[l.sender]? = some k) : k.config = cfgOf N l.sender := by
  rw [router_of H hl hk]
  simp [cfgOf, Array.getElem?_eq_getElem (sender_lt H hl)]

theorem learned_local {c : Nat} {x : Route} (h : Learned c x) :
    (x.bgp.getD {}).isTrackableLocal = false := by
  obtain ⟨_, _, _, _, _, a, ha, _, _, _, _, hm, _⟩ := h
  simp [ha, BgpAttrs.isTrackableLocal, hm]

/-- **CB-edge**: once the router one step closer selects shortest-path routes and the
router's main RIB resolves its neighbors, an update selects shortest-path routes. -/
theorem route_edge (H : Hyps N) (u v : Fin N.size) (l : BgpLink)
    (hl : l ∈ N.routers[v].bgpLinks) (hlu : l.sender = u.val) (hcv : clsAt N v ≠ 0)
    (hd : dist (clsAt N u) + 1 = dist (clsAt N v))
    (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N w (Y w))
    (hsrc : QRoute N u (Y u)) (hown : QConn N v (Y v)) : QRoute N v (N.system.update v Y x) := by
  obtain ⟨st, hst, hup, p, hp, cands, hcands, hsel, _⟩ := update_parts H v Y x hx
  rw [hup]
  simp only [QRoute, hcv, ↓reduceIte]
  have hok := ok H v
  have hidx : N.routers[v].index = v := hok.index
  have hcv5 : clsAt N v ≤ 5 := by rw [clsAt_eq]; exact clsOf_le _
  -- What the candidates are.
  let ipu := l.session.remoteIp
  let Q' : Route → Prop := fun z =>
    Iface (clsAt N v) z ∧ (rfOf z = some (.ip ipu) → Good (clsAt N v) z)
  let Pu : Route → Prop := if clsAt N u = 0 then P N u else Good (clsAt N u)
  let Pk : Nat → Route → Prop := fun w => if w = u.val then Pu else P N w
  have hYu : N.states Y u.val = Y u := states_eq Y u
  have hsend : ∀ l' ∈ N.routers[v].bgpLinks, ∀ k, N.routers[l'.sender]? = some k →
      ∀ y, Pk l'.sender y → InBlock blk y →
      SendFitsP blk Q' k l'.session.reverse N.routers[v].config l'.session y := by
    intro l' hl' k hk y hy hin
    by_cases hw : l'.sender = u.val
    · have hip : l'.session.remoteIp = ipu := (hok.ips l' hl' l hl).mpr (hw.trans hlu.symm)
      simp only [Pk, hw, ↓reduceIte, Pu] at hy
      by_cases hcu : clsAt N u = 0
      · simp only [hcu, ↓reduceIte] at hy
        have hy' : P N l'.sender y := by rw [hw]; exact hy
        refine (send_inv H hl' hk hy' hin).mono fun z hz => ?_
        have hcw : clsAt N l'.sender = 0 := by rw [hw]; exact hcu
        simp only [PostInv, hcv, ↓reduceIte] at hz
        exact ⟨hz.1, fun _ => hz.2.2 hcw⟩
      · simp only [hcu, ↓reduceIte] at hy
        have hd' : dist (clsAt N l'.sender) + 1 = dist (clsAt N v) := by rw [hw]; exact hd
        have ht := H.del _ (mem_delLinks hl' hd') y
          (fun q hq => by cases hq; exact inBlock_iff.mp hin) (by simp only [delTable, hw]; exact hy)
        simp only [delTable, xfer] at ht
        rw [← cfgOf_eq v]
        refine sendFitsP_of_bgp (cfg_of H hl' hk) (learned_bgp (good_learned hcu hy))
          (triple_weaken ht ?_)
        rintro z ⟨hg, _, _⟩
        exact ⟨by simp only [Iface, hcv, ↓reduceIte]; exact good_learned hcv hg, fun _ => hg⟩
    · simp only [Pk, hw, ↓reduceIte] at hy
      refine (send_inv H hl' hk hy hin).mono fun z hz => ?_
      simp only [PostInv, hcv, ↓reduceIte] at hz
      refine ⟨hz.1, fun hrf => absurd ?_ hw⟩
      have : l'.session.remoteIp = ipu := by
        have := hz.2.1.symm.trans hrf
        simpa using this
      exact ((hok.ips l' hl' l hl).mp this).trans hlu
  have hPk : ∀ l' ∈ N.routers[v].bgpLinks, Every (FitsP blk (Pk l'.sender)) (N.states Y l'.sender).main ∧
      Every (FitsP blk (Pk l'.sender)) (N.states Y l'.sender).bgpBest := by
    intro l' hl'
    by_cases hw : l'.sender = u.val
    · simp only [Pk, hw, ↓reduceIte, Pu]
      by_cases hcu : clsAt N u = 0
      · simp only [hcu, ↓reduceIte]
        exact ⟨inv_main hY u, inv_best hY u⟩
      · simp only [hcu, ↓reduceIte]
        simp only [QRoute, hcu, ↓reduceIte] at hsrc
        rw [hYu]
        exact ⟨fun r hr hin => hsrc.2.1 r hr hin, fun r hr hin => hsrc.1 r hr hin⟩
    · simp only [Pk, hw, ↓reduceIte]
      exact ⟨inv_main hY _, inv_best hY _⟩
  have hfit : Every (FitsP blk Q') cands := by
    refine bgpCandidates_fits (Pold := P N v) (Pk := Pk) (M := fun _ _ => False) hcands
      (Array.all_eq_true'.mpr hok.announcements) ?_ ?_ ?_ ?_ ?_ hsend ?_ ?_
      (fun l' hl' => (hPk l' hl').1) (fun l' hl' => (hPk l' hl').2)
    · obtain ⟨p', hp', _, h⟩ := hok.bgp
      rw [hp] at hp'; cases hp'
      exact h
    · intro name mech hn pol hpol y hy hin z hz _
      rw [redistribute_bgp (learned_bgp (iface_learned hcv hy))] at hz; cases hz
    · intro ip s hs
      rw [hok.externalPeers] at hs
      simp at hs
    · intro l' hl' k _
      exact (hok.links l' hl').1
    · intro l' hl' k _
      exact Array.all_eq_true'.mpr (hok.links l' hl').2.1
    · exact (Every.ofKeepsP (hY v)).1
    · simp only [Quiet] at hx; subst hx; simp
  -- The router one step closer sends a shortest-path route.
  have hk : N.routers[l.sender]? = some (N.routers[l.sender]'(sender_lt H hl)) :=
    Array.getElem?_eq_getElem _
  obtain ⟨b, hb, hbn, hgb, hkeep⟩ : ∃ b ∈ (Y u).bgpBest, b.network = dst ∧ Good (clsAt N u) b ∧
      (l.session.reverse.advertiseInactive ||
        ((N.routers[l.sender]'(sender_lt H hl)).config.exportBgpFromBgpRib &&
          (b.bgp.map (·.receivedFrom)) == some .self) ||
        (match (N.routers[l.sender]'(sender_lt H hl)).bgp with
          | some p' => Bgp.isReflectable b p'.clientToClientReflection l.session.reverse
          | none => false) ||
        (Rib.ofRoutes (Y u).main).isActive b) = true := by
    by_cases hcu : clsAt N u = 0
    · simp only [QRoute, hcu, ↓reduceIte] at hsrc
      obtain ⟨b, hb, hbn, hob⟩ := hsrc
      refine ⟨b, hb, hbn, by simp only [Good, hcu, ↓reduceIte]; exact hob, ?_⟩
      have hrib : (N.routers[l.sender]'(sender_lt H hl)).config.exportBgpFromBgpRib = true := by
        have := (ok H u).fromRib
        simp only [hlu]
        exact this
      obtain ⟨_, _, _, _, a, ha, _, _, hrf, _⟩ := hob
      simp [hrib, ha, hrf]
    · simp only [QRoute, hcu, ↓reduceIte] at hsrc
      obtain ⟨hgood, _, b, hb, hbn, hact⟩ := hsrc
      exact ⟨b, hb, hbn, hgood b hb (inBlock_iff.mpr hbn), by simp [hact]⟩
  have ht := H.del _ (mem_delLinks hl (by rw [hlu]; exact hd)) b
    (fun q hq => by cases hq; exact hbn) (by simp only [delTable, hlu]; exact hgb)
  simp only [delTable, xfer] at ht
  obtain ⟨e, he, z, hz, hgz, hnh, hrf⟩ := through_of_triple ht
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨pu, hpu, _, _⟩ := (ok H u).bgp
  have hpu' : (N.routers[l.sender]'(sender_lt H hl)).bgp = some pu := by
    simp only [hlu]; exact hpu
  have hxs' : (N.routers[l.sender]'(sender_lt H hl)).exports (Y u) l.session.reverse = .ok xs := by
    rw [← hYu, ← hlu]; exact hxs
  have hemem : e ∈ xs := by
    refine exports_mem_keep hxs' hpu' (hok.links l hl).1 hb ?_ ?_
    · simp only [hpu'] at hkeep; exact hkeep
    · rw [cfg_of H hl hk]; exact he
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    simp only [resolvedIn, hnh, Bool.or_eq_true]
    exact Or.inr (hown.1 l hl)
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hemem z
    (by rw [cfgOf_eq v] at hz; exact hz) hres
  have hzn : z.network = dst := by
    rw [(Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hbn]
  have hyn : y.network = dst := by
    have := congrArg (·.1) hyk; simp only [sourceKey] at this; rw [this, hzn]
  have hyrf : rfOf y = some (.ip ipu) := by
    have := congrArg (·.2.1) hyk; simp only [sourceKey] at this
    simp only [rfOf, this]; exact hrf
  have hgy : Good (clsAt N v) y := (hfit y hy (inBlock_iff.mpr hyn)).2 hyrf
  -- Selection.
  have hall := selectBgp_dominant_of (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (p := dst) (C := Learned (clsAt N v)) (S := Good (clsAt N v))
    (fun c hc hn => iface_learned hcv (hfit c hc (inBlock_iff.mpr hn)).1)
    (fun c hc => learned_local hc) ⟨y, hy, hyn, hgy⟩ (H.dom _ (Nat.pos_of_ne_zero hcv) hcv5)
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    have := congrArg Prod.snd hsel; simpa using this
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hbest] at hall hb'
  have hgoodBest : ∀ r ∈ st.bgpBest, InBlock blk r → Good (clsAt N v) r :=
    fun r hr hin => hall r hr (inBlock_iff.mp hin)
  -- The main RIB.
  have hbase : N.routers[v].base.all (outsideB blk ·.network) = true := by
    refine Array.all_eq_true'.mpr fun y hy => ?_
    rcases hok.base y hy with h | ⟨h0, _⟩
    · exact h
    · exact absurd (by rw [clsAt_eq]; exact h0) hcv
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP (M := fun _ _ _ => False) hst (blockRouter H v)
    hbase (by rw [hidx]; exact states_keeps hY _)
    (by intro l hl; rw [hok.ospfLinks] at hl; simp at hl)
    (by intro l hl; rw [hok.isisLinks] at hl; simp at hl)
  obtain ⟨p'', hp'', hmp, _⟩ := hok.bgp
  rw [hp] at hp''; cases hp''
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  simp only [hp, hexp] at hmain
  have hrs : ∀ r ∈ others ++ st.bgpBest.filter (!·.nonRouting), InBlock blk r →
      r ∈ st.bgpBest := by
    intro r hr hin
    rcases Array.mem_append.mp hr with hr | hr
    · exact absurd hin (hoth r hr)
    · exact (Array.mem_filter.mp hr).1
  have hgb' := hgoodBest b' hb' (inBlock_iff.mpr (hb'n.trans hyn))
  have hl' := good_learned hcv hgb'
  refine ⟨hgoodBest, ?_, b', hb', hb'n.trans hyn, ?_⟩
  · intro r hr hin
    rw [hmain] at hr
    exact hgoodBest r (hrs r (mem_mainRib hr) hin) hin
  · rw [hmain]
    refine isActive_mainRib (mem_mainRib_of_key ?_ hl'.2.2.2.1 ?_)
    · exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hl'.2.2.2.1]⟩)
    · intro r hr hrn _
      have hin : InBlock blk r := inBlock_iff.mpr (hrn.trans (hb'n.trans hyn))
      have hlr := good_learned hcv (hgoodBest r (hrs r hr hin) hin)
      simp [Rib.mainPreference, hlr.2.1, hlr.2.2.1, hl'.2.1, hl'.2.2.1, Rib.morePreferred]

/-! ## The CB-graph -/

variable (N) in
/-- The CB-roots: predicate `false` of every router, and predicate `true` of `edge0_0`, which
needs its own predicate `false`. -/
def roots : List (Root N.size Bool) :=
  (List.finRange N.size).flatMap fun v =>
    { router := v, own := [], concl := false } ::
      (if clsAt N v = 0 then [{ router := v, own := [false], concl := true }] else [])

variable (N) in
/-- The link of router `v` from a neighbor one step closer to `edge0_0`, if any. -/
def parentLink (v : Nat) : Option BgpLink :=
  (linksAt N v).find? fun l =>
    dist (clsAt N l.sender) + 1 == dist (clsAt N v) && decide (l.sender < N.size)

variable (N) in
/-- The CB-edge into router `v`, over its link from a neighbor one step closer. -/
def edgesAt (v : Fin N.size) : List (Edge N.size Bool) :=
  match parentLink N v with
  | some l => if h : l.sender < N.size then
      [{ src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true }] else []
  | none => []

variable (N) in
/-- The CB-edges. -/
def edges : List (Edge N.size Bool) :=
  (List.finRange N.size).flatMap fun (v : Fin N.size) =>
    if clsAt N v = 0 then [] else edgesAt N v

variable (N) in
/-- The predicates to converge: predicate `true` of every router. -/
def targets : List (Fin N.size × Bool) := (List.finRange N.size).map fun v => (v, true)

/-- Every element of `ts` is one of `known`. -/
def allIn {α : Type} [DecidableEq α] (ts known : List α) : Bool := ts.all fun f => decide (f ∈ known)

variable (N) in
/-- Every target is derived from the roots along the edges within six rounds, by computation
on the CB-graph's structure. -/
def connectedCheck : Bool :=
  allIn (targets N) (closure (roots N) (edges N) 6)

theorem mem_roots {r : Root N.size Bool} (hr : r ∈ roots N) :
    (r = { router := r.router, own := [], concl := false }) ∨
      (clsAt N r.router = 0 ∧ r = { router := r.router, own := [false], concl := true }) := by
  simp only [roots, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons] at hr
  obtain ⟨v, hv⟩ := hr
  rcases hv with rfl | hv
  · exact Or.inl rfl
  · split at hv
    · simp only [List.mem_singleton] at hv
      subst hv
      exact Or.inr ⟨‹_›, rfl⟩
    · cases hv

theorem mem_edges {e : Edge N.size Bool} (he : e ∈ edges N) :
    clsAt N e.dst ≠ 0 ∧ ∃ l ∈ N.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
      dist (clsAt N e.src) + 1 = dist (clsAt N e.dst) ∧
      e = { src := e.src, prem := true, dst := e.dst, own := [false], concl := true } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, hv⟩ := he
  split at hv
  · cases hv
  · rename_i hc
    unfold edgesAt at hv
    split at hv
    · rename_i l hpl
      split at hv
      · rename_i hlt
        simp only [List.mem_singleton] at hv
        subst hv
        have hmem := List.mem_of_find?_eq_some hpl
        have hp := List.find?_some hpl
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
        rw [linksAt_eq] at hmem
        exact ⟨hc, l, Array.mem_toList_iff.mp hmem, rfl, hp.1, rfl⟩
      · cases hv
    · cases hv

/-- The CB-graph. -/
def graph (H : Hyps N) : SystemCBGraph N.system (Quiet N) Bool ({} : RouterState) where
  Inv := Inv N
  Q := Q N
  roots := roots N
  edges := edges N
  edge_ne e he := by
    obtain ⟨_, l, hl, hls, _, _⟩ := mem_edges he
    intro h
    have := ((ok H e.dst).links l hl).2.2.2
    rw [hls, h] at this
    exact this rfl
  inv_empty v := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update H v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases mem_roots hr with h | ⟨hc, h⟩
    · rw [h]
      exact conn_root H r.router Y x hx
    · rw [h]
      have := hown false (by rw [h]; simp)
      exact orig_root H r.router hc Y x hx hY this
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨hc, l, hl, hls, hd, h⟩ := mem_edges he
    rw [h] at hsrc hown ⊢
    exact route_edge H e.src e.dst l hl hls hc hd Y x hx hY hsrc (hown false (by simp))

/-- **Every router reaches the destination**, for a network that passes the checks and the
verification conditions, by the CB-graph. -/
theorem reach_of (H : Hyps N) (hconn : connectedCheck N = true) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N) := by
  refine (graph H).eventuallyStable (fun v => keepsBlockP_empty) (targets N) ?_ _ ?_
  · intro f hf
    simp only [connectedCheck, allIn, List.all_eq_true, decide_eq_true_eq] at hconn
    exact connected_of_mem_closure (hconn f hf)
  · intro Y _ hQ i
    have := hQ (i, true) (by simp [targets])
    change QRoute N i (Y i) at this
    unfold QRoute at this
    split at this
    · obtain ⟨b, hb, hbn, _⟩ := this
      exact ⟨b, hb, hbn⟩
    · obtain ⟨_, _, b, hb, hbn, _⟩ := this
      exact ⟨b, hb, hbn⟩

end FatTree.Plain.Trial
