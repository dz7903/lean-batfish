import experiments.fattree.runs.trial.Iface

/-!
# From the verification conditions of the links to the CB-graph

For a network `N` whose routers have roles (`role`), the facts `Facts` gather what the proof
needs of the network: structural checks of the configurations (decided by computation, they
mention no route carried over a link) and the verification conditions of the links (proved by
the SMT solver, `link_classes`). From them: the invariant `KeepsBlockP` with the interfaces
`P (role v)` is kept by every update, and the CB-graph's roots and edges hold.
-/

namespace FatTree.GuardedProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Theory Std.WP Reasoning

/-- No route comes from outside. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

/-- What `edge0_0` originates for the destination: within its interface, a BGP route it
selected itself. -/
def QE0 (z : Route) : Prop := P0 z ∧ z.protocol = .bgp ∧ z.bgp.map (·.receivedFrom) = some .self

/-- The structural checks of a router: what it holds besides what BGP carries is outside the
block, except for `edge0_0`'s connected route; it runs neither OSPF nor IS-IS; it runs BGP
without aggregates, multipath, add-path, generated routes or peers outside; and the addresses
of its BGP neighbors are on connected subnets. -/
def structB (role : Nat → Nat) (r : Router) : Bool :=
  r.base.all (fun y => !block y.network ||
    (role r.index == 0 && y.protocol == .connected && y.bgp.isNone && !y.generated)) &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone &&
  r.announcements.all (outsideB block ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.externalPeers.isEmpty &&
  r.bgpLinks.all (fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    r.base.any fun c => c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ &&
      c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding) &&
  r.config.exportBgpFromBgpRib &&
  (role r.index != 0 || r.base.any fun c => c.network == dst && c.admin == 0 && c.metric == 0 &&
    !c.nonRouting)

/-- What the proof needs of the network. -/
structure Facts (N : Network) (role : Nat → Nat) : Prop where
  idx : ∀ v : Fin N.size, N.routers[v].index = v.val
  stepOk : N.stepCheck = true
  roleLt : ∀ k, role k < 10
  struct : ∀ v : Fin N.size, structB role N.routers[v] = true
  keep : ∀ v : Fin N.size, ∀ l ∈ N.routers[v].bgpLinks, ∀ k, N.routers[l.sender]? = some k →
    ∀ x, x.network = dst → Pre (10 * role l.sender + role v) x →
    Triple (transfer k.config N.routers[v].config l.session x) True
      (KeepPost (10 * role l.sender + role v) l.session.remoteIp)
      (KeepErr (10 * role l.sender + role v))
  main : ∀ v : Fin N.size, ∀ l ∈ N.routers[v].bgpLinks, ∀ k, N.routers[l.sender]? = some k →
    role l.sender = 0 → ∀ x, x.network = dst → MainPre (10 * role l.sender + role v) x →
    Triple (transferMain k.config N.routers[v].config l.session x) True
      (KeepPost (10 * role l.sender + role v) l.session.remoteIp)
      (KeepErr (10 * role l.sender + role v))
  orig : ∀ v : Fin N.size, role v = 0 → ∀ p, N.routers[v].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination N.routers[v].config p →
    ∀ pol, name.bind N.routers[v].config.routingPolicies.find? = some pol → ∀ x,
    x.network = dst → P0 x →
    Triple (Bgp.redistribute N.routers[v].config p pol mech x) True
      (fun o => ∀ z, o = some z → QE0 z) (fun _ => True)
  origGive : ∀ v : Fin N.size, role v = 0 → ∀ p, N.routers[v].bgp = some p →
    ∃ pol, p.redistributionPolicy.bind N.routers[v].config.routingPolicies.find? = some pol ∧
    ∀ x, x ∈ N.routers[v].base → x.network = dst →
    Triple (Bgp.redistribute N.routers[v].config p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = dst) (fun _ => False)
  give : ∀ v : Fin N.size, ∀ l ∈ N.routers[v].bgpLinks,
    giveLabel (10 * role l.sender + role v) = true → ∀ k, N.routers[l.sender]? = some k →
    ∀ x, x.network = dst → Pre (10 * role l.sender + role v) x →
    Triple (transfer k.config N.routers[v].config l.session x) True
      (GivePost (10 * role l.sender + role v) l.session.remoteIp)
      (GiveErr (10 * role l.sender + role v))

section
variable {N : Network} {role : Nat → Nat}

theorem label_div {a b : Nat} (hb : b < 10) : (10 * a + b) / 10 = a := by omega
theorem label_mod {a b : Nat} (hb : b < 10) : (10 * a + b) % 10 = b := by omega

theorem R_P {k : Nat} {z : Route} (h : R k z) : P k z := by
  unfold R at h; split at h
  · exact h.elim
  · exact h

theorem isBgp_of_P {k : Nat} {x : Route} (h : P k x) (hb : x.bgp.isSome = true) :
    x.isBgpRoute = true := by
  unfold P at h
  split at h
  · simp [Route.isBgpRoute, hb, h.1]
  all_goals first | exact h.1 | exact h

theorem isBgp_of_P_ne {k : Nat} {x : Route} (hk : k ≠ 0) (h : P k x) : x.isBgpRoute = true := by
  unfold P at h
  split at h
  · exact absurd rfl hk
  all_goals first | exact h.1 | exact h

theorem generated_of_P {k : Nat} {x : Route} (h : P k x) : x.generated = false := by
  unfold P at h
  have hg : ∀ {x : Route}, x.isBgpRoute = true → x.generated = false := by
    intro x hx; simp [Route.isBgpRoute] at hx; exact hx.2
  split at h
  · exact h.1
  all_goals first | exact hg h.1 | exact hg h

theorem P0_of_connected {y : Route} (hb : y.bgp = none) (hg : y.generated = false) : P0 y := by
  have h1 : y.asPath = #[] := by simp [Route.asPath, hb]
  have h2 : y.communities = {} := by simp [Route.communities, hb]
  refine ⟨hg, ?_, ?_, ?_, ?_⟩
  · rw [h1]; rfl
  all_goals rw [h2]; exact CommunitySet.contains_empty _


theorem fitsP_mono {Q Q' : Route → Prop} (h : ∀ z, Q z → Q' z) {e : EvalM (Option Route)}
    (he : FitsOptP block Q e) : FitsOptP block Q' e :=
  fun y hy hin => h y (he y hy hin)

theorem fitsOptP_none {Q : Route → Prop} : FitsOptP block Q (.ok none) := by
  intro y hy; cases hy

/-- What a link carries from a neighbor fits what the receiver may receive. -/
theorem send_R (hf : Facts N role) (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    {k : Router} (hk : N.routers[l.sender]? = some k) (x : Route) (hx : P (role l.sender) x)
    (hin : InBlock block x) :
    SendFitsP block (R (role v)) k l.session.reverse N.routers[v].config l.session x := by
  have hnet : x.network = dst := by simpa [InBlock, block] using hin
  have hd := label_div (a := role l.sender) (hf.roleLt v)
  have hm := label_mod (a := role l.sender) (hf.roleLt v)
  cases hb : x.bgp with
  | none =>
    refine sendFitsP_of_main rfl (triple_bgp_none hb) fun hnb => ⟨generated_of_P hx, ?_⟩
    have hs : role l.sender = 0 := by
      cases h0 : role l.sender with
      | zero => rfl
      | succ n =>
        have := isBgp_of_P_ne (k := role l.sender) (by omega) hx
        simp [Route.isBgpRoute, hb] at this
    have ht := hf.main v l hl k hk hs x hnet ⟨by rw [hd]; exact hx, hb⟩
    unfold KeepPost KeepErr at ht
    rw [hm] at ht
    exact ht
  | some a =>
    have hsome : x.bgp.isSome = true := by simp [hb]
    refine sendFitsP_of_main rfl ?_ fun hnb => absurd (isBgp_of_P hx hsome) (by simp [hnb])
    have ht := hf.keep v l hl k hk x hnet ⟨by rw [hd]; exact hx, hsome⟩
    unfold KeepPost KeepErr at ht
    rw [hm] at ht
    exact ht


/-- The conditions of `step_blockP` on every router. -/
theorem blockRouterP (hf : Facts N role) (v : Fin N.size) :
    BlockRouterP N block (fun k => P (role k)) M N.routers[v] := by
  have hs := hf.struct v
  have hidx := hf.idx v
  simp only [structB, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbase, hstat⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospf⟩, hisis⟩, hann⟩, hbgp⟩,
    hext⟩, hlinks⟩, _⟩, _⟩ := hs
  simp only [Array.all_eq_true'] at hbase hlinks
  have hP : ∀ x, P (role N.routers[v].index) x = P (role v) x := by intro x; rw [hidx]
  refine ⟨?_, hstat, hgen, hol, hi1, hi2, ?_, ?_, ?_⟩
  · intro y hy hin
    have := hbase y hy
    simp only [InBlock] at hin
    simp only [hin, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨h0, _⟩, hb⟩, hg⟩ := this
    show P (role N.routers[v].index) y
    rw [h0]
    exact P0_of_connected hb hg
  · simp only [Option.isNone_iff_eq_none] at hospf
    unfold OspfOwnP; split <;> simp_all
  · simp only [Option.isNone_iff_eq_none] at hisis
    unfold IsisOwnP; split <;> simp_all
  refine ⟨hann, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hp] at hbgp
    simp only [Bool.and_eq_true] at hbgp
    exact hbgp.1
  · intro p hp name mech hmem pol hpol x hx hin
    show FitsOptP block (P (role N.routers[v].index)) _
    rw [hidx]
    rw [hidx] at hx
    by_cases h0 : role v = 0
    · rw [h0] at hx
      have ht := hf.orig v h0 p hp name mech hmem pol hpol x
        (by simpa [InBlock, block] using hin) hx
      intro y hy _
      rw [h0]
      exact (of_triple ht hy y rfl).1
    · rw [redistribute_bgpRoute (isBgp_of_P_ne h0 hx)]
      exact fitsOptP_none
  · intro ip s hmem
    simp only [Array.isEmpty_iff] at hext
    rw [hext] at hmem
    simp at hmem
  · intro l hl k _
    have := hlinks l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1
  · intro l hl k _
    have := hlinks l hl
    simp only [Bool.and_eq_true] at this
    exact this.1.2
  · intro l hl k hk x hx hin
    show SendFitsP block (P (role N.routers[v].index)) _ _ _ _ _
    rw [hidx]
    exact (send_R hf v hl hk x hx hin).mono fun _ => R_P


theorem states_keeps {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlockP block (P (role w)) (Y w)) (k : Nat) :
    KeepsBlockP block (P (role k)) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, ‹_›⟩
  · exact keepsBlockP_empty

theorem states_self (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  unfold Network.states
  simp [v.isLt]

/-- **Updates keep the invariant.** -/
theorem inv_update (hf : Facts N role) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : x = #[]) (hY : ∀ w : Fin N.size, KeepsBlockP block (P (role w)) (Y w)) :
    KeepsBlockP block (P (role v)) (N.system.update v Y x) := by
  show KeepsBlockP block (P (role v)) (N.routers[v].update N.routers (N.states Y) x)
  have hidx := hf.idx v
  unfold Router.update
  split
  · rename_i st h
    have := step_blockP (P := fun k => P (role k)) (M := M) h (blockRouterP hf v)
      (states_keeps hY _) (by simp [hx]) (fun l _ => states_keeps hY _)
      (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
    simp only [hidx] at this
    exact this
  · rw [hidx, states_self]
    exact hY v


/-! ## The converged predicates -/

/-- The parts of `structB` the CB-graph uses. -/
theorem structB_spec (hf : Facts N role) (v : Fin N.size) :
    (∀ l ∈ N.routers[v].bgpLinks, ∃ c ∈ N.routers[v].base,
      c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧ c.admin = 0 ∧ c.metric = 0 ∧
      c.nonRouting = false ∧ c.nonForwarding = false) ∧
    (∃ p, N.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
      p.aggregates.all (outsideB block ·.network) = true) ∧
    (∀ l ∈ N.routers[v].bgpLinks, l.session.reverse.additionalPaths = false) ∧
    (role v ≠ 0 → N.routers[v].base.all (outsideB block ·.network) = true) ∧
    N.routers[v].config.exportBgpFromBgpRib = true ∧
    (role v = 0 → ∃ c ∈ N.routers[v].base, c.network = dst ∧ c.admin = 0 ∧ c.metric = 0 ∧
        c.nonRouting = false) ∧
    N.routers[v].externalPeers = #[] ∧
    N.routers[v].announcements.all (outsideB block ·.network) = true := by
  have hs := hf.struct v
  have hidx := hf.idx v
  simp only [structB, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbase, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hann⟩, hbgp⟩,
    hext⟩, hlinks⟩, hexp⟩, hrole⟩ := hs
  simp only [Array.all_eq_true'] at hbase hlinks
  rw [hidx] at hbase hrole
  refine ⟨?_, ?_, ?_, ?_, hexp, ?_, by simpa using hext, hann⟩
  · intro l hl
    have := hlinks l hl
    simp only [Bool.and_eq_true, Array.any_eq_true', beq_iff_eq, Bool.not_eq_true'] at this
    obtain ⟨c, hc, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩ := this.2
    exact ⟨c, hc, h1, h2, h3, h4, h5⟩
  · revert hbgp
    cases N.routers[v].bgp with
    | none => simp
    | some p =>
      intro h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨p, rfl, h.2, h.1⟩
  · intro l hl
    have := hlinks l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1
  · intro h0
    simp only [Array.all_eq_true']
    intro y hy
    have := hbase y hy
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · simp [outsideB, h]
    · exact absurd h.1.1.1 h0
  · intro h0
    simp only [h0, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Array.any_eq_true',
      beq_iff_eq, Bool.not_eq_true'] at hrole
    obtain ⟨c, hc, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hrole
    exact ⟨c, hc, h1, h2, h3, h4⟩

theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hadm : c.admin = 0)
    (hmet : c.metric = 0) (hnr : c.nonRouting = false) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y _
  simp [Rib.morePreferred, Rib.mainPreference, hadm, hmet]


variable (N) in
/-- The converged predicates: 0, the router resolves the addresses of its BGP neighbors; 1, it
selects a route for the destination that it sends on (from itself, or active in its main
RIB); 2, its main RIB has its connected routes. -/
def Q (v : Fin N.size) (i : Nat) (x : RouterState) : Prop :=
  match i with
  | 0 => ∀ l ∈ N.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | 1 => ∃ r ∈ x.bgpBest, r.network = dst ∧ r.bgp.isSome = true ∧
      (r.bgp.map (·.receivedFrom) = some .self ∨ (Rib.ofRoutes x.main).isActive r = true)
  | _ => ∀ c ∈ N.routers[v].base, c.admin = 0 → c.metric = 0 → c.nonRouting = false → c ∈ x.main

theorem update_eq (hf : Facts N role) (v : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y #[] = st :=
  update_ok N hf.stepOk v Y #[] (by simp)

theorem root_zero (hf : Facts N role) (v : Fin N.size) (Y : Fin N.size → RouterState) :
    Q N v 0 (N.system.update v Y #[]) := by
  obtain ⟨st, hst, hup⟩ := update_eq hf v Y
  rw [hup]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro l hl
  obtain ⟨c, hc, hnet, hadm, hmet, hnr, hnf⟩ := (structB_spec hf v).1 l hl
  rw [hmain]
  refine resolvable_mainRib (mem_mainRib_zero ?_ hadm hmet hnr) hnf (by decide) hnet
  simp only [Array.mem_append]
  left; left; left; left; left; exact hc

theorem root_two (hf : Facts N role) (v : Fin N.size) (Y : Fin N.size → RouterState) :
    Q N v 2 (N.system.update v Y #[]) := by
  obtain ⟨st, hst, hup⟩ := update_eq hf v Y
  rw [hup]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro c hc hadm hmet hnr
  rw [hmain]
  refine mem_mainRib_zero ?_ hadm hmet hnr
  simp only [Array.mem_append]
  left; left; left; left; left; exact hc


theorem set_witness {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hr : acc[i].network = r.network) :
    ∀ y ∈ acc, ∃ y' ∈ acc.setIfInBounds i r, y'.network = y.network := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij
    exact ⟨r, Array.mem_setIfInBounds hi, hr.symm⟩
  · refine ⟨(acc.setIfInBounds i r)[j]'(by simp [hj]), Array.getElem_mem _, ?_⟩
    rw [Array.getElem_setIfInBounds hj]
    simp [hij]


theorem foldl_witness (f : Array Route → Route → Array Route)
    (hstep : ∀ acc a, (∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network) ∧
      ∃ y' ∈ f acc a, y'.network = a.network) :
    ∀ (l : List Route) (acc : Array Route),
      (∀ y ∈ acc, ∃ y' ∈ l.foldl f acc, y'.network = y.network) ∧
      ∀ x ∈ l, ∃ y' ∈ l.foldl f acc, y'.network = x.network := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun y hy => ⟨y, hy, rfl⟩, by simp⟩
  | cons a l ih =>
    intro acc
    obtain ⟨h1, h2⟩ := hstep acc a
    obtain ⟨i1, i2⟩ := ih (f acc a)
    refine ⟨fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨y', hy', hn⟩ := h1 y hy
      obtain ⟨y'', hy'', hn'⟩ := i1 y' hy'
      exact ⟨y'', hy'', hn'.trans hn⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨y', hy', hn⟩ := h2
        obtain ⟨y'', hy'', hn'⟩ := i1 y' hy'
        exact ⟨y'', hy'', hn'.trans hn⟩
      · exact i2 x hx

/-- `localBest` keeps a route for each network it is given one for. -/
theorem localBest_network (p : BgpProcess) (rs : Array Route) :
    ∀ x ∈ rs, ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  intro x hx
  refine (foldl_witness _ ?_ rs.toList #[]).2 x (Array.mem_toList_iff.mpr hx)
  intro acc a
  dsimp only
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨a, by simp, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · rw [Array.set!_eq_setIfInBounds]
      exact ⟨set_witness hlt hpi.1, ⟨a, Array.mem_setIfInBounds hlt, rfl⟩⟩
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem _, hpi.1⟩⟩


/-- A route a router redistributes from its main RIB gives a candidate for its network. -/
theorem cands_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {pol : RoutingPolicy} (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol .redistribute x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hyo : y ∈ originated := by
    refine collect_mem horig hmem hzs ?_
    simp only [hpol] at hzs
    refine collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[y]) ?_ (by simp)
    simp [hy, bind, Except.bind, pure, Except.pure]
  obtain ⟨y'', hy'', hn''⟩ := localBest_network p originated y hyo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hy''))
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hn'']


/-- A router sends, over a session without add-path, the export of each best path it selected
itself, when it exports from its BGP RIB. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hrib : k.config.exportBgpFromBgpRib = true)
    (hself : r.bgp.map (·.receivedFrom) = some .self) {e : Route}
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
    · have hself' : (r.bgp.map (·.receivedFrom) == some ReceivedFrom.self) = true := by
        rw [hself]; rfl
      simp [hrib, hself', he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


theorem mem_of_mainRib {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) : y ∈ rs :=
  (Array.mem_filter.mp (Array.mem_filter.mp (mem_dedup h)).1).1

theorem nonRouting_of_P_ne {k : Nat} {x : Route} (hk : k ≠ 0) (h : P k x) :
    x.nonRouting = false := by
  unfold P at h
  split at h
  · exact absurd rfl hk
  all_goals first | exact h.2.1 | exact h.2

theorem keeps_best {k : Nat} {x : RouterState} (h : KeepsBlockP block (P k) x) {r : Route}
    (hr : r ∈ x.bgpBest) (hn : r.network = dst) : P k r :=
  (Every.ofKeepsP h).2.2.1 r hr (by simp [InBlock, block, hn])

/-- **A CB-edge**: once the sender selects a route for the destination that it sends on, and
the receiver resolves its neighbors' addresses, the receiver selects one too. -/
theorem edge_one (hf : Facts N role) (v : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hg : giveLabel (10 * role l.sender + role v) = true)
    (hrv : role v ≠ 0) (u : Fin N.size) (hu : u.val = l.sender) (Y : Fin N.size → RouterState)
    (hY : ∀ w : Fin N.size, KeepsBlockP block (P (role w)) (Y w))
    (hQ : Q N u 1 (Y u)) (hown : Q N v 0 (Y v)) :
    Q N v 1 (N.system.update v Y #[]) := by
  have hidx := hf.idx v
  have hinv := inv_update hf v Y #[] rfl hY
  obtain ⟨st, hst, hup⟩ := update_eq hf v Y
  rw [hup] at hinv ⊢
  obtain ⟨hres, ⟨p, hp, hmp, _⟩, hap, hbase, hrib, _, _, _⟩ := structB_spec hf v
  obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [← hu]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨b, hb, hbnet, hbsome, hbexp⟩ := hQ
  have hPb : P (role l.sender) b := by rw [← hu]; exact keeps_best (hY u) hb hbnet
  have ht := hf.give v l hl hg _ hk b hbnet
    ⟨by rw [label_div (hf.roleLt v)]; exact hPb, hbsome⟩
  unfold GivePost GiveErr at ht
  obtain ⟨e, he, z, hz, hznh, hznet⟩ := through_of_triple
    (Q := fun z => z.nextHop = .ip l.session.remoteIp ∧ z.network = dst) ht
  -- The sender sends its route.
  obtain ⟨pu, hpu, _⟩ := (structB_spec hf u).2.1
  have hexp : e ∈ xs := by
    have hap' := hap l hl
    have hxs' : N.routers[u].exports (Y u) l.session.reverse = .ok xs := by
      rw [← states_self (N := N) Y u, hu]; exact hxs
    rcases hbexp with hself | hact
    · exact exports_mem_self hxs' hpu hap' hb ((structB_spec hf u).2.2.2.2.1) hself he
    · exact exports_mem hxs' hpu hap' hb hact he
  -- The receiver resolves its next hop.
  have hrz : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hznh, hidx, states_self]
    simp [hown l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hexp z hz hrz
  have hynet : y.network = dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hznet]
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp
      cands).2 := by rw [← hsel]
  obtain ⟨b', hb', hb'net⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  rw [hynet] at hb'net
  rw [← hbest] at hb'
  -- It is active in the main RIB.
  have hold : KeepsBlockP block (P (role N.routers[v].index)) (N.states Y N.routers[v].index) :=
    states_keeps hY _
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP (P := fun k => P (role k)) (M := M) hst
    (blockRouterP hf v) (hbase hrv) hold (fun l _ => states_keeps hY _)
    (fun l _ => states_keeps hY _)
  have hexposed : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hp] at hmain
  simp only [hexposed] at hmain
  have hPb' := keeps_best hinv hb' hb'net
  obtain ⟨y', hy'm, hy'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b', Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by
      simp [nonRouting_of_P_ne hrv hPb']⟩), hb'net, nonRouting_of_P_ne hrv hPb'⟩
  have hy'in : y' ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_of_mainRib hy'm) with h | h
    · exact absurd (by simp [InBlock, block, hy'n]) (hoth y' h)
    · exact (Array.mem_filter.mp h).1
  have hPy' := keeps_best hinv hy'in hy'n
  refine ⟨y', hy'in, hy'n, ?_, Or.inr ?_⟩
  · have := isBgp_of_P_ne hrv hPy'
    simp only [Route.isBgpRoute, Bool.and_eq_true] at this
    exact this.1
  · rw [hmain]
    exact isActive_mainRib hy'm


theorem mem_cands_of_best {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x : Route} (hx : x ∈ (selectBgp st main old cands).2) : x ∈ cands := by
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 x hx
  exact (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).1

/-- **The CB-root of `edge0_0`**: once its main RIB has its connected routes, it selects a
route for the destination it originated. -/
theorem root_e0 (hf : Facts N role) (v : Fin N.size) (h0 : role v = 0)
    (Y : Fin N.size → RouterState)
    (hY : ∀ w : Fin N.size, KeepsBlockP block (P (role w)) (Y w))
    (hown : Q N v 2 (Y v)) :
    Q N v 1 (N.system.update v Y #[]) := by
  have hidx := hf.idx v
  obtain ⟨st, hst, hup⟩ := update_eq hf v Y
  rw [hup]
  obtain ⟨_, ⟨p, hp, _, hagg⟩, _, _, _, hc0, hext, hann⟩ := structB_spec hf v
  obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  obtain ⟨pol, hpol, hgive⟩ := hf.origGive v h0 p hp
  obtain ⟨c, hc, hcnet, hadm, hmet, hnr⟩ := hc0 h0
  have hcm : c ∈ (N.states Y N.routers[v].index).main := by
    rw [hidx, states_self]; exact hown c hc hadm hmet hnr
  obtain ⟨o, ho, z, rfl, hznet⟩ := of_triple_ok (hgive c hc hcnet)
  obtain ⟨y, hy, hynet⟩ := cands_originated hcands hpol hcm ho
  obtain ⟨b, hb, hbnet⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  have hbc := mem_cands_of_best hb
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp
      cands).2 := by rw [← hsel]
  rw [← hbest] at hb
  have hbc' := hbc
  have hrc := blockRouterP hf v
  have hfit := bgpCandidates_fits (Q := QE0) (Pold := P 0) (Pk := fun k => P (role k))
    (M := fun _ _ => False) (N := N) hcands hann hagg
    (by
      intro name mech hmem pol' hpol' x hPx hinx y' hy' _
      exact of_triple (hf.orig v h0 p hp name mech hmem pol' hpol' x
        (by simpa [InBlock, block] using hinx) hPx) hy' y' rfl)
    (by intro ip s hmem; rw [hext] at hmem; simp at hmem)
    hrc.bgp.addPaths hrc.bgp.generated
    (by
      intro l hl k hk x hx hin
      refine (send_R hf v hl hk x hx hin).mono fun z hz => ?_
      rw [h0] at hz
      exact (hz : False).elim)
    (by
      rw [hidx]
      have := (Every.ofKeepsP (states_keeps (N := N) hY v.val)).1
      rw [h0] at this
      exact this)
    (by intro a ha; simp at ha)
    (fun l _ => (Every.ofKeepsP (states_keeps (N := N) hY l.sender)).1)
    (fun l _ => (Every.ofKeepsP (states_keeps (N := N) hY l.sender)).2.2.1)
  have hq : QE0 b := hfit b hbc' (by simp [InBlock, block, hbnet, hynet, hznet])
  obtain ⟨_, _, hself⟩ := hq
  refine ⟨b, hb, by rw [hbnet, hynet, hznet], ?_, Or.inl hself⟩
  revert hself
  cases b.bgp <;> simp

end
end FatTree.GuardedProof
