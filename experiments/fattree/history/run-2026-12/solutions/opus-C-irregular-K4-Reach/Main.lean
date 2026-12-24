import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Links

/-!
# The CB-graph of `FatTree.Irregular.K4.reach`
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Smt Std.WP

/-! ## The checked facts, unpacked -/

theorem facts (i : Fin network.size) :
    network.routers[i].index = i.val ∧
    i.val < snapshot.configs.size ∧
    uniqueHost snapshot (snapshot.configs[i.val]!).hostname = true ∧
    network.routers[i].config.hostname = (snapshot.configs[i.val]!).hostname ∧
    network.routers[i].conditionalStatics.all (outsideB block ·.network) = true ∧
    network.routers[i].vrf.generatedRoutes.all (outsideB block ·.network) = true ∧
    network.routers[i].ospfLocal.all (outsideB block ·.network) = true ∧
    network.routers[i].isisLocal1.all (outsideB block ·.network) = true ∧
    network.routers[i].isisLocal2.all (outsideB block ·.network) = true ∧
    network.routers[i].ospf = none ∧ network.routers[i].isis = none ∧
    network.routers[i].ospfLinks = #[] ∧ network.routers[i].isisLinks = #[] ∧
    network.routers[i].externalPeers = #[] ∧
    network.routers[i].announcements.all (outsideB block ·.network) = true ∧
    (match network.routers[i].bgp with
      | some p => p.aggregates.all (outsideB block ·.network)
      | none => false) = true ∧
    fwdRouterB network.routers[i] = true ∧
    (∀ y ∈ network.routers[i].base, outsideB block y.network = true ∨
      (i.val = 12 ∧ connB y = true ∧ y.nonRouting = false)) ∧
    (i.val = 12 → ∃ y ∈ network.routers[i].base, y.network = FatTree.dst ∧ y.nonRouting = false) ∧
    (∀ l ∈ network.routers[i].bgpLinks, l.sender < network.size ∧ l.sender ≠ i.val ∧
      l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
      ∃ y ∈ network.routers[i].base,
        y.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧ y.nonRouting = false) := by
  have h := routers_ok i
  simp only [routerB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isNone_iff_eq_none,
    Array.isEmpty_iff, Array.all_eq_true', Array.any_eq_true', Bool.or_eq_true, bne_iff_ne,
    ne_eq, Bool.not_eq_true', and_assoc] at h ⊢
  exact h

/-! ## Configurations and links -/

/-- Router `i` has the snapshot's `i`-th configuration. -/
theorem configs (i : Fin network.size) :
    network.routers[i].config = Staged.configAt snapshot i.val := by
  obtain ⟨_, hj, hu, hh, _⟩ := facts i
  have hmem : network.routers[i].config ∈ snapshot.configs :=
    config_mem_of_ofSnapshot snapshot (m := fun _ => true) i
  have he : snapshot.configs[i.val]! = snapshot.configs[i.val]'hj := by simp [hj]
  rw [Staged.configAt_eq, he]
  rw [he] at hu hh
  exact config_eq_of_hostname snapshot hmem hj hu hh

theorem inBlock_iff {r : Route} : InBlock block r ↔ r.network = FatTree.dst := by
  simp [InBlock, block]

theorem links_facts {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    l.sender < network.size ∧ l.sender ≠ i.val ∧
      l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
      ∃ y ∈ network.routers[i].base,
        y.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧ y.nonRouting = false :=
  (facts i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 l hl

theorem sender_eq {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    ∃ h : l.sender < network.size, k = network.routers[(⟨l.sender, h⟩ : Fin network.size)] := by
  have hs := (links_facts hl).1
  refine ⟨hs, ?_⟩
  rw [getElem?_pos network.routers l.sender hs] at hk
  exact (Option.some.inj hk).symm

theorem mem_allLinks {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    (i.val, l) ∈ allLinks := by
  simp only [allLinks, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨i.val, i.isLt, l, ?_, rfl⟩
  rw [getElem?_pos network.routers i.val i.isLt]
  simpa using hl

theorem keep_link {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    keepTable.Vc { sender := l.sender, receiver := i.val, session := l.session,
                   label := (roleOf l.sender, roleOf i.val) } := by
  apply keep_ok
  simp only [keepTable, List.mem_flatMap]
  refine ⟨_, mem_allLinks hl, ?_⟩
  split <;> simp

theorem keep_main {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (h12 : l.sender = 12) :
    keepTable.Vc { sender := l.sender, receiver := i.val, session := l.session, main := true,
                   label := (.conn, roleOf i.val) } := by
  apply keep_ok
  simp only [keepTable, List.mem_flatMap]
  refine ⟨_, mem_allLinks hl, ?_⟩
  simp [h12]

theorem deliver_link {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (hcb : cbLinks.contains (l.sender, i.val) = true) :
    deliverTable.Vc { sender := l.sender, receiver := i.val, session := l.session,
                      label := (roleOf l.sender, roleOf i.val) } := by
  apply deliver_ok
  simp only [deliverTable, List.mem_map, List.mem_filter]
  exact ⟨_, ⟨mem_allLinks hl, hcb⟩, rfl⟩

/-! ## The interfaces -/

theorem ifOf_of_ne {ρ : Role} (h : ρ ≠ .e00) : IfOf ρ = BgpOf ρ := by
  cases ρ <;> first | rfl | exact absurd rfl h

theorem isBgp_of_bgpOf {ρ : Role} (h : ρ ≠ .conn) {x : Route} (hx : BgpOf ρ x) :
    x.isBgpRoute = true := by
  cases ρ with
  | conn => exact absurd rfl h
  | e00 =>
    obtain ⟨a, ha, -⟩ := hx.2.2
    exact isBgp_of (Q := fun _ => True) hx.2.1 ⟨a, ha, trivial⟩
  | _ =>
    obtain ⟨a, ha, -⟩ := hx.2
    exact isBgp_of (Q := fun _ => True) hx.1 ⟨a, ha, trivial⟩

theorem ifOf_of_bgpOf {ρ : Role} {x : Route} (hx : BgpOf ρ x) : IfOf ρ x := by
  cases ρ with
  | e00 => exact Or.inr hx
  | _ => exact hx

theorem roleOf_ne_conn (i : Nat) : roleOf i ≠ .conn := by
  unfold roleOf; repeat' split
  all_goals simp

theorem roleOf_eq_e00 {i : Nat} : roleOf i = .e00 ↔ i = 12 := by
  unfold roleOf; repeat' split
  all_goals simp_all
  all_goals omega

/-! ## What a neighbor sends -/

/-- What a neighbor sends of its routes in the block fits the receiver's BGP routes. -/
theorem sendFits (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) (x : Route) (hx : P l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (BgpOf (roleOf v.val)) k l.session.reverse network.routers[v].config
      l.session x := by
  obtain ⟨hs, rfl⟩ := sender_eq hl hk
  have hcu := configs ⟨l.sender, hs⟩
  have hcv := configs v
  have hnet : ∀ p, keepTable.net = some p → x.network = p := by
    intro p hp
    simp only [keepTable, Option.some.injEq] at hp
    exact hp ▸ inBlock_iff.mp hin
  rw [hcv]
  by_cases h12 : l.sender = 12
  · have hx' : ConnOf x ∨ BgpOf .e00 x := by
      simpa [P, h12, roleOf, IfOf] using hx
    rcases hx' with hc | hb
    · refine sendFitsP_of_main hcu (triple_bgp_none hc.1) fun _ => ⟨hc.2.1, ?_⟩
      exact keep_main hl h12 x hnet hc
    · refine sendFitsP_of_bgp hcu (isBgp_of_bgpOf (by simp) hb) ?_
      have := keep_link hl x hnet (by simpa [keepTable, h12, roleOf] using hb)
      simpa [keepTable, Staged.xfer] using this
  · have hne : roleOf l.sender ≠ .e00 := fun h => h12 (roleOf_eq_e00.mp h)
    have hb : BgpOf (roleOf l.sender) x := by
      simpa [P, ifOf_of_ne hne] using hx
    refine sendFitsP_of_bgp hcu (isBgp_of_bgpOf (roleOf_ne_conn _) hb) ?_
    have := keep_link hl x hnet hb
    simpa [keepTable, Staged.xfer] using this

/-! ## Origination -/

theorem lt12 : 12 < network.routers.size := by
  have := size_eq
  unfold Network.size at this
  omega

/-- Redistributing what the main RIB holds in the block gives BGP routes of the router's role:
none, except at `edge0_0`, whose connected route gives its own BGP route. -/
theorem origFits (v : Fin network.size) {p : BgpProcess} (hp : network.routers[v].bgp = some p) :
    ∀ name mech, (name, mech) ∈ bgpOrigination network.routers[v].config p →
    ∀ pol, name.bind network.routers[v].config.routingPolicies.find? = some pol →
    ∀ x, P v.val x → InBlock block x →
      FitsOptP block (BgpOf (roleOf v.val)) (Bgp.redistribute network.routers[v].config p pol mech x) := by
  intro name mech hnm pol hpol x hx hin
  have hnone : x.isBgpRoute = true → FitsOptP block (BgpOf (roleOf v.val))
      (Bgp.redistribute network.routers[v].config p pol mech x) := by
    intro hb y hy
    rw [redistribute_bgp hb] at hy
    cases hy
  by_cases h12 : v.val = 12
  · have hx' : ConnOf x ∨ BgpOf .e00 x := by simpa [P, h12, roleOf, IfOf] using hx
    rcases hx' with hc | hb
    · have hv : v = ⟨12, by rw [size_eq]; decide⟩ := Fin.ext h12
      subst hv
      have hp12 : p = p12 := by
        have := bgp12
        simp only [getElem!_pos network.routers 12 lt12] at this
        exact Option.some.inj (hp.symm.trans this)
      subst hp12
      rw [configs] at hnm hpol ⊢
      rw [origination12] at hnm
      simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hnm
      rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Option.bind_some] at hpol
        have ht := redist12 x (inBlock_iff.mp hin) hc
        rw [hpol, Option.get!_some] at ht
        exact fitsOptP_of_triple (triple_weaken ht fun z hz => by simpa [roleOf] using hz)
      · simp at hpol
    · exact hnone (isBgp_of_bgpOf (by simp) hb)
  · have hne : roleOf v.val ≠ .e00 := fun h => h12 (roleOf_eq_e00.mp h)
    have hb : BgpOf (roleOf v.val) x := by simpa [P, ifOf_of_ne hne] using hx
    exact hnone (isBgp_of_bgpOf (roleOf_ne_conn _) hb)

/-! ## The invariant -/

/-- The invariant: the router keeps the block in its interface, and its routes are usable for
forwarding. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop :=
  KeepsBlockP block (P v.val) x ∧ AllFwd x

theorem states_of {Y : Fin network.size → RouterState} {k : Nat} (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

theorem states_index (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y network.routers[v].index = Y v := by
  rw [(facts v).1, states_of v.isLt]

/-- **The candidates of a router's BGP RIB** for the destination are BGP routes of its role. -/
theorem candsFit (v : Fin network.size) {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {old : RouterState} (hold : KeepsBlockP block (P v.val) old)
    {oldMain : Rib} {p : BgpProcess} (hp : network.routers[v].bgp = some p) {cands : Array Route}
    (h : network.routers[v].bgpCandidates network.routers p (network.states Y) old oldMain #[] =
      .ok cands) :
    Every (FitsP block (BgpOf (roleOf v.val))) cands := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hext, hann, hagg, _⟩ := facts v
  rw [hp] at hagg
  dsimp only at hagg
  refine bgpCandidates_fits (Pold := P v.val) (Pk := P) (M := fun _ _ => False) h hann hagg
    (origFits v hp) ?_ ?_ ?_ (fun l hl k hk => sendFits v hl hk) (Every.ofKeepsP hold).1
    (by simp) ?_ ?_
  · intro ip s hs; rw [hext] at hs; simp at hs
  · intro l hl _ _; exact (links_facts hl).2.2.1
  · intro l hl _ _; exact (links_facts hl).2.2.2.2.1
  · intro l hl
    rw [states_of (links_facts hl).1]
    exact (Every.ofKeepsP (hY _).1).1
  · intro l hl
    rw [states_of (links_facts hl).1]
    exact (Every.ofKeepsP (hY _).1).2.2.1

theorem fitsP_conn {y : Route} (hy : connB y = true) : FitsP block (P 12) y := by
  intro _
  simp only [connB, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
    beq_iff_eq] at hy
  exact Or.inl ⟨hy.1.1, hy.1.2, hy.2⟩

/-- The conditions of `step_blockP` on each router. -/
theorem blockRouter (v : Fin network.size) :
    BlockRouterP network block P (fun _ _ _ => False) network.routers[v] := by
  obtain ⟨hidx, _, _, _, hst, hgen, hol, hi1, hi2, hospf, hisis, _, _, hext, hann, hagg, _, hbase,
    _, _⟩ := facts v
  have hP : P network.routers[v].index = IfOf (roleOf v.val) := by rw [hidx]; rfl
  refine ⟨?_, hst, hgen, hol, hi1, hi2, ?_, ?_, ⟨hann, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    rcases hbase y hy with h | ⟨h12, hc, _⟩
    · exact fitsP_of_outside (outside_of_outsideB h)
    · rw [hidx, h12]; exact fitsP_conn hc
  · unfold OspfOwnP; rw [hospf]; trivial
  · unfold IsisOwnP; rw [hisis]; trivial
  · intro p hp; rw [hp] at hagg; exact hagg
  · intro p hp name mech hnm pol hpol x hx hin y hy hyin
    rw [hP] at hx ⊢
    exact ifOf_of_bgpOf (origFits v hp name mech hnm pol hpol x hx hin y hy hyin)
  · intro ip s hs; rw [hext] at hs; simp at hs
  · intro l hl _ _; exact (links_facts hl).2.2.1
  · intro l hl _ _; exact (links_facts hl).2.2.2.2.1
  · intro l hl k hk x hx hin
    rw [hP]
    exact (sendFits v hl hk x hx hin).mono fun _ h => ifOf_of_bgpOf h

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem inv_empty (v : Fin network.size) : Inv v {} := ⟨keepsBlockP_empty, allFwd_empty⟩

theorem allFwd_states {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).2
  · exact allFwd_empty

/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok v Y #[] (by simp)
  rw [hupd]
  obtain ⟨hidx, _, _, _, _, _, _, _, _, _, _, hol, hil, _, _, _, hfwd, _⟩ := facts v
  refine ⟨?_, step_fwd hst hfwd (allFwd_states hY) (by simp)⟩
  have h := step_blockP hst (blockRouter v) (by rw [states_index, hidx]; exact (hY v).1)
    (by simp) (by rw [hol]; simp) (by rw [hil]; simp)
    (fun l hl => by rw [states_of (links_facts hl).1]; exact (hY _).1)
  rwa [hidx] at h

end FatTree.Irregular.K4.Trial
