import experiments.fattree.runs.trial.Struct
import experiments.fattree.runs.trial.Links

/-!
# The invariant: every router keeps the destination within its interface

`KeepsBlockP block (P v)`, kept by every update (`step_blockP`), from the conditions of the
links (`links_ok`, by the solver), of `edge0_0`'s redistribution (`redist_keep`, by the solver)
and the structure of the network.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The interface of router `k`. -/
def P (k : Nat) : Route → Prop := Iface (roleOf k)

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP block (P v.val) x

/-- No route comes from outside. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

theorem inBlock_iff {x : Route} : InBlock block x ↔ x.network = FatTree.dst := by
  simp [InBlock, block]

/-! ## The structure, unpacked -/

theorem shape (i : Fin network.size) :
    network.routers[i].index = i.val ∧ network.routers[i].conditionalStatics = #[] ∧
    network.routers[i].vrf.generatedRoutes = #[] ∧ network.routers[i].ospf = none ∧
    network.routers[i].isis = none ∧ network.routers[i].ospfLocal = #[] ∧
    network.routers[i].isisLocal1 = #[] ∧ network.routers[i].isisLocal2 = #[] ∧
    network.routers[i].announcements = #[] ∧ network.routers[i].externalPeers = #[] ∧
    network.routers[i].addPathSessions = #[] ∧
    network.routers[i].config.exportBgpFromBgpRib = true ∧
    (∃ p, network.routers[i].bgp = some p ∧ p.aggregates = #[] ∧
      (Bgp.ribSettings p).multipath = false) ∧
    (∀ y ∈ network.routers[i].base, y.admin = 0 ∧ y.metric = 0 ∧ y.nonRouting = false) ∧
    (i.val = 12 → (∀ y ∈ network.routers[i].base, block y.network = true →
        y.bgp = none ∧ y.generated = false ∧ y.protocol = .connected) ∧
      ∃ y ∈ network.routers[i].base, block y.network = true) ∧
    (i.val ≠ 12 → ∀ y ∈ network.routers[i].base, block y.network = false) := by
  have h := routerShape i
  simp only [routerShapeB, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff,
    Option.isNone_iff_eq_none, Array.all_eq_true', Array.any_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, ?_, ?_, ?_⟩
  · revert h13
    cases network.routers[i].bgp with
    | none => simp
    | some p => simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true']; exact fun h => ⟨p, rfl, h⟩
  · intro y hy
    have := h14 y hy
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro h12'
    simp only [h12', ↓reduceIte, Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true'] at h15
    refine ⟨fun y hy hb => ?_, h15.2⟩
    have := h15.1 y hy
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_true', beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro h12' y hy
    simp only [h12', ↓reduceIte, Array.all_eq_true'] at h15
    simpa using h15 y hy

theorem linkFacts (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    l.sender < network.size ∧ l.sender ≠ i.val ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    ∃ y ∈ network.routers[i].base, y.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧
      y.nonForwarding = false := by
  have h := linkShape i
  simp only [linkShapeB, Array.all_eq_true'] at h
  have := h l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
    Array.isEmpty_iff, Array.any_eq_true', beq_iff_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, y, hy, h5, h6⟩ := this
  exact ⟨size_eq ▸ h1, h2, h3, h4, y, hy, h5, h6⟩

theorem config_eq (u : Fin network.size) : network.routers[u].config = cfgOf u.val := by
  simp [cfgOf, getElem!_pos network.routers u.val u.isLt]

theorem roleOf_12 : roleOf 12 = .e0 := rfl

theorem roleOf_ne {k : Nat} (h : k ≠ 12) : roleOf k ≠ .e0 := by
  unfold roleOf; repeat' split
  all_goals simp_all

/-- Outside `edge0_0`, an interface's routes are BGP routes, not generated, routing. -/
theorem iface_bgp {k : Nat} (h : k ≠ 12) {x : Route} (hx : P k x) :
    x.generated = false ∧ x.nonRouting = false ∧ x.bgp.isSome = true := by
  unfold P at hx
  cases hr : roleOf k <;> rw [hr] at hx <;> simp only [Iface] at hx
  · exact absurd hr (roleOf_ne h)
  all_goals rcases hx with ⟨hg, hn, a, ha⟩
  all_goals have hb : x.bgp = some a := by first | exact ha | exact ha.1
  all_goals exact ⟨hg, hn, by simp [hb]⟩

theorem iface_gen {k : Nat} {x : Route} (hx : P k x) : x.generated = false := by
  unfold P at hx
  cases hr : roleOf k <;> rw [hr] at hx <;> simp only [Iface] at hx <;> exact hx.1

theorem config_12 : network.routers[12]!.config = snapshot.configs[12]! := by
  obtain ⟨hj, hu, hname⟩ := edge0_0_host
  have hlt : 12 < network.size := by rw [size_eq]; decide
  have hc := config_mem_of_ofSnapshot snapshot (m := fun _ => true) ⟨12, hlt⟩
  rw [getElem!_pos network.routers 12 hlt]
  rw [getElem!_pos snapshot.configs 12 hj] at hu hname ⊢
  rw [getElem!_pos network.routers 12 hlt] at hname
  exact config_eq_of_hostname snapshot hc hj hu hname

/-! ## The links' conditions -/

theorem spec_mem (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    ({ sender := l.sender, receiver := i.val, session := l.session,
       label := .keep (roleOf l.sender) (roleOf i.val) } : LinkSpec Lbl) ∈ table.links ∧
    ({ sender := l.sender, receiver := i.val, session := l.session, main := true,
       label := .keepMain (roleOf l.sender) (roleOf i.val) } : LinkSpec Lbl) ∈ table.links ∧
    (deliverable (roleOf l.sender) (roleOf i.val) = true →
      ({ sender := l.sender, receiver := i.val, session := l.session,
         label := .deliver (roleOf l.sender) (roleOf i.val) } : LinkSpec Lbl) ∈ table.links) := by
  have hidx : network.routers[i.val].index = i.val := (shape i).1
  have hr : network.routers[i] ∈ network.routers.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem _)
  have hl' : l ∈ network.routers[i].bgpLinks.toList := Array.mem_toList_iff.mpr hl
  refine ⟨?_, ?_, fun hd => ?_⟩ <;>
  · show _ ∈ specs
    unfold specs
    refine List.mem_flatMap.mpr ⟨_, hr, List.mem_flatMap.mpr ⟨l, hl', ?_⟩⟩
    first | simp [hidx, hd] | simp [hidx]

theorem keep_vc (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (x : Route) (hx : P l.sender x) (hin : InBlock block x) :
    Triple (transfer (cfgOf l.sender) (cfgOf i.val) l.session x) True
      (fun o => ∀ z, o = some z → P i.val z ∧ z.bgp.isSome = true) (fun _ => True) := by
  cases hb : x.bgp with
  | none => exact triple_bgp_none hb
  | some a =>
    exact links_ok _ (spec_mem i hl).1 x (fun p hp => by cases hp; exact inBlock_iff.mp hin)
      ⟨hx, by simp [hb]⟩

theorem keepMain_vc (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (x : Route) (hx : P l.sender x) (hin : InBlock block x) (hb : x.bgp = none) :
    Triple (transferMain (cfgOf l.sender) (cfgOf i.val) l.session x) True
      (fun o => ∀ z, o = some z → P i.val z ∧ z.bgp.isSome = true) (fun _ => True) :=
  links_ok _ (spec_mem i hl).2.1 x (fun p hp => by cases hp; exact inBlock_iff.mp hin) ⟨hx, hb⟩

theorem deliver_vc (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (hd : deliverable (roleOf l.sender) (roleOf i.val) = true)
    (x : Route) (hx : P l.sender x) (hn : x.network = FatTree.dst) (hb : x.bgp.isSome = true) :
    Triple (transfer (cfgOf l.sender) (cfgOf i.val) l.session x) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip l.session.remoteIp ∧ z.network = FatTree.dst)
      (fun _ => False) :=
  links_ok _ ((spec_mem i hl).2.2 hd) x (fun p hp => by cases hp; exact hn) ⟨hx, hb⟩

/-- What a neighbor sends of the destination fits the receiver's interface, and is a BGP
route. -/
theorem send_fits (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) (x : Route) (hx : P l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (fun z => P i.val z ∧ z.bgp.isSome = true) k l.session.reverse
      network.routers[i].config l.session x := by
  obtain ⟨hlt, hkeq⟩ := Array.getElem?_eq_some_iff.mp hk
  have hcu : k.config = cfgOf l.sender := by rw [← hkeq]; exact config_eq ⟨l.sender, hlt⟩
  rw [config_eq i]
  refine sendFitsP_of_main hcu (keep_vc i hl x hx hin) fun hbgp => ⟨iface_gen hx, ?_⟩
  have hb : x.bgp = none := by
    simp only [Route.isBgpRoute, iface_gen hx, Bool.not_false, Bool.and_true,
      Option.isSome_eq_false_iff] at hbgp
    exact Option.isNone_iff_eq_none.mp hbgp
  exact keepMain_vc i hl x hx hin hb

/-! ## The conditions of each router -/

/-- `edge0_0`'s origination fits its interface, and is a BGP route. -/
theorem origination_12 (i : Fin network.size) (hi : i.val = 12) (p : BgpProcess)
    (hp : network.routers[i].bgp = some p) (name : Option String) (mech : OriginMechanism)
    (hm : (name, mech) ∈ bgpOrigination network.routers[i].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[i].config.routingPolicies.find? = some pol)
    (x : Route) (hx : P 12 x) (hin : InBlock block x) :
    FitsOptP block (fun z => P 12 z ∧ z.bgp.isSome = true)
      (Bgp.redistribute network.routers[i].config p pol mech x) := by
  have hlt : 12 < network.size := by rw [size_eq]; decide
  have hr : network.routers[i] = network.routers[12]! := by
    rw [getElem!_pos network.routers 12 hlt]; simp [hi]
  rw [hr] at hp hm hpol ⊢
  rw [config_12] at hm hpol ⊢
  obtain ⟨p', hp', hred, hnet⟩ := edge0_0_bgp
  rw [hp'] at hp; cases hp
  have hexp : (snapshot.configs[12]!).exportBgpFromBgpRib = true := by
    have := (shape ⟨12, hlt⟩).2.2.2.2.2.2.2.2.2.2.2.1
    rw [← config_12, getElem!_pos network.routers 12 hlt]; simpa [Fin.getElem_fin] using this
  simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hred] at hpol
    intro y hy _
    exact of_triple (redist_keep _ pol hpol x hx (inBlock_iff.mp hin)) hy y rfl
  · rw [hnet] at hpol; cases hpol

/-- What a router originates for the destination fits its interface, and is a BGP route. -/
theorem origination (i : Fin network.size) (p : BgpProcess)
    (hp : network.routers[i].bgp = some p) (name : Option String) (mech : OriginMechanism)
    (hm : (name, mech) ∈ bgpOrigination network.routers[i].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[i].config.routingPolicies.find? = some pol)
    (x : Route) (hx : P i.val x) (hin : InBlock block x) :
    FitsOptP block (fun z => P i.val z ∧ z.bgp.isSome = true)
      (Bgp.redistribute network.routers[i].config p pol mech x) := by
  by_cases hi : i.val = 12
  · rw [hi] at hx ⊢; exact origination_12 i hi p hp name mech hm pol hpol x hx hin
  · have := iface_bgp hi hx
    rw [redistribute_bgp (by simp [Route.isBgpRoute, this.1, this.2.2])]
    intro y hy; cases hy

theorem blockRouter (i : Fin network.size) : BlockRouterP network block P M network.routers[i] := by
  obtain ⟨hidx, hstat, hgen, hospf, hisis, hol, hil1, hil2, hann, hext, -, -, ⟨p, hp, hagg, -⟩,
    -, h12, hn12⟩ := shape i
  have hidx' : network.routers[i].index = i.val := hidx
  simp only [Fin.getElem_fin] at hidx hstat hgen hospf hisis hol hil1 hil2 hann hext hp h12 hn12 hidx' ⊢
  refine ⟨?_, by simp [hstat], by simp [hgen],
    by simp [hol], by simp [hil1],
    by simp [hil2],
    by simp [OspfOwnP, hospf],
    by simp [IsisOwnP, hisis], ?_⟩
  · intro y hy hin
    rw [hidx']
    by_cases hi : i.val = 12
    · obtain ⟨hb, hg, -⟩ := (h12 hi).1 y hy hin
      rw [hi]
      exact ⟨hg, fun a ha => by rw [hb] at ha; cases ha⟩
    · have := hn12 hi y hy; exact absurd hin (by simp [InBlock, this])
  · refine ⟨by simp [hann], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'; rw [hp] at hp'; cases hp'; simp [hagg]
    · intro p' hp' name mech hm pol hpol x hx hin y hy hin'
      rw [hidx'] at hx ⊢
      exact (origination i p' hp' name mech hm pol hpol x hx hin y hy hin').1
    · intro ip s hs; simp [hext] at hs
    · intro l hl k _; exact (linkFacts i hl).2.2.1
    · intro l hl k _; simp [(linkFacts i hl).2.2.2.1]
    · intro l hl k hk x hx hin
      rw [hidx']
      exact (send_fits i hl hk x hx hin).mono fun z hz => hz.1

/-- What every router reads of router `k` keeps the block. -/
theorem states_keeps {Y : network.system.States} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP block (P k) (network.states Y k) := by
  by_cases h : k < network.size
  · have e : network.states Y k = Y ⟨k, h⟩ := dif_pos h
    rw [e]; exact hY ⟨k, h⟩
  · have e : network.states Y k = {} := dif_neg h
    rw [e]; exact keepsBlockP_empty

theorem update_eq (v : Fin network.size) (Y : network.system.States) {x : Input}
    (hx : Quiet network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st := by
  have hx' : x = #[] := hx
  subst hx'
  exact update_ok network stepCheck_ok v Y #[] (by simp)

/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y hx
  rw [heq]
  have hidx : network.routers[v].index = v.val := (shape v).1
  have := step_blockP hst (blockRouter v) (by rw [hidx]; exact states_keeps hY v.val)
    (by have hx' : x = #[] := hx; subst hx'; simp)
    (fun l _ => states_keeps hY l.sender) (fun l _ => states_keeps hY l.sender)
    (fun l _ => states_keeps hY l.sender)
  rw [hidx] at this
  exact this

end FatTree.Guarded.K4.Proof
