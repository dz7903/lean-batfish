import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.KeepProof
import experiments.fattree.runs.trial.Lemmas

/-!
# The invariant: every router keeps the destination in its interface

`KeepsBlockP block (P v)`: the routes router `v` holds for the destination satisfy its interface
`P v` (`Roles.lean`). Every update keeps it (`inv_update`), by `step_blockP` from the conditions
on each router (`blockRouter`): the conditions on the links are `keepOk` (the solver, by
classes), those on the WAN `wanOf_none` and on `edge0_0`'s redistribution `e00_redistribute`
(the solver, by `route_vc`), and the rest are facts about the configuration (`Facts.lean`).
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

theorem network_eq : network = Network.ofSnapshot snapshot := rfl

attribute [local irreducible] network snapshot hostAt

/-! ## The facts, router by router -/

theorem rget (v : Fin network.size) : network.routers[v.val]! = network.routers[v] := by
  simp [getElem!_pos, v.isLt]

theorem facts (v : Fin network.size) :
    rf1 network.routers[v] v = true ∧ rf2 network.routers[v] = true ∧
    rf3 network.routers[v] = true ∧ rf4 network.routers[v] = true ∧
    rf5 network.routers[v] v = true ∧ rf6 network.routers[v] v = true := by
  have h := List.all_eq_true.mp routerFacts_ok v.val
    (List.mem_range.mpr (size_eq ▸ v.isLt))
  unfold routerFacts at h
  rw [rget] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem idx (v : Fin network.size) : network.routers[v].index = v.val := by
  have := (facts v).1
  simp only [rf1, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.1.1

theorem procs (v : Fin network.size) :
    network.routers[v].bgp.isSome = true ∧ network.routers[v].ospf = none ∧
    network.routers[v].isis = none ∧ network.routers[v].ospfLinks = #[] ∧
    network.routers[v].isisLinks = #[] := by
  have := (facts v).1
  simp only [rf1, Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at this
  exact ⟨this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

theorem link_facts (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.advertiseInactive = true ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true := by
  have := (facts v).2.1
  simp only [rf2, Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this l hl
  exact ⟨size_eq ▸ h1, h2, h3, Array.all_eq_true'.mpr h4⟩

theorem sender_lt (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size := (link_facts v hl).1

theorem states_eq (Y : Fin network.size → RouterState) (k : Nat) (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

theorem config_eq (v : Fin network.size) :
    ∃ h : v.val < snapshot.configs.size, network.routers[v].config = snapshot.configs[v.val] := by
  have := (facts v).2.2.2.2.2
  simp only [rf6, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at this
  obtain ⟨⟨⟨_, hlt⟩, hu⟩, hn⟩ := this
  refine ⟨hlt, ?_⟩
  have key : ∀ N, N = Network.ofSnapshot snapshot → ∀ i : Fin N.size,
      N.routers[i].config ∈ snapshot.configs := by
    intro N hN i; subst hN; exact config_mem_of_ofSnapshot snapshot i
  have hmem := key network network_eq v
  rw [getElem!_pos snapshot.configs v.val hlt] at hu hn
  exact config_eq_of_hostname snapshot hmem hlt hu hn

/-! ## Interfaces -/

/-- What peers outside the network may announce, for the conditions: anything. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => True

theorem inBlock_iff {x : Route} : InBlock block x ↔ x.network = FatTree.dst := by
  simp [InBlock, block]

theorem kind_of (v : Fin network.size) (hv : v.val ≠ 108) :
    (ifaceOf v).1 = 2 ∨ (ifaceOf v).1 = 3 := by
  have := (facts v).2.2.2.2.2
  simp only [rf6, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  rcases this.1.1.1 with (h | h) | h
  · exact absurd h hv
  · exact Or.inl h
  · exact Or.inr h

/-- Outside `edge0_0`, the routes of an interface are BGP routes. -/
theorem P_bgp (v : Fin network.size) (hv : v.val ≠ 108) {x : Route} (hx : P v x) :
    x.generated = false ∧ ∃ a, x.bgp = some a := by
  unfold P at hx
  have hk := kind_of v hv
  generalize ifaceOf v = i at hx hk
  obtain ⟨k, S⟩ := i
  simp only at hk
  rcases hk with rfl | rfl
  · obtain ⟨hg, a, ha, _⟩ := hx; exact ⟨hg, a, ha⟩
  · obtain ⟨hg, a, ha, _⟩ := hx; exact ⟨hg, a, ha⟩

theorem isBgp_of (v : Fin network.size) (hv : v.val ≠ 108) {x : Route} (hx : P v x) :
    x.isBgpRoute = true := by
  obtain ⟨hg, a, ha⟩ := P_bgp v hv hx
  simp [Route.isBgpRoute, ha, hg]

/-! ## What the links send -/

theorem mem_netLinks (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    (l.sender, v.val, l.session) ∈ netLinks := by
  unfold netLinks
  refine List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr v.isLt, ?_⟩
  rw [rget]
  exact List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩

theorem link_ok (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    linkFacts (l.sender, v.val, l.session) = true :=
  List.all_eq_true.mp linkFacts_ok _ (mem_netLinks v hl)

def kspec (u v : Nat) (s : Bgp.Session) (main : Bool) (lab : Iface × Iface) : LinkSpec (Iface × Iface) :=
  { sender := u, receiver := v, session := s, main := main, label := lab }

theorem keepVc {u v : Nat} {s : Bgp.Session} {lab : Iface × Iface} {main : Bool}
    (h : kspec u v s main lab ∈ keepLinks)
    {x : Route} (hx : x.network = FatTree.dst) (hpre : IfaceSem lab.1 x) :
    Triple (xfer main (network.routers[u]!).config (network.routers[v]!).config s x) True
      (fun o => ∀ z, o = some z → IfaceSem lab.2 z) (fun _ => True) :=
  keepOk _ h x (fun p hp => by cases hp; exact hx) hpre

/-- **What a neighbor sends of a route of its interface fits the receiver's interface.** -/
theorem sendFitsPost (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (IfaceSem (postOf l.sender v)) k l.session.reverse network.routers[v].config
      l.session x := by
  have hlt := sender_lt v hl
  have hk' : k = network.routers[l.sender]! := by
    rw [getElem!_pos network.routers l.sender hlt]
    rw [Array.getElem?_eq_getElem hlt] at hk
    exact (Option.some.inj hk).symm
  have hcu : k.config = (network.routers[l.sender]!).config := congrArg Router.config hk'
  have hnet : x.network = FatTree.dst := inBlock_iff.mp hin
  have hlf := link_ok v hl
  simp only [linkFacts, Bool.and_eq_true] at hlf
  have hpreOf := hlf.2
  have hmem := mem_netLinks v hl
  by_cases he : isEdge l.sender = true
  · -- From an edge router: BGP routes and main-RIB routes, separately.
    have hm1 : kspec l.sender v l.session false (bgpPre (preOf l.sender), postOf l.sender v) ∈ keepLinks :=
      List.mem_flatMap.mpr ⟨_, hmem, by simp only [he, ite_true]; exact List.mem_cons_self⟩
    have hm2 : kspec l.sender v l.session true (preOf l.sender, postOf l.sender v) ∈ keepLinks :=
      List.mem_flatMap.mpr ⟨_, hmem, by simp only [he, ite_true]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
    refine sendFitsP_of_main hcu ?_ ?_
    · by_cases hb : x.bgp = none
      · exact triple_bgp_none hb
      · have hpre : IfaceSem (bgpPre (preOf l.sender)) x := by
          obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hb
          simp only [he, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or, Bool.or_eq_true,
            Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hpreOf
          rcases hpreOf with ⟨h108, hp'⟩ | ⟨_, hp'⟩
          · rw [hp']
            have hx' : IfaceSem (ifaceOf 108) x := h108 ▸ hx
            rw [e00_facts.1] at hx'
            obtain ⟨hg, hr, h1, h2, h3⟩ := hx'
            simp only [Route.asPath, Route.communities, ha, Option.map_some, Option.getD_some] at hr h1 h2 h3
            exact ⟨hg, a, ha, hr, h1, h2, h3⟩
          · rw [hp']; exact ⟨a, ha⟩
        have ht := keepVc hm1 hnet hpre
        rw [rget v] at ht
        exact triple_mono ht (fun o h => h)
    · intro _
      have hg : x.generated = false := by
        simp only [he, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hpreOf
        rcases hpreOf with ⟨h108, _⟩ | ⟨h108, _⟩
        · have hx' : IfaceSem (ifaceOf 108) x := h108 ▸ hx
          rw [e00_facts.1] at hx'
          exact hx'.1
        · exact (P_bgp ⟨l.sender, hlt⟩ h108 hx).1
      refine ⟨hg, ?_⟩
      have hpre : IfaceSem (preOf l.sender) x := by
        simp only [he, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hpreOf
        rcases hpreOf with ⟨h108, hp'⟩ | ⟨_, hp'⟩
        · rw [hp']; have hx' : IfaceSem (ifaceOf 108) x := h108 ▸ hx
          rwa [e00_facts.1] at hx'
        · rw [hp']; trivial
      have ht := keepVc hm2 hnet hpre
      rw [rget v] at ht
      exact triple_mono ht (fun o h => h)

  · have hm : kspec l.sender v l.session false (preOf l.sender, postOf l.sender v) ∈ keepLinks :=
      List.mem_flatMap.mpr ⟨_, hmem, by simp only [he, Bool.false_eq_true, ite_false]; exact List.mem_cons_self⟩
    have h108 : l.sender ≠ 108 := by
      intro h; rw [h, e00_facts.2.2.2.2.2.2.2.2] at he; exact he rfl
    refine sendFitsP_of_bgp hcu (isBgp_of ⟨l.sender, hlt⟩ h108 hx) ?_
    have hpre : IfaceSem (preOf l.sender) x := by
      simp only [he, Bool.false_eq_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false,
        beq_iff_eq] at hpreOf
      rw [hpreOf]; exact hx
    have ht := keepVc hm hnet hpre
    rw [rget v] at ht
    exact triple_mono ht (fun o h => h)


theorem sendFits (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (P v) k l.session.reverse network.routers[v].config l.session x := by
  have hlf := link_ok v hl
  simp only [linkFacts, Bool.and_eq_true] at hlf
  exact (sendFitsPost v hl hk hx hin).mono fun z hz => ifaceSem_mono hlf.1.1.1 hz

/-! ## The conditions on each router -/

theorem rf3_parts (v : Fin network.size) :
    network.routers[v].conditionalStatics.all (outsideB block ·.network) = true ∧
    network.routers[v].vrf.generatedRoutes.all (outsideB block ·.network) = true ∧
    network.routers[v].ospfLocal.all (outsideB block ·.network) = true ∧
    network.routers[v].isisLocal1.all (outsideB block ·.network) = true ∧
    network.routers[v].isisLocal2.all (outsideB block ·.network) = true ∧
    network.routers[v].announcements.all (outsideB block ·.network) = true ∧
    (∀ p, network.routers[v].bgp = some p → p.aggregates.all (outsideB block ·.network) = true) := by
  have h := (facts v).2.2.1
  unfold rf3 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun p hp => ?_⟩
  rw [hp] at h7
  exact h7

theorem base_fits (v : Fin network.size) {y : Route} (hy : y ∈ network.routers[v].base) :
    FitsP block (P v) y := by
  intro hin
  have h := (facts v).2.2.2.2.1
  unfold rf5 at h
  have h := Array.all_eq_true'.mp h y hy
  simp only [hin, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hv, hb⟩, hg⟩, _⟩, _⟩, _⟩, _⟩ := h
  show IfaceSem (ifaceOf v) y
  rw [hv, e00_facts.1]
  refine ⟨hg, ?_, ?_, ?_, ?_⟩ <;>
    simp [Route.asPath, Route.communities, hb, AsPath.render, CommunitySet.contains]

theorem orig5 (v : Fin network.size) (hv : v.val = 108) (p : BgpProcess)
    (hp : network.routers[v].bgp = some p)
    (name : Option String) (mech : OriginMechanism)
    (hnm : (name, mech) ∈ bgpOrigination network.routers[v].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol) (x : Route)
    (hx : P v x) (hin : InBlock block x) :
    FitsOptP block (IfaceSem (5, [])) (Bgp.redistribute network.routers[v].config p pol mech x) := by
  have hx' : IfaceSem (ifaceOf 108) x := hv ▸ hx
  rw [e00_facts.1] at hx'
  have hcfg : network.routers[v].config = network.routers[108]!.config := by
    rw [← hv, rget]
  have hbgp : network.routers[v].bgp = network.routers[108]!.bgp := by
    rw [← hv, rget]
  rw [hbgp, e00_facts.2.2.1] at hp
  cases hp
  rw [hcfg] at hnm hpol ⊢
  simp only [bgpOrigination, e00_facts.2.2.2.1, ite_true, List.mem_cons, Prod.mk.injEq,
    List.mem_nil_iff, or_false, e00_facts.2.2.2.2.1, e00_facts.2.2.2.2.2.1] at hnm
  rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hlt, hc⟩ := config_eq ⟨108, by rw [size_eq]; decide⟩
    have hc' : network.routers[108]!.config = snapshot.configs[108] := by
      rw [getElem!_pos network.routers 108 (by rw [← Network.size, size_eq]; decide)]
      exact hc
    rw [hc'] at hpol ⊢
    simp only [Option.bind_some] at hpol
    cases hb : x.bgp with
    | some a =>
      have hbr : x.isBgpRoute = true := by simp [Route.isBgpRoute, hb, hx'.1]
      intro y hy
      rw [redistribute_bgpRoute hbr] at hy
      cases hy
    | none =>
      have ht := e00_redistribute pol hpol x (inBlock_iff.mp hin) hb hx'.1
      intro y hy _
      exact of_triple ht hy y rfl
  · simp at hpol

theorem origination (v : Fin network.size) (p : BgpProcess) (hp : network.routers[v].bgp = some p)
    (name : Option String) (mech : OriginMechanism)
    (hnm : (name, mech) ∈ bgpOrigination network.routers[v].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol) (x : Route)
    (hx : P v x) (hin : InBlock block x) :
    FitsOptP block (P v) (Bgp.redistribute network.routers[v].config p pol mech x) := by
  by_cases hv : v.val = 108
  · -- `edge0_0`: its own route.
    intro y hy hyin
    have := orig5 v hv p hp name mech hnm pol hpol x hx hin y hy hyin
    show IfaceSem (ifaceOf v) y
    rw [hv, e00_facts.1]
    exact ifaceSem_mono (i := (5, [])) (by decide) this
  · have hbr := isBgp_of v hv hx
    intro y hy
    rw [redistribute_bgpRoute hbr] at hy
    cases hy

theorem external (v : Fin network.size) (ip : Ip) (s : Bgp.Session)
    (hs : (ip, s) ∈ network.routers[v].externalPeers) (x : Route) (hin : InBlock block x) :
    FitsOptP block (P v) (Bgp.importRoute network.routers[v].config s x) := by
  have hw := List.all_eq_true.mp wanFacts_ok v.val (List.mem_range.mpr (size_eq ▸ v.isLt))
  unfold wanFacts at hw
  rw [rget] at hw
  have hw' := Array.all_eq_true'.mp hw _ hs
  simp only [beq_iff_eq] at hw'
  obtain ⟨hlt, hc⟩ := config_eq v
  have ht := wanOf_none v.val hlt x (inBlock_iff.mp hin) s hw'
  rw [← hc] at ht
  intro y hy
  have := of_triple ht hy
  cases this

theorem blockRouter (v : Fin network.size) : BlockRouterP network block P M network.routers[v] := by
  have hidx := idx v
  have h3 := rf3_parts v
  have hp := procs v
  refine ⟨?_, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro y hy; rw [hidx]; exact base_fits v hy
  · unfold OspfOwnP; rw [hp.2.1]; trivial
  · unfold IsisOwnP; rw [hp.2.2.1]; trivial
  refine ⟨h3.2.2.2.2.2.1, h3.2.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp name mech hnm pol hpol x hx hin
    rw [hidx] at hx ⊢
    exact origination v p hp name mech hnm pol hpol x hx hin
  · intro ip s hs x _ hin
    rw [hidx]
    exact external v ip s hs x hin
  · intro l hl _ _
    exact (link_facts v hl).2.1
  · intro l hl _ _
    exact (link_facts v hl).2.2.2
  · intro l hl k hk x hx hin
    rw [hidx]
    exact sendFits v hl hk hx hin

/-! ## The invariant -/

/-- The invariant of router `v`: it keeps the destination in its interface. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP block (P v) x

theorem input_nextHop {v : Fin network.size} {x : Input} (hx : FatTree.Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨net, asPath, comms, med, origin, h⟩ := hx a ha
  rw [h]
  rfl

theorem step_of (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Open network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (input_nextHop hx)

theorem link_ok2 (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender ≠ v.val ∧ (v.val ≠ 108 ∨ postOf l.sender v = (5, [])) := by
  have h := List.all_eq_true.mp linkFacts2_ok _ (mem_netLinks v hl)
  simp only [linkFacts2, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at h
  exact h

theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Open network v x) (hY : ∀ w, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := step_of v Y x hx
  rw [heq]
  have hp := procs v
  have h := step_blockP (M := M) hst (blockRouter v) ?_ (fun _ _ _ => trivial) ?_ ?_ ?_
  · rw [idx v] at h; exact h
  · rw [idx v, states_eq Y v v.isLt]; exact hY v
  · intro l hl; rw [hp.2.2.2.1] at hl; simp at hl
  · intro l hl; rw [hp.2.2.2.2] at hl; simp at hl
  · intro l hl
    rw [states_eq Y l.sender (sender_lt v hl)]
    exact hY ⟨l.sender, sender_lt v hl⟩

end FatTree.Open.K12.Trial
