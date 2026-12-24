import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Links

/-!
# The invariant: every router keeps the block `dst` within its interface

`Inv v x`: router `v` keeps the block in `PI v` (`KeepsBlockP`, the predicate form), and every
route it holds is usable for forwarding (`AllFwd`). Every update keeps it (`inv_update`), by
`step_blockP`, whose conditions about routes come from the solver: the link conditions
(`linksOk`) and `edge0_0`'s origination (`origKeep`).
-/

namespace FatTree.Open.K12.Trial

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Open.K12.network

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The routes for `dst` router `i` may hold. -/
def PI (i : Nat) : Route → Prop := Iface (roleOf i)

/-- What peers outside the network may announce: anything. -/
def MI (_ : Nat) (_ : Ip) (_ : Route) : Prop := True

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP block (PI v) x ∧ AllFwd x

theorem iface_bgp {ro : Role} {x : Route} (h : ro ≠ .e00) (hx : Iface ro x) :
    x.bgp.isSome = true ∧ x.generated = false ∧ x.nonRouting = false := by
  cases ro with
  | e00 => exact absurd rfl h
  | a0 => exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  | core => exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  | aggr => exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  | edge => exact ⟨hx.1, hx.2.1, hx.2.2.1⟩

theorem isBgp_of {x : Route} (h : x.bgp.isSome = true ∧ x.generated = false ∧ x.nonRouting = false) :
    x.isBgpRoute = true := by
  simp [Route.isBgpRoute, h.1, h.2.1]

/-- A triple with a weaker postcondition and errors allowed. -/
theorem triple_weak {α : Type} {e : EvalM α} {Q R : α → Prop} {E : String → Prop}
    (ht : Triple e True Q E) (h : ∀ a, Q a → R a) : Triple e True R (fun _ => True) := by
  cases e with
  | ok a => exact Triple.iff.mpr fun _ => h a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => trivial

/-! ## The links of the table -/

theorem mem_links {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    ({ sender := l.sender, receiver := i, session := l.session,
       label := (roleOf l.sender, roleOf i, deliverRoles (roleOf l.sender) (roleOf i)) } :
       LinkSpec Label) ∈ table.links ∧
    (roleOf l.sender = .e00 →
      ({ sender := l.sender, receiver := i, session := l.session, main := true,
         label := (roleOf l.sender, roleOf i, false) } : LinkSpec Label) ∈ table.links) := by
  have hl' : l ∈ (network.routers[i.val]!).bgpLinks := by rw [getElem_fin]; exact hl
  constructor
  · refine List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
    refine List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl', ?_⟩
    exact List.mem_cons_self
  · intro he
    refine List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
    refine List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl', ?_⟩
    refine List.mem_cons_of_mem _ ?_
    simp [he]

theorem getElem!_of_some {j : Nat} {k : Router} (hk : network.routers[j]? = some k) :
    network.routers[j]! = k := by
  simp [getElem!_def, hk]

/-- What a neighbor sends of a route of its interface fits the receiver's interface, and is a
BGP route. -/
theorem send_strong (i : Fin network.size) :
    ∀ l ∈ network.routers[i].bgpLinks, ∀ k, network.routers[l.sender]? = some k →
      ∀ x, PI l.sender x → InBlock block x →
      SendFitsP block (fun z => PI i z ∧ z.bgp.isSome = true) k l.session.reverse
        network.routers[i].config l.session x := by
  intro l hl k hk x hx hin
  have hnet : x.network = dst := inBlock_iff.mp hin
  have hk' := getElem!_of_some hk
  obtain ⟨hm1, hm2⟩ := mem_links hl
  rw [← getElem_fin]
  refine sendFitsP_of_main (cu := (network.routers[l.sender]!).config) (by rw [hk']) ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      have ht := linksOk _ hm1 x (fun p hp => by cases hp; exact hnet)
        ⟨hx, fun _ => by simp [hb]⟩
      exact triple_weak ht fun o ho z hz => ho.1 z hz
  · intro hnb
    by_cases he : roleOf l.sender = .e00
    · have hx' : Iface .e00 x := he ▸ hx
      refine ⟨hx'.2.1, ?_⟩
      have ht := linksOk _ (hm2 he) x (fun p hp => by cases hp; exact hnet)
        ⟨hx, fun h => by cases h⟩
      exact triple_weak ht fun o ho z hz => ho.1 z hz
    · have := isBgp_of (iface_bgp he hx)
      rw [this] at hnb
      cases hnb

/-! ## `edge0_0` -/

theorem network_eq : network = Network.ofSnapshot snapshot := by
  with_unfolding_all rfl

theorem config_e00 (i : Fin network.size) (he : roleOf i = .e00) : network.routers[i].config = c0 := by
  have h108 := e00Facts.only i he
  have hmem : ∀ j (h : j < (Network.ofSnapshot snapshot).size),
      (Network.ofSnapshot snapshot).routers[j].config ∈ snapshot.configs :=
    fun j h => config_mem_of_ofSnapshot (s := snapshot) ⟨j, h⟩
  rw [← network_eq] at hmem
  have hi := hmem i i.isLt
  have hhost : network.routers[i].config.hostname = snapshot.configs[108].hostname := by
    have := e00Facts.host
    rw [getElem!_pos snapshot.configs 108 e00Facts.ltc] at this
    rw [← this, ← getElem_fin, h108]
  have := config_eq_of_hostname snapshot hi e00Facts.ltc
    (by rw [← getElem!_pos snapshot.configs 108 e00Facts.ltc]; exact e00Facts.unique) hhost
  show network.routers[i.val].config = c0
  rw [this, c0, getElem!_pos snapshot.configs 108 e00Facts.ltc]

theorem bgp_e00 (i : Fin network.size) (he : roleOf i = .e00) : network.routers[i].bgp = some p0 := by
  rw [← getElem_fin, e00Facts.only i he]
  exact e00Facts.bgp

/-- What a router originates from a route of its interface fits its interface, and is a BGP
route. -/
theorem orig_strong (i : Fin network.size) : ∀ p, network.routers[i].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination network.routers[i].config p →
    ∀ pol, name.bind network.routers[i].config.routingPolicies.find? = some pol →
    ∀ x, PI i x → InBlock block x →
    FitsOptP block (fun z => PI i z ∧ z.bgp.isSome = true)
      (Bgp.redistribute network.routers[i].config p pol mech x) := by
  intro p hp name mech hm pol hpol x hx hin
  by_cases he : roleOf i = .e00
  · rw [bgp_e00 i he] at hp
    cases hp
    rw [config_e00 i he] at hm hpol ⊢
    have hx' : Iface .e00 x := he ▸ hx
    have ht := origKeep name mech hm pol hpol x hx' (inBlock_iff.mp hin)
    refine fitsOptP_of_triple (triple_weak ht ?_)
    intro o ho z hz
    have := ho z hz
    exact ⟨by unfold PI; rw [he]; exact this.1, this.2⟩
  · have := isBgp_of (iface_bgp he hx)
    intro y hy
    rw [redistribute_bgp this] at hy
    cases hy

/-! ## The conditions of `step_blockP` -/

theorem fitsOptP_mono {Q R : Route → Prop} {e : EvalM (Option Route)} (h : FitsOptP block Q e)
    (hQR : ∀ z, Q z → R z) : FitsOptP block R e :=
  fun y hy hin => hQR y (h y hy hin)

theorem blockRouter (i : Fin network.size) : BlockRouterP network block PI MI network.routers[i] where
  base := by
    intro y hy hin
    obtain ⟨he, hb, hg, hpr⟩ := (facts i).base y hy hin
    rw [(facts i).index]
    show Iface (roleOf i) y
    rw [he]
    refine ⟨?_, hg, ?_, ⟨?_, ?_⟩, fun h => by simp [hb] at h, fun _ => hpr⟩
    · simp [Route.asPath, hb]; rfl
    · simp [Route.communities, hb, CommunitySet.contains]
    · simp [Route.communities, hb, CommunitySet.contains]
    · simp [Route.communities, hb, CommunitySet.contains]
  statics := by rw [(facts i).statics]; simp
  generated := by rw [(facts i).gens]; simp
  ospfLocal := (facts i).ospfLocal
  isisLocal1 := (facts i).isisLocal1
  isisLocal2 := (facts i).isisLocal2
  ospfOwn := by unfold OspfOwnP; rw [(facts i).ospf]; trivial
  isisOwn := by unfold IsisOwnP; rw [(facts i).isis]; trivial
  bgp := {
    announcements := (facts i).announcements
    aggregates := by
      intro p hp
      obtain ⟨q, hq, hagg, _⟩ := (facts i).bgp
      rw [hq] at hp
      cases hp
      exact hagg
    origination := by
      intro p hp name mech hm pol hpol x hx hin
      rw [(facts i).index] at hx ⊢
      exact fitsOptP_mono (orig_strong i p hp name mech hm pol hpol x hx hin) fun z h => h.1
    external := by
      intro ip s hs x _ hin y hy
      exact absurd hy (import_none_of_rejects ((facts i).ext _ hs) (inBlock_iff.mp hin))
    addPaths := fun l hl _ _ => ((facts i).links l hl).2.2.1
    generated := fun l hl _ _ => ((facts i).links l hl).2.2.2.1
    send := by
      intro l hl k hk x hx hin
      rw [(facts i).index]
      exact (send_strong i l hl k hk x hx hin).mono fun z h => h.1 }

/-! ## The invariant is kept -/

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP block (PI k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · refine ⟨keepsBlockP_empty, ?_⟩
    intro y hy
    simp [RouterState.routes] at hy

theorem open_nh {v : Fin network.size} {x : Input} (hx : Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨n, ap, c, m, o, h⟩ := hx a ha
  rw [h]
  rfl

theorem open_fwd {v : Fin network.size} {x : Input} (hx : Open network v x) :
    ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨n, ap, c, m, o, h⟩ := hx a ha
  rw [h]
  rfl

theorem inv_empty (v : Fin network.size) : Inv v {} :=
  ⟨keepsBlockP_empty, fun y hy => by simp [RouterState.routes] at hy⟩

theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok v Y x (open_nh hx)
  rw [heq]
  have hidx := (facts v).index
  refine ⟨?_, step_fwd hst (facts v).fwd (fun k => (states_inv hY k).2) (open_fwd hx)⟩
  have := step_blockP hst (blockRouter v) (by rw [hidx]; exact (states_inv hY v).1)
    (fun _ _ _ => trivial) (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
    (fun l _ => (states_inv hY _).1)
  rwa [hidx] at this

end FatTree.Open.K12.Trial
