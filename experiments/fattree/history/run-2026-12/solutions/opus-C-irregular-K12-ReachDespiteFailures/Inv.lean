import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Links

/-!
# The invariant: every router keeps the destination within its interface

`KeepsBlockP block (P i)`, kept by every update (`step_blockP`), from the conditions of each
router (`BlockRouterP`): the ones about BGP links come from the solver (`table_vc`), the one
about `edge0_0`'s origination too (`origin_keeps`), and the others from the checked facts.
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxRecDepth 100000

attribute [local irreducible] network

/-- The routes for the destination router `k` may hold. -/
def P (k : Nat) (r : Route) : Prop := Iface (role k) r

/-- No peer outside the network. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

theorem dst_of_inBlock {x : Route} (h : InBlock block x) : x.network = FatTree.dst := by
  simpa [InBlock, block] using h

theorem inBlock_dst {x : Route} (h : x.network = FatTree.dst) : InBlock block x := by
  simp [InBlock, block, h]

theorem iface_gen {ρ : Role} {x : Route} (h : Iface ρ x) : x.generated = false := by
  cases ρ <;> simp_all [Iface]

theorem iface_bgp {ρ : Role} {x : Route} (h : Iface ρ x) (hρ : ρ ≠ .E00) :
    x.isBgpRoute = true := by
  cases ρ <;> simp_all [Iface, Route.isBgpRoute]

theorem iface_e00_of_none {y : Route} (hb : y.bgp = none) (hg : y.generated = false) :
    Iface .E00 y := by
  simp only [Iface, Route.asPath, Route.communities, hb, Option.map_none, Option.getD_none]
  exact ⟨rfl, CommunitySet.contains_empty _, CommunitySet.contains_empty _,
    CommunitySet.contains_empty _, hg⟩

/-! ## The links, from the solver's conditions -/

theorem spec_mem (i : Fin network.size) {l : BgpLink} (hl : l ∈ (network.routers[i]).bgpLinks)
    (m : Bool) (hm : m = true → role l.sender = .E00) :
    ({ sender := l.sender, receiver := i.1, session := l.session, main := m,
       label := ⟨role l.sender, role i.1, m⟩ } : LinkSpec Label) ∈ linkSpecs := by
  unfold linkSpecs
  refine List.mem_flatMap.mpr ⟨network.routers[i], Array.getElem_mem_toList _, ?_⟩
  rw [(facts i).index]
  refine List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩
  cases m
  · split <;> simp
  · rw [if_pos (by simpa using hm rfl)]
    simp

theorem keep_of_post {lab : Label} {ip : Ip} {e : EvalM (Option Route)}
    (h : Triple e True (Post lab ip) (Err lab)) :
    Triple e True (fun o => ∀ z, o = some z → Iface lab.dst z ∧ z.bgp.isSome = true)
      (fun _ => True) := by
  unfold Post Err at h
  cases hd : delivers lab.src lab.dst <;> simp only [hd, Bool.cond_true, Bool.cond_false] at h
  · exact h
  · exact triple_weaken (Q := fun z => z.network = FatTree.dst ∧ z.nextHop = .ip ip ∧
      Iface lab.dst z ∧ z.bgp.isSome = true) h (fun z hz => hz.2.2)

/-- What a link carries of a route of its sender's interface is in its receiver's. -/
theorem link_keep (i : Fin network.size) {l : BgpLink} (hl : l ∈ (network.routers[i]).bgpLinks)
    (x : Route) (hx : P l.sender x) (hin : InBlock block x) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot i.1) l.session x) True
      (fun o => ∀ z, o = some z → P i.1 z ∧ z.bgp.isSome = true) (fun _ => True) := by
  cases hb : x.bgp with
  | none => exact triple_bgp_none hb
  | some a =>
    have hvc := table_vc _ (spec_mem i hl false (by simp)) x (fun _ h => by cases h)
      ⟨dst_of_inBlock hin, hx, by simp [hb, iface_gen hx]⟩
    exact keep_of_post hvc

/-- The same for the main-RIB routes `edge0_0` could export directly. -/
theorem link_main (i : Fin network.size) {l : BgpLink} (hl : l ∈ (network.routers[i]).bgpLinks)
    (hE : role l.sender = .E00) (x : Route) (hx : P l.sender x) (hin : InBlock block x) :
    Triple (transferMain (configAt snapshot l.sender) (configAt snapshot i.1) l.session x) True
      (fun o => ∀ z, o = some z → P i.1 z ∧ z.bgp.isSome = true) (fun _ => True) := by
  have hvc := table_vc _ (spec_mem i hl true (fun _ => hE)) x (fun _ h => by cases h)
    ⟨dst_of_inBlock hin, hx, by simp⟩
  exact keep_of_post hvc

/-- Over a link that `delivers`, a route of the sender's interface gets through. -/
theorem link_deliver (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[i]).bgpLinks) (hd : delivers (role l.sender) (role i.1) = true)
    (x : Route) (hx : P l.sender x) (hn : x.network = FatTree.dst) (hb : x.bgp.isSome = true) :
    ∃ e, Bgp.exportRoute (configAt snapshot l.sender) l.session.reverse x = .ok (some e) ∧
      ∃ z, Bgp.importRoute (configAt snapshot i.1) l.session e = .ok (some z) ∧
        z.network = FatTree.dst ∧ z.nextHop = .ip l.session.remoteIp ∧ P i.1 z ∧
        z.bgp.isSome = true := by
  have hvc := table_vc _ (spec_mem i hl false (by simp)) x (fun _ h => by cases h)
    ⟨hn, hx, by simp [hb, iface_gen hx]⟩
  simp only [table, Post, Err, hd, Bool.cond_true] at hvc
  exact through_of_triple hvc

/-! ## Each router's conditions -/

theorem config_of_get? {j : Nat} {k : Router} (hk : network.routers[j]? = some k) :
    ∃ h : j < network.size, k = network.routers[(⟨j, h⟩ : Fin network.size)] ∧
      k.config = configAt snapshot j := by
  obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp hk
  exact ⟨h, rfl, (facts ⟨j, h⟩).config⟩

/-- What a router originates stays within its interface; at `edge0_0` it is also a BGP route. -/
theorem origin_fits (i : Fin network.size) (Q : Route → Prop)
    (hQ : ∀ z, P i.1 z ∧ z.bgp.isSome = true → Q z) :
    ∀ p, (network.routers[i]).bgp = some p → ∀ name mech,
      (name, mech) ∈ bgpOrigination (network.routers[i]).config p →
      ∀ pol, name.bind (network.routers[i]).config.routingPolicies.find? = some pol →
      ∀ x, P i.1 x → InBlock block x →
        FitsOptP block Q (Bgp.redistribute (network.routers[i]).config p pol mech x) := by
  intro p hp name mech hnm pol hpol x hx hin
  by_cases hr : role i.1 = .E00
  · have E := e00Facts
    have hi : i = e00 := E.unique i hr
    subst hi
    obtain ⟨p', hp', hred, hind⟩ := E.bgp
    rw [hp] at hp'
    cases hp'
    simp only [bgpOrigination, E.exp, if_true, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff,
      or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hred, (facts e00).config] at hpol
      rw [(facts e00).config]
      simp only [Option.bind_some] at hpol
      refine fitsOptP_of_triple (triple_mono
        (origin_keeps p pol hpol x (by unfold P at hx; rw [hr] at hx; exact hx)
          (dst_of_inBlock hin)) ?_)
      intro o h z hz
      exact hQ z ⟨by unfold P; rw [hr]; exact (h z hz).1, (h z hz).2⟩
    · rw [hind] at hpol
      cases hpol
  · have hbgp := iface_bgp hx hr
    intro y hy
    rw [redistribute_bgp hbgp] at hy
    cases hy

/-- What a neighbor sends of a route of its interface, imported, is in the interface. -/
theorem send_fits (i : Fin network.size) (Q : Route → Prop)
    (hQ : ∀ z, P i.1 z ∧ z.bgp.isSome = true → Q z) :
    ∀ l ∈ (network.routers[i]).bgpLinks, ∀ k, network.routers[l.sender]? = some k →
      ∀ x, P l.sender x → InBlock block x →
        SendFitsP block Q k l.session.reverse (network.routers[i]).config l.session x := by
  intro l hl k hk x hx hin
  obtain ⟨_, _, hkc⟩ := config_of_get? hk
  rw [(facts i).config]
  refine sendFitsP_of_main hkc
    (triple_mono (link_keep i hl x hx hin) fun o h z hz => hQ z (h z hz)) fun hnb => ?_
  by_cases hE : role l.sender = .E00
  · exact ⟨iface_gen hx, triple_mono (link_main i hl hE x hx hin) fun o h z hz => hQ z (h z hz)⟩
  · rw [iface_bgp hx hE] at hnb
    cases hnb

theorem blockRouter (i : Fin network.size) : BlockRouterP network block P M (network.routers[i]) := by
  have F := facts i
  have hidx := F.index
  obtain ⟨p, hp, hagg⟩ := F.bgp
  refine { base := ?_, statics := F.statics, generated := F.generated, ospfLocal := F.ospfLocal,
           isisLocal1 := F.isisLocal1, isisLocal2 := F.isisLocal2, ospfOwn := ?_, isisOwn := ?_,
           bgp := ?_ }
  · intro y hy hin
    rw [hidx]
    rcases F.base y hy with h | ⟨hr, hb, hg⟩
    · exact absurd hin (outside_of_outsideB h)
    · show Iface (role i.1) y
      rw [hr]
      exact iface_e00_of_none hb hg
  · unfold OspfOwnP; rw [F.ospf]; trivial
  · unfold IsisOwnP; rw [F.isis]; trivial
  refine { announcements := by rw [F.announcements]; simp
           aggregates := fun p' hp' => by rw [hp] at hp'; cases hp'; exact hagg
           origination := ?_, external := ?_, addPaths := ?_, generated := ?_, send := ?_ }
  · rw [hidx]; exact origin_fits i _ fun z h => h.1
  · intro ip s hmem
    rw [F.externalPeers] at hmem
    simp at hmem
  · intro l hl k _
    exact (F.links l hl).1
  · intro l hl k _
    exact (F.links l hl).2.2.1
  · rw [hidx]; exact send_fits i _ fun z h => h.1

/-- The states an update reads keep the block, when the routers' states do. -/
theorem keeps_states (Y : Fin network.size → RouterState)
    (hY : ∀ w, KeepsBlockP block (P w.1) (Y w)) (k : Nat) :
    KeepsBlockP block (P k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

/-- **An update keeps the invariant.** -/
theorem inv_step (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, KeepsBlockP block (P w.1) (Y w)) {st : RouterState}
    (h : (network.routers[v]).step network.routers (network.states Y) #[] = .ok st) :
    KeepsBlockP block (P v.1) st := by
  have hk := keeps_states Y hY
  have := step_blockP h (blockRouter v) (hk _) (by simp) (fun l _ => hk _) (fun l _ => hk _)
    (fun l _ => hk _)
  rwa [(facts v).index] at this

end FatTree.Irregular.K12.Proof
