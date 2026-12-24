import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Tables
import experiments.fattree.runs.trial.Vcs

/-!
# The invariant: every router keeps the destination in its interface

`Inv v x`: router `v` keeps the block of the destination in its interface `P v`
(`KeepsBlockP`), and every route it holds is usable for forwarding (`AllFwd`).
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The block: the destination only. -/
def block (p : Prefix) : Bool := p == dstP

/-- What the WAN may announce: anything. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => True

def Inv (v : Fin network.size) (x : RouterState) : Prop :=
  KeepsBlockP block (P v.val) x ∧ AllFwd x

theorem inBlock_iff {r : Route} : InBlock block r ↔ r.network = dstP := by
  simp [InBlock, block]

/-! ## What the interfaces say -/

theorem P_gen {u : Nat} {x : Route} (h : P u x) : x.generated = false := by
  unfold P at h
  split at h <;> first | exact h.1 | exact h.elim

theorem P_render {u : Nat} {x : Route} (hu : u ≠ 12) (h : P u x) : x.asPath.render ≠ "" := by
  unfold P at h
  split at h
  all_goals first
    | exact absurd rfl hu
    | exact h.elim
    | (simp only [pAggr0, pAggrL, pAggrR, pCoreL, pCoreR, pE01, pEdge1, pEdge2, pEdge3] at h
       intro he
       rw [he] at h
       simp at h)

theorem P_bgp {u : Nat} {x : Route} (hu : u ≠ 12) (h : P u x) : x.bgp.isSome = true := by
  have := P_render hu h
  cases hb : x.bgp with
  | none => simp [Route.asPath, hb, AsPath.render_nil] at this
  | some _ => rfl

theorem P_isBgp {u : Nat} {x : Route} (hu : u ≠ 12) (h : P u x) : x.isBgpRoute = true := by
  simp [Route.isBgpRoute, P_bgp hu h, P_gen h]


/-! ## The structure of the routers -/

structure RFacts (r : Router) : Prop where
  statics : r.conditionalStatics = #[]
  gens : r.vrf.generatedRoutes = #[]
  ospfLocal : r.ospfLocal = #[]
  isisLocal1 : r.isisLocal1 = #[]
  isisLocal2 : r.isisLocal2 = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  ospfLinks : r.ospfLinks = #[]
  isisLinks : r.isisLinks = #[]
  announcements : r.announcements = #[]
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧
    p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    p.independentNetworkPolicy = none
  exportRib : r.config.exportBgpFromBgpRib = true
  links : ∀ l ∈ r.bgpLinks, l.sender < 20 ∧ l.sender ≠ r.index ∧
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[]
  ext : ∀ a ∈ r.externalPeers, (8 ≤ r.index ∧ r.index < 12) ∧
    a.2.localEnd.af.importPolicy = some "FROM-WAN"
  base : ∀ y ∈ r.base, y.network = dstP →
    r.index = 12 ∧ y.bgp = none ∧ y.generated = false ∧ y.protocol = .connected

theorem rfacts (i : Fin network.size) : RFacts network.routers[i] := by
  have h := struct_ok i
  simp only [structB, Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Array.all_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ :=
    h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, h12, ?_, ?_, ?_⟩
  · revert h11
    cases network.routers[i].bgp with
    | none => simp
    | some p =>
      simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq, Option.isNone_iff_eq_none]
      intro h
      exact ⟨p, rfl, h.1.1, h.1.2, h.2⟩
  · intro l hl
    have := h13 l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  · intro a ha
    split at h14
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Array.all_eq_true', beq_iff_eq] at h14
      exact ⟨hc, h14 a ha⟩
    · simp only [Array.isEmpty_iff] at h14
      rw [h14] at ha
      simp at ha
  · intro y hy hn
    split at h15
    · rename_i hc
      simp only [beq_iff_eq] at hc
      simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true,
        Option.isNone_iff_eq_none, Bool.not_eq_true', beq_iff_eq] at h15
      rcases h15 y hy with h | h
      · exact absurd hn h
      · exact ⟨hc, h.1.1, h.1.2, h.2⟩
    · simp only [Array.all_eq_true', bne_iff_ne, ne_eq] at h15
      exact absurd hn (h15 y hy)


/-! ## The conditions of `step_blockP` -/

/-- The link of `l` into router `i`, as a row of the tables. -/
def spec (main : Bool) (i : Fin network.size) (l : BgpLink) : LinkSpec (Nat × Nat) :=
  { sender := l.sender, receiver := network.routers[i].index, session := l.session, main
    label := (l.sender, network.routers[i].index) }

theorem mem_allLinks {main : Bool} (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[i].bgpLinks) : spec main i l ∈ allLinks main := by
  unfold allLinks
  exact List.mem_flatMap.mpr ⟨network.routers[i], Array.mem_toList_iff.mpr (Array.getElem_mem _),
    List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩⟩

/-- What a neighbor sends of its interface, imported, is in the receiver's interface. -/
theorem send_fits (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (fun z => P network.routers[i].index z ∧ z.bgp.isSome = true) k
      l.session.reverse network.routers[i].config l.session x := by
  have hn : x.network = dstP := inBlock_iff.mp hin
  rw [cfg_eq i, ← index_eq i]
  have hvc := keepVc _ (mem_allLinks (main := false) i hl)
  refine sendFitsP_of_main (cfg_eq' hk) ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      have ht := hvc x (fun p hp => by cases hp; exact hn) ⟨by simp [hb], hx⟩
      dsimp only [spec] at ht
      exact triple_mono ht fun o h z hz => h z hz
  · intro hnb
    refine ⟨P_gen hx, ?_⟩
    by_cases h12 : l.sender = 12
    · have hb : x.bgp = none := by
        cases hb : x.bgp with
        | none => rfl
        | some _ => simp [Route.isBgpRoute, hb, P_gen hx] at hnb
      have hmem : spec true i l ∈ mainTable.links := List.mem_filter.mpr ⟨mem_allLinks i hl, by simp [spec, h12]⟩
      have ht := mainVc _ hmem x (fun p hp => by cases hp; exact hn) ⟨hb, hx⟩
      dsimp only [spec] at ht
      exact triple_mono ht fun o h z hz => h z hz
    · rw [P_isBgp h12 hx] at hnb
      cases hnb

/-- The conditions on every router. -/
theorem blockRouter (i : Fin network.size) : BlockRouterP network block P M network.routers[i] := by
  have F := rfacts i
  have hidx := index_eq i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy hin
    obtain ⟨h12, hb, hg, -⟩ := F.base y hy (inBlock_iff.mp hin)
    rw [h12]
    refine ⟨hg, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp [Route.asPath, Route.communities, hb, AsPath.render_nil, CommunitySet.contains_empty, down, Bgp.noAdvertise, Bgp.noExport]
  · rw [F.statics]; simp
  · rw [F.gens]; simp
  · rw [F.ospfLocal]; simp
  · rw [F.isisLocal1]; simp
  · rw [F.isisLocal2]; simp
  · unfold OspfOwnP; rw [F.ospf]; trivial
  · unfold IsisOwnP; rw [F.isis]; trivial
  · obtain ⟨p0, hp0, hagg, hred, hind⟩ := F.bgp
    refine ⟨by rw [F.announcements]; simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hp0] at hp; cases hp
      simp [hagg]
    · intro p hp name mech hmem pol hpol x hx hin
      rw [hp0] at hp; cases hp
      by_cases hbx : x.isBgpRoute = true
      · intro y hy
        rw [redistribute_bgp hbx] at hy
        cases hy
      · have h12 : network.routers[i].index = 12 := by
          refine Classical.byContradiction fun h => ?_
          exact hbx (P_isBgp h hx)
        have hb : x.bgp = none := by
          cases hb : x.bgp with
          | none => rfl
          | some _ => simp [Route.isBgpRoute, hb, P_gen hx] at hbx
        simp only [bgpOrigination, F.exportRib, ↓reduceIte, hred, hind, List.mem_cons,
          List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hi : i.val = 12 := by rw [← hidx, h12]
          have hc : network.routers[i].config = configAt snapshot 12 := by rw [cfg_eq i, hi]
          rw [hc] at hpol ⊢
          rw [h12]
          have ht := orig12_keep p0 x (inBlock_iff.mp hin) hb
          simp only [orig12] at ht
          simp only [Option.bind_some] at hpol
          rw [hpol] at ht
          exact fitsOptP_of_triple (triple_mono ht fun o h z hz => (h z hz).1)
        · simp at hpol
    · intro ip s hs x _ hin
      obtain ⟨⟨h8, h12⟩, hpol⟩ := F.ext (ip, s) hs
      have hc : network.routers[i].index = 8 ∨ network.routers[i].index = 9 ∨
          network.routers[i].index = 10 ∨ network.routers[i].index = 11 := by omega
      rw [cfg_eq i, ← hidx]
      have ht := wan_none _ hc s hpol x (inBlock_iff.mp hin)
      exact fitsOptP_of_triple (triple_mono ht fun o h z hz => (h z hz).elim)
    · intro l hl k _
      exact (F.links l hl).2.2.1
    · intro l hl k _
      simp [(F.links l hl).2.2.2.2]
    · intro l hl k hk x hx hin
      exact (send_fits i hl hk hx hin).mono fun z h => h.1


/-! ## Updates keep the invariant -/

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, Every, RouterState.routes]

theorem inv_empty (v : Fin network.size) : Inv v {} := ⟨keepsBlockP_empty, allFwd_empty⟩

/-- What the WAN announces has a next hop and is usable for forwarding. -/
theorem open_input {v : Fin network.size} {x : Input} (hx : _root_.FatTree.Open network v x) :
    (∀ a ∈ x, a.2.nextHopIp?.isSome = true) ∧ (∀ a ∈ x, Fwd a.2) := by
  constructor
  · intro a ha
    obtain ⟨_, _, _, _, _, h⟩ := hx a ha
    rw [h]; rfl
  · intro a ha
    obtain ⟨_, _, _, _, _, h⟩ := hx a ha
    rw [h]; rfl

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP block (P k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  by_cases h : k < network.size
  · rw [dif_pos h]; exact hY _
  · rw [dif_neg h]; exact ⟨keepsBlockP_empty, allFwd_empty⟩

/-- An update, as the step of the router. -/
theorem update_step (v : Fin network.size) (Y : network.system.States) {x : Input}
    (hx : _root_.FatTree.Open network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (open_input hx).1

theorem inv_step (v : Fin network.size) (Y : network.system.States) {x : Input}
    (hx : _root_.FatTree.Open network v x) (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) : Inv v st := by
  have hall := states_inv hY
  refine ⟨?_, step_fwd hst (fwd_ok v) (fun k => (hall k).2) (open_input hx).2⟩
  have := step_blockP (M := M) hst (blockRouter v) (hall _).1 (fun _ _ _ => trivial)
    (fun l _ => (hall _).1) (fun l _ => (hall _).1) (fun l _ => (hall _).1)
  rw [index_eq] at this
  exact this

theorem inv_update (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : _root_.FatTree.Open network v x) (hY : ∀ w, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  exact inv_step v Y hx hY hst

end FatTree.Open.K4.Sol
