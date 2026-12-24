import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.Basics

/-!
# The invariant: every router keeps the destination in its interface

`KeepsBlockP blk (P i)`, kept by every update (`step_blockP`), from the conditions of each
router (`blockRouter`): the BGP links' conditions are the solver's (`linksOk`), redistribution
at `edge0_0` too (`origin_keeps`), and the rest is structure (`Basics`).
-/

namespace FatTree.Irregular.K4.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-! ## The interfaces, case by case -/

theorem B_none {u : Nat} {r : Route} (h : B u r) (hn : r.bgp = none) :
    u = 12 ∧ r.protocol = .connected := by
  unfold B at h
  split at h <;> simp_all

theorem B_some {u : Nat} {r : Route} {a : BgpAttrs} (h : B u r) (ha : r.bgp = some a) :
    A u a := by
  unfold B at h
  split at h <;> simp_all

theorem B_ne12 {u : Nat} {r : Route} (h : B u r) (hu : u ≠ 12) :
    r.nonRouting = false ∧ ∃ a, r.bgp = some a := by
  unfold B at h
  split at h
  all_goals first
    | (exfalso; omega)
    | (obtain ⟨h1, a, h2, -⟩ := h; exact ⟨h1, a, h2⟩)
    | simp_all

/-! ## The links of the table -/

theorem spec_mem (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (m : Bool) (k : Nat)
    (hk : k = 0 ∧ m = false ∨ k = 1 ∧ m = true ∨ k = 2 ∧ m = false ∧ wanted l.sender i.val = true) :
    ({ sender := l.sender, receiver := i.val, session := l.session, main := m,
       label := (l.sender, i.val, k) } : LinkSpec (Nat × Nat × Nat)) ∈ specs := by
  simp only [specs, List.mem_flatMap]
  refine ⟨i, List.mem_finRange _, l, Array.mem_toList_iff.mpr hl, ?_⟩
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hw⟩
  · simp
  · simp
  · simp [hw]

theorem vc_of (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (m : Bool) (k : Nat)
    (hk : k = 0 ∧ m = false ∨ k = 1 ∧ m = true ∨ k = 2 ∧ m = false ∧ wanted l.sender i.val = true)
    (x : Route) (hx : x.network = FatTree.dst) (hpre : pre3 k l.sender x) :
    Triple (xfer m (configAt snapshot l.sender) (configAt snapshot i.val) l.session x) True
      (post3 k i.val l.session.remoteIp) (fun _ => err3 k) :=
  linksOk _ (spec_mem i hl m k hk) x (fun p hp => by cases hp; exact hx) hpre

/-! ## The conditions on each router -/

theorem getElem?_sender {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    ∃ h : l.sender < network.size, k = network.routers[l.sender] := by
  have h : l.sender < network.size := (link_facts hl).2.2.2.1
  rw [Array.getElem?_eq_getElem h] at hk
  exact ⟨h, (Option.some.inj hk).symm⟩

theorem cfg_sender {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    k.config = configAt snapshot l.sender := by
  obtain ⟨h, rfl⟩ := getElem?_sender hl hk
  exact cfg_eq ⟨l.sender, h⟩

theorem inBlock_dst {x : Route} (h : InBlock blk x) : x.network = FatTree.dst := by
  simpa [InBlock, blk] using h

theorem send_ok' (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) (x : Route) (hx : P l.sender x)
    (hxin : InBlock blk x) :
    SendFitsP blk (fun z => P i.val z ∧ BS i.val z) k l.session.reverse network.routers[i].config
      l.session x := by
  have hnet := inBlock_dst hxin
  rw [cfg_eq i]
  refine sendFitsP_of_main (cfg_sender hl hk) ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      have ht := vc_of i hl false 0 (Or.inl ⟨rfl, rfl⟩) x hnet ⟨hx.1, a, hb, B_some hx.2 hb⟩
      exact ht
  · intro hbgp
    have hn : x.bgp = none := by
      simp only [Route.isBgpRoute, hx.1, Bool.not_false, Bool.and_true,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hbgp
      exact hbgp
    have ht := vc_of i hl true 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) x hnet ⟨hx, hn⟩
    exact ⟨hx.1, ht⟩

theorem send_ok (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) (x : Route) (hx : P l.sender x)
    (hxin : InBlock blk x) :
    SendFitsP blk (P i.val) k l.session.reverse network.routers[i].config l.session x :=
  (send_ok' i hl hk x hx hxin).mono fun _ h => h.1

theorem origination_ok' (i : Fin network.size) :
    ∀ p, network.routers[i].bgp = some p → ∀ name mech,
      (name, mech) ∈ bgpOrigination network.routers[i].config p →
      ∀ pol, name.bind network.routers[i].config.routingPolicies.find? = some pol →
      ∀ x, P network.routers[i].index x → InBlock blk x →
        FitsOptP blk (fun z => P network.routers[i].index z ∧ BS network.routers[i].index z) (Bgp.redistribute network.routers[i].config p pol mech x) := by
  intro p hp name mech hnm pol hpol x hx hxin y hy _
  rw [index_eq] at hx ⊢
  cases hb : x.bgp with
  | some a =>
    have : x.isBgpRoute = true := by simp [Route.isBgpRoute, hb, hx.1]
    rw [redistribute_bgp this] at hy
    cases hy
  | none =>
    obtain ⟨hi, hprot⟩ := B_none hx.2 hb
    obtain ⟨p', hp', _, _, hred, hind⟩ := bgp_some i
    rw [hp] at hp'
    cases hp'
    have hexp := exportBgpFromBgpRib_ok i
    simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hred : p.redistributionPolicy = some redistName := hred
      rw [hred, cfg_eq i, hi] at hpol
      simp only [Option.bind_some] at hpol
      rw [hi]
      exact of_triple (origin_keeps p pol hpol x hb (inBlock_dst hxin) hx.1 hprot)
        (by rw [← hi, ← cfg_eq i]; exact hy) y rfl
    · rw [hind] at hpol
      cases hpol

theorem origination_ok (i : Fin network.size) :
    ∀ p, network.routers[i].bgp = some p → ∀ name mech,
      (name, mech) ∈ bgpOrigination network.routers[i].config p →
      ∀ pol, name.bind network.routers[i].config.routingPolicies.find? = some pol →
      ∀ x, P network.routers[i].index x → InBlock blk x →
        FitsOptP blk (P network.routers[i].index) (Bgp.redistribute network.routers[i].config p pol mech x) :=
  fun p hp name mech hnm pol hpol x hx hxin y hy hyin =>
    (origination_ok' i p hp name mech hnm pol hpol x hx hxin y hy hyin).1

theorem blockRouter (i : Fin network.size) :
    BlockRouterP network blk P (fun _ _ _ => False) network.routers[i] := by
  obtain ⟨p, hbgp, hagg, -, -, -⟩ := bgp_some i
  have hbs := base_ok i
  simp only [baseB, Bool.and_eq_true] at hbs
  refine ⟨?_, statics_ok i, generated_ok i, ospfLocal_ok i, isisLocal1_ok i, isisLocal2_ok i,
    ?_, ?_, ?_⟩
  · intro y hy hin
    have := Array.all_eq_true'.mp hbs.1 y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
    rcases this with h | ⟨⟨⟨hi, hn⟩, hprot⟩, hg⟩
    · exact absurd hin (outside_of_outsideB h)
    · rw [index_eq, hi]
      exact ⟨hg, Or.inl ⟨hn, hprot⟩⟩
  · unfold OspfOwnP
    split
    · rename_i h _
      have := ospf_none i
      simp only [Fin.getElem_fin] at this h
      rw [this] at h
      cases h
    · trivial
  · unfold IsisOwnP
    split
    · rename_i h _
      have := isis_none i
      simp only [Fin.getElem_fin] at this h
      rw [this] at h
      cases h
    · trivial
  · refine ⟨announcements_ok i, ?_, origination_ok i, ?_, ?_, ?_, ?_⟩
    · intro p' hp'
      rw [hbgp] at hp'
      cases hp'
      exact hagg
    · intro ip s hs
      rw [externalPeers_nil i] at hs
      simp at hs
    · intro l hl k _
      exact (link_facts hl).1
    · intro l hl k _
      exact (link_facts hl).2.2.1
    · intro l hl k hk x hx hxin
      rw [index_eq]
      exact send_ok i hl hk x hx hxin


/-! ## Updates keep the invariant -/

/-- The invariant of router `i`. -/
def Inv (i : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (P i.val) x

theorem states_keeps {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP blk (P k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

/-- A router's update succeeds, and keeps the invariant. -/
theorem step_inv (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : x = #[]) (hY : ∀ w, Inv w (Y w)) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st ∧ Inv v st := by
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok v Y x (by simp [hx])
  refine ⟨st, hst, heq, ?_⟩
  have hk := step_blockP hst (blockRouter v) (states_keeps hY _) (by simp [hx])
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  rw [index_eq] at hk
  exact hk

end FatTree.Irregular.K4.VF
