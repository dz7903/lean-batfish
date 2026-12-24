import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Orig

/-!
# The invariant: every update keeps each router's routes for the destination in its interface
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The interfaces, by router index. -/
def P (i : Nat) : Route → Prop := Iface (role i)

/-- What the WAN may announce: anything (the imports reject the destination's network). -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => True

theorem net_of_inBlock {x : Route} (h : InBlock blk x) : x.network = FatTree.dst := by
  simpa [InBlock, blk] using h

theorem role_eq_zero {v : Nat} (h : role v = 0) : v = 12 := by
  unfold role at h
  split at h
  · assumption
  · repeat (split at h <;> try cases h)

theorem isBgp_of_ifaceBgp {k : Nat} {x : Route} (h : IfaceBgp k x) : x.isBgpRoute = true := by
  unfold IfaceBgp at h
  split at h <;>
  · obtain ⟨a, ha, h⟩ := h
    have hg : x.generated = false := by simp_all
    simp [Route.isBgpRoute, ha, hg]

/-- The link specification of a session. -/
def specOf (v : Fin n) (l : BgpLink) : LinkSpec (Nat × Nat) :=
  { sender := l.sender, receiver := v.val, session := l.session, main := false,
    label := (role l.sender, role v.val) }

theorem mem_bgpLinkSpecs (v : Fin n) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main := false,
       label := (role l.sender, role v.val) } : LinkSpec (Nat × Nat)) ∈ bgpLinkSpecs :=
  List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
    List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩⟩

theorem mem_specOf (v : Fin n) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    specOf v l ∈ bgpLinkSpecs := mem_bgpLinkSpecs v hl

theorem mem_mainLinkSpecs (v : Fin n) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (h12 : l.sender = 12) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main := true,
       label := (role l.sender, role v.val) } : LinkSpec (Nat × Nat)) ∈ mainLinkSpecs := by
  refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨mem_bgpLinkSpecs v hl, by simp [h12]⟩, rfl⟩

/-- What a link carries fits the receiver's interface, with BGP attributes. -/
theorem send_fitsB (v : Fin n) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) (x : Route) (hx : P l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (IfaceBgp (role v.val)) k l.session.reverse network.routers[v].config l.session x := by
  have hlt := sender_lt v l hl
  have hkc : k.config = configAt snapshot l.sender := by
    have : network.routers[l.sender]? = some network.routers[l.sender] :=
      Array.getElem?_eq_getElem hlt
    rw [this] at hk
    cases hk
    exact config_eq ⟨l.sender, hlt⟩
  rw [config_eq v]
  have hnet : ∀ p, (some FatTree.dst : Option Prefix) = some p → x.network = p := by
    intro p hp; cases hp; exact net_of_inBlock hin
  rcases hx with ⟨h0, hb, hg⟩ | hx
  · -- The connected route of `edge0_0`.
    have h12 : l.sender = 12 := role_eq_zero h0
    refine sendFitsP_of_main hkc (triple_mono (triple_bgp_none hb) (fun _ h => h)) ?_
    intro _
    refine ⟨hg, ?_⟩
    have := mainVc _ (mem_mainLinkSpecs v hl h12) x hnet ⟨hb, hg⟩
    exact triple_mono this (fun _ h => h)
  · refine sendFitsP_of_main hkc ?_ ?_
    · have := keepVc _ (mem_bgpLinkSpecs v hl) x hnet hx
      exact triple_mono this (fun _ h => h)
    · intro hb; rw [isBgp_of_ifaceBgp hx] at hb; cases hb


theorem send_fits (v : Fin n) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) (x : Route) (hx : P l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (P v.val) k l.session.reverse network.routers[v].config l.session x :=
  (send_fitsB v hl hk x hx hin).mono fun _ h => Or.inr h

theorem proc12_eq : network.routers[i12].bgp = some proc12 := by native_decide

theorem proc12_redist : proc12.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    proc12.independentNetworkPolicy = none := by native_decide

/-- Redistribution at a router keeps its interface. -/
theorem origination_fits (v : Fin n) (p : BgpProcess) (hp : network.routers[v].bgp = some p)
    (name : Option String) (mech : OriginMechanism)
    (hnm : (name, mech) ∈ bgpOrigination network.routers[v].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol) (x : Route)
    (hx : P network.routers[v].index x) (hin : InBlock blk x) :
    FitsOptP blk (P network.routers[v].index)
      (Bgp.redistribute network.routers[v].config p pol mech x) := by
  rw [index_eq v] at hx ⊢
  rcases hx with ⟨h0, hb, hg⟩ | hx
  · have h12 : v.val = 12 := role_eq_zero h0
    have hv : v = i12 := Fin.ext h12
    subst hv
    rw [proc12_eq] at hp
    cases hp
    have hexp' := export_ok i12
    simp only [bgpOrigination, hexp', ↓reduceIte, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [proc12_redist.1] at hpol
      rw [config_eq] at hpol ⊢
      have ht := orig_keeps proc12 proc12_fields.1 proc12_fields.2 pol (by simpa [i12] using hpol)
        x (net_of_inBlock hin) hb
      intro y hy _
      exact Or.inr (of_triple ht hy y rfl)
    · rw [proc12_redist.2] at hpol
      cases hpol
  · intro y hy
    rw [redistribute_bgp (isBgp_of_ifaceBgp hx)] at hy
    cases hy


theorem external_fits (v : Fin n) (ip : Ip) (s : Bgp.Session)
    (hs : (ip, s) ∈ network.routers[v].externalPeers) (x : Route) (hin : InBlock blk x) :
    FitsOptP blk (P network.routers[v].index) (Bgp.importRoute network.routers[v].config s x) := by
  have hrej := Array.all_eq_true'.mp (ext_ok v) (ip, s) hs
  intro y hy
  exact absurd hy (import_none_of_rejects hrej (net_of_inBlock hin))

theorem blockRouter (v : Fin n) : BlockRouterP network blk P M network.routers[v] := by
  refine ⟨?_, statics_ok v, gen_ok v, ospfLocal_ok v, isis1_ok v, isis2_ok v, ?_, ?_,
    ⟨ann_ok v, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy hin
    have := Array.all_eq_true'.mp (base_ok v) y hy
    simp only [show blk y.network = true from hin, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
    obtain ⟨⟨h12, hb⟩, hg⟩ := this
    rw [index_eq v]
    exact Or.inl ⟨by simp [role, h12], hb, hg⟩
  · unfold OspfOwnP; rw [ospf_none]; trivial
  · unfold IsisOwnP; rw [isis_none]; trivial
  · intro p hp
    obtain ⟨q, hq, hagg⟩ := bgp_some v
    rw [hp] at hq; cases hq; exact hagg
  · exact origination_fits v
  · intro ip s hs x _ hin
    exact external_fits v ip s hs x hin
  · intro l hl k _
    have := Array.all_eq_true'.mp (links_ok v) l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1
  · intro l hl k _
    have := Array.all_eq_true'.mp (links_ok v) l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.2
  · intro l hl k hk x hx hin
    rw [index_eq v]
    exact send_fits v hl hk x hx hin

theorem states_eq (Y : Fin n → RouterState) (v : Fin n) : network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

/-- **The invariant**: an update keeps the router's interface. -/
theorem inv_update' (v : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hY : ∀ w, KeepsBlockP blk (Iface (role w.val)) (Y w)) :
    KeepsBlockP blk (Iface (role v.val)) (network.system.update v Y x) := by
  show KeepsBlockP blk (P v.val) (network.routers[v].update network.routers (network.states Y) x)
  unfold Router.update
  split
  · rename_i st hst
    have := step_blockP hst (blockRouter v) (by rw [index_eq v, states_eq]; exact hY v)
      (fun _ _ _ => trivial)
      (by intro l hl; rw [ospfLinks_empty] at hl; simp at hl)
      (by intro l hl; rw [isisLinks_empty] at hl; simp at hl)
      (by
        intro l hl
        have hlt := sender_lt v l hl
        have := hY ⟨l.sender, hlt⟩
        rw [show l.sender = (⟨l.sender, hlt⟩ : Fin n).val from rfl, states_eq]
        exact this)
    rwa [index_eq v] at this
  · rw [index_eq v, states_eq]
    exact hY v

end FatTree.Open.K4.Trial

namespace FatTree.Open.K4.Trial
open LeanBatfish LeanBatfish.Model

theorem states_eq' (Y : Fin n → RouterState) {k : Nat} (hk : k < n) {w : Fin n}
    (h : (⟨k, hk⟩ : Fin n) = w) : network.states Y k = Y w := by
  subst h; exact states_eq Y ⟨k, hk⟩

end FatTree.Open.K4.Trial
