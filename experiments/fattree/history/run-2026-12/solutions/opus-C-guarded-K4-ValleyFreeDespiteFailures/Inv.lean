import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.KeepLinks
import experiments.fattree.runs.trial.Orig

/-!
# The invariant: every router keeps the destination's block within its interface

`KeepsBlockP` with the interfaces `Pi`, kept by every update (`inv_update`) by `step_blockP`:
the conditions on each link are the solver's (`keepOk`), the origination at `edge0_0` too
(`orig_keep`), the rest is the configuration (`Facts`). With it, every route usable for
forwarding (`AllFwd`), kept by `step_fwd`.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.Do Std.WP

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlockP block (Pi v.val) X ∧ AllFwd X

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy
  simp [RouterState.routes] at hy

theorem inv_empty (v : Fin network.size) : Inv v {} := ⟨keepsBlockP_empty, allFwd_empty⟩

theorem states_eq (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states]

theorem router_get? (k : Nat) (hk : k < network.size) :
    network.routers[k]? = some network.routers[k] := by
  simp [Network.size] at hk
  simp [hk]

theorem fin_ext_val {v : Fin network.size} {k : Nat} (h : v.val = k) (hk : k < network.size) :
    v = ⟨k, hk⟩ := Fin.ext h

theorem role12 : role 12 = .e00 := by decide

theorem role_ne (k : Nat) (hk : k ≠ 12) : role k ≠ .e00 := by
  unfold role
  intro h
  repeat' split at h
  all_goals first | cases h | omega

/-- A route within an interface other than `edge0_0`'s is a BGP route. -/
theorem isBgp_of_P {ρ : Role} (hρ : ρ ≠ .e00) {x : Route} (h : P ρ x) : x.isBgpRoute = true := by
  cases ρ <;> simp only [P] at h <;> first | exact absurd rfl hρ | skip
  all_goals
    split at h
    · exact h.elim
    · rename_i a ha
      simp [Route.isBgpRoute, ha, h.1]

theorem spec_mem (v : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks) :
    { sender := l.sender, receiver := v.val, session := l.session,
      label := (role l.sender, role v.val, false) } ∈ linkSpecs := by
  unfold linkSpecs
  refine List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr v.isLt, List.mem_append_left _ ?_⟩
  refine List.mem_map.mpr ⟨l, ?_, rfl⟩
  rw [getElem!_pos network.routers v.val v.isLt]
  exact Array.mem_toList_iff.mpr hl

theorem spec_main_mem (v : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks)
    (h12 : l.sender = 12) :
    { sender := l.sender, receiver := v.val, session := l.session, main := true,
      label := (role l.sender, role v.val, true) } ∈ linkSpecs := by
  unfold linkSpecs
  refine List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr v.isLt, List.mem_append_right _ ?_⟩
  refine List.mem_filterMap.mpr ⟨l, ?_, by simp [h12]⟩
  rw [getElem!_pos network.routers v.val v.isLt]
  exact Array.mem_toList_iff.mpr hl

/-- What a neighbor sends of a route within its interface, imported, is within the receiver's
interface: the solver's conditions on the link. -/
theorem send_fits (v : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks)
    (x : Route) (hx : Pi l.sender x) (hxin : InBlock block x) :
    SendFitsP block (Pk (role v.val) false) network.routers[l.sender]! l.session.reverse
      network.routers[v].config l.session x := by
  have hlk := link_facts v l hl
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq] at hlk
  have hs : l.sender < network.size := hlk.1.1.1.1
  have hcu : network.routers[l.sender]!.config = configAt snapshot l.sender := by
    rw [getElem!_pos network.routers l.sender hs]
    exact cfg_eq ⟨l.sender, hs⟩
  rw [cfg_eq v]
  have hnet : x.network = FatTree.dst := by
    simpa [InBlock, block] using hxin
  have hvc := keepOk _ (spec_mem v l hl) x (fun p hp => by cases hp; exact hnet)
  have post : ∀ o, (∀ z, o = some z → Pk (role v.val) false z) →
      ∀ z, o = some z → Pk (role v.val) false z := fun o h => h
  by_cases h12 : l.sender = 12
  · -- From `edge0_0`: its BGP routes over the link, the others from its main RIB.
    have hρ : role l.sender = .e00 := by rw [h12]; rfl
    unfold Pi at hx
    rw [hρ] at hx
    rcases hb : x.bgp with _ | a
    · have hm := keepOk _ (spec_main_mem v l hl h12) x (fun p hp => by cases hp; exact hnet)
      simp only [keepTable, hρ] at hm
      have hxm : Pk .e00 true x := by simp only [Pk, hb]; simpa [P, hb] using hx
      refine sendFitsP_of_main hcu (triple_bgp_none hb) fun _ => ⟨?_, ?_⟩
      · have hx2 : x.generated = false ∧ x.protocol = .connected := by simpa [P, hb] using hx
        exact hx2.1
      · exact triple_mono (hm hxm) post
    · have hxk : Pk .e00 false x := by simp only [Pk, hb]; simpa [P, hb] using hx
      simp only [keepTable, hρ] at hvc
      refine sendFitsP_of_bgp hcu ?_ (triple_mono (hvc hxk) post)
      have := hxk
      simp only [Pk, hb] at this
      simp [Route.isBgpRoute, hb, this.1]
  · have hρ := role_ne _ h12
    have hxk : Pk (role l.sender) false x := by rw [Pk_eq_P _ _ _ hρ]; exact hx
    simp only [keepTable] at hvc
    exact sendFitsP_of_bgp hcu (isBgp_of_P hρ hx) (triple_mono (hvc hxk) post)

theorem fin12 (v : Fin network.size) (h : v.val = 12) : v = ⟨12, by rw [size_eq]; omega⟩ := Fin.ext h

/-- Redistribution at a router keeps its interface. -/
theorem origination_fits (v : Fin network.size) (p : BgpProcess) (hp : network.routers[v].bgp = some p)
    (name : Option String) (mech : OriginMechanism)
    (hnm : (name, mech) ∈ bgpOrigination network.routers[v].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol)
    (x : Route) (hx : Pi v.val x) (hxin : InBlock block x) :
    FitsOptP block (Pi v.val) (Bgp.redistribute network.routers[v].config p pol mech x) := by
  by_cases hbx : x.isBgpRoute = true
  · rw [redistribute_bgp hbx]
    intro y hy; cases hy
  · have h12 : v.val = 12 := Classical.byContradiction fun hne =>
      hbx (isBgp_of_P (role_ne _ hne) hx)
    obtain ⟨vv, hvv⟩ := v
    simp only at h12
    subst h12
    have hb12 := bgp12 ⟨12, hvv⟩ rfl
    rw [hp] at hb12
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb12
    obtain ⟨hrid, hc, hred, hind⟩ := hb12
    have hcfg := cfg_eq ⟨12, hvv⟩
    simp only [bgpOrigination, f_export ⟨12, _⟩, ↓reduceIte, hred, hind, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hcfg] at hpol ⊢
      simp only [Option.bind_some] at hpol
      have hnet : x.network = FatTree.dst := by simpa [InBlock, block] using hxin
      have hxm : Pk .e00 true x := by
        unfold Pi at hx
        rw [show role 12 = .e00 from rfl] at hx
        rcases hb : x.bgp with _ | a
        · simpa [Pk, P, hb] using hx
        · exfalso
          simp only [P, hb] at hx
          exact hbx (by simp [Route.isBgpRoute, hb, hx.1])
      exact fitsOptP_of_triple (triple_mono (orig_keep p hrid hc pol hpol x hnet hxm)
        fun o h z hz => Pk_false_P _ _ (h z hz))
    · simp at hpol

theorem blockRouterP (v : Fin network.size) :
    BlockRouterP network block Pi (fun _ _ _ => False) network.routers[v] := by
  rw [show network.routers[v] = network.routers[v] from rfl]
  have hidx := index_eq v
  have hospf := f_ospf v
  have hisis := f_isis v
  simp only [Option.isNone_iff_eq_none] at hospf hisis
  simp only [Fin.getElem_fin] at hospf hisis hidx ⊢
  refine ⟨?_, f_statics v, f_gen v, f_ospfLocal v, f_isisLocal1 v, f_isisLocal2 v, ?_, ?_, ?_⟩
  · intro y hy
    rw [hidx]
    by_cases h12 : v.val = 12
    · have hb := (base12 v h12).1
      rw [Array.all_eq_true'] at hb
      rcases Bool.or_eq_true_iff.mp (hb y hy) with ho | hc
      · exact fitsP_of_outside (outside_of_outsideB ho)
      · intro _
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', beq_iff_eq] at hc
        unfold Pi; rw [h12, role12]
        simp [P, hc.1.1, hc.1.2, hc.2]
    · have hb := base_outside v h12
      rw [Array.all_eq_true'] at hb
      exact fitsP_of_outside (outside_of_outsideB (hb y hy))
  · simp [OspfOwnP, hospf]
  · simp [IsisOwnP, hisis]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := f_ann v
      simp only [Fin.getElem_fin] at this
      simp [Array.size_eq_zero_iff.mp this]
    · intro p hp
      have := f_aggr v
      simp only [Fin.getElem_fin] at this
      rw [hp] at this
      simpa using this
    · intro p hp name mech hnm pol hpol x hx hxin
      rw [hidx] at hx ⊢
      exact origination_fits v p hp name mech hnm pol hpol x hx hxin
    · intro ip s hs
      have := f_ext v
      simp only [Fin.getElem_fin] at this
      rw [Array.size_eq_zero_iff.mp this] at hs
      simp at hs
    · intro l hl k hk
      have hlk := link_facts v l hl
      simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlk
      exact hlk.1.1.2
    · intro l hl k hk
      have hlk := link_facts v l hl
      simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlk
      exact hlk.1.2
    · intro l hl k hk x hx hxin
      have hlk := link_facts v l hl
      simp only [linkB, Bool.and_eq_true, decide_eq_true_eq] at hlk
      have hs : l.sender < network.size := hlk.1.1.1.1
      have hk' : k = network.routers[l.sender]! := by
        rw [getElem!_pos network.routers l.sender hs]
        rw [router_get? _ hs] at hk
        exact (Option.some.inj hk).symm
      subst hk'
      rw [hidx]
      exact (send_fits v l hl x hx hxin).mono fun z hz => Pk_false_P _ _ hz

/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : x = #[]) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  subst hx
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok v Y #[] (by simp)
  rw [heq]
  have hidx := index_eq v
  refine ⟨?_, ?_⟩
  · have hk := step_blockP hst (blockRouterP v) ?_ (by simp) ?_ ?_ ?_
    · rw [hidx] at hk; exact hk
    · rw [hidx, states_eq]; exact (hY v).1
    · intro l hl
      have := f_ospfLinks v
      rw [Array.size_eq_zero_iff.mp this] at hl; simp at hl
    · intro l hl
      have := f_isisLinks v
      rw [Array.size_eq_zero_iff.mp this] at hl; simp at hl
    · intro l hl
      have hlk := link_facts v l hl
      simp only [linkB, Bool.and_eq_true, decide_eq_true_eq] at hlk
      have hs : l.sender < network.size := hlk.1.1.1.1
      have := states_eq Y ⟨l.sender, hs⟩
      simp only at this
      rw [this]
      exact (hY ⟨l.sender, hs⟩).1
  · refine step_fwd hst (f_fwd v) (fun k => ?_) (by simp)
    unfold Network.states
    split
    · exact (hY _).2
    · exact allFwd_empty

end FatTree.Guarded.K4.Proof
