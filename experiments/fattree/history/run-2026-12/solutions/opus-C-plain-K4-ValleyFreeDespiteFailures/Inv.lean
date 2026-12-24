import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.VcInv
import experiments.fattree.runs.trial.VcOrigin

/-!
# The invariant: every router keeps the destination within its interface

`inv_update`: an update keeps `KeepsBlockP blk (P v)`, by `step_blockP`, whose conditions on
the links are the solver's (`inv_vc`, `orig_fits`) and the others computation on the
configurations (`Facts`).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

theorem P_of_ne {v : Nat} (h : v ≠ 12) : P v = Learned v := by
  funext r; unfold P; split
  · exact absurd rfl h
  · rfl

theorem net_of_inBlock {x : Route} (h : InBlock blk x) : x.network = FatTree.dst := by
  simpa [InBlock, blk] using h

theorem learned_isBgp {v : Nat} {x : Route} (h : Learned v x) : x.isBgpRoute = true := by
  obtain ⟨a, ha, -, -, hg, -⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem mem_bgpLinkSpecs {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    (l.sender, i.val, l.session) ∈ bgpLinkSpecs := by
  unfold bgpLinkSpecs
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨network.routers[i], Array.mem_toList_iff.mpr (Array.getElem_mem _), l,
    Array.mem_toList_iff.mpr hl, ?_⟩
  rw [idx_eq i]

/-- What a neighbor sends of a route of its interface, imported, is in the receiver's interface
and was received from the neighbor. -/
theorem send_fits {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) (x : Route) (hx : P l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (fun z => P i.val z ∧ RecvFrom l.session.remoteIp z) k l.session.reverse
      network.routers[i].config l.session x := by
  have hn := net_of_inBlock hin
  rw [config_eq i]
  refine sendFitsP_of_main (config_eq' hk) ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      exact triple_mono (inv_vc _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, mem_bgpLinkSpecs hl, rfl⟩))
        x (fun p hp => by cases hp; exact hn) ⟨hx, by simp [hb]⟩) (fun o h z hz => ⟨(h z hz).1, (h z hz).2.1⟩)
  · intro hbgp
    by_cases h12 : l.sender = 12
    · have hx' : Origin x := by rw [h12] at hx; exact hx
      obtain ⟨-, -, hg, hb⟩ := hx'
      have hbn : x.bgp = none := by
        rcases hb with hb | ⟨a, ha, -⟩
        · exact hb
        · simp [Route.isBgpRoute, ha, hg] at hbgp
      refine ⟨hg, ?_⟩
      have hmem : LinkSpec.mk l.sender i.val l.session true (l.sender, i.val, true) ∈ invTable.links := by
        refine List.mem_append_right _ (List.mem_map.mpr ⟨(l.sender, i.val, l.session), ?_, rfl⟩)
        exact List.mem_filter.mpr ⟨mem_bgpLinkSpecs hl, by simp [h12]⟩
      exact triple_mono (inv_vc _ hmem x (fun p hp => by cases hp; exact hn) ⟨hx, by simp [hbn]⟩)
        (fun o h z hz => ⟨(h z hz).1, (h z hz).2.1⟩)
    · rw [P_of_ne h12] at hx
      rw [learned_isBgp hx] at hbgp; cases hbgp

/-- The base routes are in the interfaces: outside the block, or at `edge0_0` its connected
route, which has no BGP attributes. -/
theorem base_fits (i : Fin network.size) :
    ∀ y ∈ network.routers[i].base, FitsP blk (P network.routers[i].index) y := by
  intro y hy hin
  have hb := base_checks i
  rw [idx_eq i]
  split at hb
  · rename_i h12
    have := (Array.all_eq_true'.mp hb) y hy
    simp only [outsideB, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      Option.isNone_iff_eq_none] at this
    rcases this with h | ⟨hbn, hg⟩
    · rw [hin] at h; cases h
    · rw [h12]
      have hp : y.asPath = #[] := by simp [Route.asPath, hbn]
      refine ⟨by rw [hp]; rfl, ?_, by simpa using hg, Or.inl hbn⟩
      simp [NoFar, farAs, NoAs, hp, Bgp.AsPath.containsAs]
  · have := (Array.all_eq_true'.mp hb) y hy
    simp only [outsideB, Bool.not_eq_true'] at this
    rw [hin] at this; cases this

theorem fitsOptP_none {Q : Route → Prop} {e : EvalM (Option Route)} (h : e = .ok none) :
    FitsOptP blk Q e := by
  intro y hy; rw [h] at hy; cases hy

/-- Origination keeps the interfaces: only `edge0_0` originates the destination. -/
theorem origination_ok (i : Fin network.size) : ∀ p, network.routers[i].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination network.routers[i].config p →
    ∀ pol, name.bind network.routers[i].config.routingPolicies.find? = some pol →
    ∀ x, P network.routers[i].index x → InBlock blk x →
      FitsOptP blk (P network.routers[i].index) (Bgp.redistribute network.routers[i].config p pol mech x) := by
  intro p hp name mech hmem pol hpol x hx hin
  rw [idx_eq i] at hx ⊢
  by_cases hxb : x.isBgpRoute = true
  · exact fitsOptP_none (redistribute_bgp hxb)
  by_cases h12 : i.val = 12
  · rw [h12] at hx ⊢
    obtain ⟨-, -, hg, hb⟩ := hx
    have hbn : x.bgp = none := by
      rcases hb with hb | ⟨a, ha, -⟩
      · exact hb
      · simp [Route.isBgpRoute, ha, hg] at hxb
    obtain ⟨h2, h3, h4⟩ := proc12_facts
    rw [bgp12 i h12] at hp
    cases hp
    simp only [bgpOrigination, (proc_checks i).2.2.2.2.2.2, ite_true, h2, h3, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rw [config_eq i, h12] at hpol ⊢
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Option.bind_some, h4, Option.some.injEq] at hpol
      subst hpol
      intro z hz _
      exact (of_triple (orig_fits x (net_of_inBlock hin) hbn) hz z rfl).1
    · simp at hpol
  · rw [P_of_ne h12] at hx
    exact absurd (learned_isBgp hx) hxb

/-- The conditions of `step_blockP` on each router. Nothing comes from outside (`False`). -/
theorem blockRouter (i : Fin network.size) :
    BlockRouterP network blk P (fun _ _ _ => False) network.routers[i] where
  base := base_fits i
  statics := (outside_checks i).1
  generated := (outside_checks i).2.1
  ospfLocal := (outside_checks i).2.2.1
  isisLocal1 := (outside_checks i).2.2.2.1
  isisLocal2 := (outside_checks i).2.2.2.2
  ospfOwn := by
    have h := (proc_checks i).1; simp only [Fin.getElem_fin] at h ⊢; unfold OspfOwnP; simp [h]
  isisOwn := by
    have h := (proc_checks i).2.1; simp only [Fin.getElem_fin] at h ⊢; unfold IsisOwnP; simp [h]
  bgp := {
    announcements := by
      have h := (proc_checks i).2.2.2.2.1; simp only [Fin.getElem_fin] at h ⊢; simp [h]
    aggregates := by
      intro p hp
      obtain ⟨q, hq, hagg, -⟩ := bgp_checks i
      rw [hq] at hp; cases hp; simp [hagg]
    origination := origination_ok i
    external := fun _ _ _ _ hx => hx.elim
    addPaths := fun l hl _ _ => (link_checks i l hl).2.2.1
    generated := fun l hl _ _ => (link_checks i l hl).2.2.2
    send := fun l hl k hk x hx hin => by
      rw [idx_eq i]
      exact (send_fits hl hk x hx hin).mono (fun z h => h.1) }

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (P v.val) x

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP blk (P k) (network.states Y k) := by
  unfold Network.states; split
  · exact hY _
  · exact keepsBlockP_empty

theorem update_eq (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st := by
  have hx' : x = #[] := hx
  exact update_ok network stepCheck_ok v Y x (by simp [hx'])

theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  have hx' : x = #[] := hx
  obtain ⟨st, hst, heq⟩ := update_eq v Y x hx
  rw [heq]
  have := step_blockP hst (blockRouter v) (by rw [idx_eq v]; exact states_inv hY _)
    (by simp [hx']) (fun l _ => states_inv hY _) (fun l _ => states_inv hY _)
    (fun l _ => states_inv hY _)
  rw [idx_eq v] at this
  exact this

end FatTree.Plain.K4.Sol
