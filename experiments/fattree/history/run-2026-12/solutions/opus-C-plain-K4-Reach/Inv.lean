import experiments.fattree.runs.trial.Links

/-!
# The invariant: every router keeps the destination's block in its interface
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- What `edge0_0` originates from its connected route: its own BGP route (the condition on
the redistribution, proved by the solver in `Origin.lean`). -/
def OriginVc : Prop :=
  ∀ p, network.routers[12]!.bgp = some p → ∀ name mech,
    (name, mech) ∈ bgpOrigination (configAt snapshot 12) p → ∀ pol,
    name.bind (configAt snapshot 12).routingPolicies.find? = some pol → ∀ x : Route,
    x.network = FatTree.dst → x.bgp = none → x.protocol = .connected → x.generated = false →
    Triple (Bgp.redistribute (configAt snapshot 12) p pol mech x) True
      (fun o => ∀ z, o = some z → OwnBgp z) (fun _ => True)

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem fin12 : (12 : Nat) < network.size := by rw [size_eq]; decide

theorem getElem_12 : network.routers[(⟨12, fin12⟩ : Fin network.size)] = network.routers[12]! :=
  (getElem!_routers ⟨12, fin12⟩).symm

/-- The menu of routes from outside: none. -/
def noMenu : Nat → Ip → Route → Prop := fun _ _ _ => False

section
variable (hvc : ∀ l ∈ table.links, table.Vc l) (horig : OriginVc)
include hvc horig

theorem blockRouter (i : Fin network.size) :
    BlockRouterP network blk (fun n r => Intf n r) noMenu network.routers[i] := by
  have hbase := of_allRouters chk_base i
  have higp := of_allRouters chk_igp i
  have hout := of_allRouters chk_outside i
  have hemp := of_allRouters chk_empty i
  have hbgpc := of_allRouters chk_bgp i
  have hlinks := of_allRouters chk_links i
  simp only [Bool.and_eq_true] at hout
  simp only [Bool.and_eq_true, Array.all_eq_true', Option.isNone_iff_eq_none,
    Array.isEmpty_iff] at hbase higp hemp hlinks
  have hidx := index_eq i
  refine ⟨?_, hout.1.1.1.1.1, hout.1.1.1.1.2, hout.1.1.1.2, hout.1.1.2, hout.1.2, ?_, ?_, ?_⟩
  · intro y hy hin
    rw [hidx]
    have h := hbase.2 y hy
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rcases h with h | ⟨⟨⟨h12, hb⟩, hp⟩, hg⟩
    · rw [InBlock, h] at hin; cases hin
    · rw [h12, intf_12]; exact Or.inl ⟨hb, hp, hg⟩
  · unfold OspfOwnP; rw [higp.1.1.1]; exact True.intro
  · unfold IsisOwnP; rw [higp.1.1.2]; exact True.intro
  · refine ⟨hout.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hp] at hbgpc
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hbgpc
      simp [hbgpc.1]
    · intro p hp name mech hnm pol hpol x hx hin y hy hyin
      show Intf _ y
      rw [hidx] at hx ⊢
      by_cases hxb : x.isBgpRoute = true
      · rw [redistribute_bgp hxb] at hy; cases hy
      by_cases h12 : i.val = 12
      · rw [h12, intf_12] at hx ⊢
        rcases hx with ⟨hb, hp', hg⟩ | hown
        · have hi : i = ⟨12, fin12⟩ := Fin.ext h12
          subst hi
          rw [cfg_eq] at hnm hpol hy
          rw [getElem_12] at hp
          exact Or.inr (of_triple (horig p hp name mech hnm pol hpol x (inBlock_iff.mp hin)
            hb hp' hg) hy y rfl)
        · exact absurd (ownBgp_isBgp hown) hxb
      · rw [intf_ne h12] at hx
        exact absurd (learned_isBgp hx) hxb
    · intro ip s hs
      rw [hemp.1.1.2] at hs; simp at hs
    · intro l hl k _
      simpa using (hlinks l hl).1.1.1.2
    · intro l hl k _
      rw [(hlinks l hl).1.2]; simp
    · intro l hl k hk x hx hin
      rw [hidx]
      exact send_fits hvc i hl hk (fun z h _ _ => h) hx hin


omit hvc horig in
theorem sender_lt (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    l.sender < network.size := by
  have h := of_allRouters chk_links i
  simp only [Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq] at h
  rw [size_eq]; exact (h l hl).1.1.1.1.1

/-- **Updates keep the invariant.** -/
theorem inv_update (i : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network i x) (hY : ∀ w : Fin network.size, KeepsBlockP blk (Intf w) (Y w)) :
    KeepsBlockP blk (Intf i) (network.system.update i Y x) := by
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok i Y #[] (by simp)
  rw [heq]
  have higp := of_allRouters chk_igp i
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at higp
  have h := step_blockP hst (blockRouter hvc horig i) (X := network.states Y)
    (by rw [index_eq, states_eq]; exact hY i) (by simp)
    (by rw [higp.1.2]; simp) (by rw [higp.2]; simp)
    (fun l hl => by
      have hs := sender_lt i hl
      have := states_eq Y ⟨l.sender, hs⟩
      simp only at this
      rw [this]; exact hY _)
  rwa [index_eq] at h

end

end FatTree.Plain.K4.Sol
