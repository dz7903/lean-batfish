import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Generic

/-!
# One router's update

The invariant kept by every update (`Inv`), what every update leaves in the main RIB
(`StateOk`), and the two ways an update selects a route for the destination: from a neighbor
(`sel_update`) and, at `edge0_0`, by origination (`sel_origin`).
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

attribute [local irreducible] network

abbrev n : Nat := network.size

/-- A router selects a route for the destination. -/
abbrev Sel (x : RouterState) : Prop := ∃ r, FatTree.Selects x r

/-- The invariant of every router. -/
def Inv (i : Fin n) (x : RouterState) : Prop :=
  KeepsBlock blk (U i.val) x ∧ ∀ u ∈ x.bgpBest, IsBgpProto u

theorem inv_empty (i : Fin n) : Inv i {} := ⟨keepsBlock_empty, by simp⟩

theorem states_fin (Y : Fin n → RouterState) (i : Fin n) : network.states Y i.val = Y i := by
  unfold Network.states; rw [dif_pos i.isLt]

theorem states_inv {Y : Fin n → RouterState} (h : ∀ j, Inv j (Y j)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) ∧ ∀ u ∈ (network.states Y k).bgpBest, IsBgpProto u := by
  unfold Network.states
  split
  · rename_i hk; exact h ⟨k, hk⟩
  · exact ⟨keepsBlock_empty, by simp⟩

theorem index_eq (i : Fin n) : network.routers[i].index = i.val := by
  have := index_ok
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
  have h := this i.val i.isLt
  rw [Array.getElem?_eq_getElem i.isLt] at h
  simpa using h

theorem routerCheck_of (i : Fin n) : routerCheck network.routers[i] = true := by
  have := routers_ok
  rw [Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

theorem blockCheck_of (i : Fin n) :
    network.blockRouterCheck blk U (fun _ _ => #[]) network.routers[i] = true := by
  have := block_ok
  rw [Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

theorem update_eq (i : Fin n) (Y : Fin n → RouterState) :
    ∃ st, network.routers[i].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network stepCheck_ok i Y #[] (by simp)

theorem old_eq (i : Fin n) (Y : Fin n → RouterState) :
    network.states Y network.routers[i].index = Y i := by
  rw [index_eq]; exact states_fin Y i

/-- The BGP RIB of an update is the selection among its candidates. -/
theorem bgp_sel {i : Fin n} {Y : Fin n → RouterState} {st : RouterState}
    (hst : network.routers[i].step network.routers (network.states Y) #[] = .ok st)
    {p : BgpProcess} (hp : network.routers[i].bgp = some p) :
    ∃ cands, network.routers[i].bgpCandidates network.routers p (network.states Y) (Y i)
      (Rib.ofRoutes (Y i).main) #[] = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [old_eq] at hbgp
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨cands, hc, by rw [← heq]⟩

theorem update_inv (i : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : FatTree.Quiet network i x) (h : ∀ j, Inv j (Y j)) : Inv i (network.system.update i Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  refine ⟨?_, ?_⟩
  · have := step_block (block := blk) (U := U) (menu := fun _ _ => #[]) hst (blockCheck_of i)
      (states_inv h _).1 (by simp) (fun l _ => (states_inv h _).1) (fun l _ => (states_inv h _).1)
      (fun l _ => (states_inv h _).1)
    rwa [index_eq] at this
  · intro u hu
    cases hp : network.routers[i].bgp with
    | none =>
      obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
      unfold Router.bgpStep at hbgp
      simp only [hp, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hbgp
      rw [← hbgp.2] at hu; simp at hu
    | some p =>
      obtain ⟨cands, hc, hb⟩ := bgp_sel hst hp
      rw [hb] at hu
      have hr := routerCheck_of i
      simp only [routerCheck, hp, Bool.and_eq_true, Array.isEmpty_iff] at hr
      exact bgpCandidates_proto hc hr.1.1 hr.1.2 u (mem_selectBgp (Or.inr hu))

/-- What every update leaves in the main RIB. -/
def StateOk (i : Fin n) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ network.routers[i].base, c.admin = 0 → c.metric = 0 →
    c.nonRouting = false → c ∈ x.main

theorem update_stateOk (i : Fin n) (Y : Fin n → RouterState) :
    StateOk i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun c hc ha hm hnr => ?_⟩
  rw [hmain]
  refine mem_mainRib_zero ?_ hnr ha hm
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))

theorem resolved_of {i : Fin n} {x : RouterState} (hx : StateOk i x) {z : Route}
    (hz : resolvesB network.routers[i] z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  obtain ⟨rs, hrs, hbase⟩ := hx
  unfold resolvesB at hz
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hz
    obtain ⟨c, hc, ⟨⟨⟨⟨hnet, ha⟩, hm⟩, hnr⟩, hnf⟩⟩ := hz
    have hcm := hbase c hc ha hm hnr
    rw [hrs] at hcm ⊢
    rw [resolvable_mainRib hcm hnf c.network.len.isLt hnet]
    simp
  · rfl

end FatTree.Irregular.K12.Proof
