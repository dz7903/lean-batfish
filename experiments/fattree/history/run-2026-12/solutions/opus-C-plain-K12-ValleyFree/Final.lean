import experiments.fattree.runs.trial.CB
import experiments.fattree.runs.trial.Parse

/-! # From the converged predicates to the requirement: edge routers select valley-free routes -/

namespace FatTree.Plain.K12.Proof

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open LeanBatfish LeanBatfish.Model

/-- The edge routers have the roles `e00`, `e0` and `ep` (a fact about the topology). -/
def edgeRolesOk : Bool :=
  (List.finRange network.size).all fun i =>
    FatTree.tier (FatTree.hostOf network i) != some 0 ||
      (role i.val == .e00 || role i.val == .e0 || role i.val == .ep)

theorem edgeRolesOk_ok : edgeRolesOk = true := by native_decide

theorem edge_role (i : Fin network.size) (hi : FatTree.IsEdge network i) :
    role i.val = .e00 ∨ role i.val = .e0 ∨ role i.val = .ep := by
  have h := List.all_eq_true.mp edgeRolesOk_ok i (List.mem_finRange i)
  have hi' : FatTree.tier (FatTree.hostOf network i) = some 0 := hi
  simp only [hi', bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem learned_of {ρ : Role} (hρ : ρ ≠ .e00) {r : Route} (h : Iface ρ r) :
    Learned (dist ρ) (shape ρ) r := by
  cases ρ <;> first | exact absurd rfl hρ | exact h

/-- **Valley-free**: a route an edge router selects, once it has converged. -/
theorem valley (i : Fin network.size) (hi : FatTree.IsEdge network i) {r : Route}
    (hI : Iface (role i.val) r) (hlen : len r ≤ dist (role i.val)) : FatTree.ValleyFree network i r := by
  have ht : FatTree.tier (FatTree.hostOf network i) = some 0 := hi
  rcases edge_role i hi with he | he | he
  · -- `edge0_0`: its own route, with an empty path.
    rw [he] at hI hlen
    have hp : r.asPath = #[] := by
      cases hb : r.bgp with
      | none => simp [Route.asPath, hb]
      | some a =>
        rcases (hI.2 a hb).2.2.2.2 with h | h
        · simp [Route.asPath, hb, (LeanBatfish.AsPath.render_eq_empty_iff _).mp h.1]
        · simp [len, hb, dist] at hlen; omega
    refine ⟨[0], ?_, [0], [], rfl, by simp, by simp⟩
    unfold FatTree.pathTiers
    rw [hp, ht]
    rfl
  · rw [he] at hI hlen
    obtain ⟨a, ha, -, -, -, -, -, -, -, -, h2, -, -, -, hre⟩ := learned_of (by decide) hI
    have hl : a.asPath.length = 2 := by simp [len, ha, dist] at hlen; simp [dist] at h2; omega
    obtain ⟨a1, a2, hpl, t1, t2⟩ := e0_path a.asPath hl (hre hl)
    refine ⟨[0, 1, 0], ?_, [0, 1], [0], rfl, by decide, by decide⟩
    unfold FatTree.pathTiers
    simp only [Route.asPath, ha, Option.map_some, Option.getD_some, hpl, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, AsSet.single, List.mapM_cons,
      List.mapM_nil, t1, t2, ht]
    rfl
  · rw [he] at hI hlen
    obtain ⟨a, ha, -, -, -, -, -, -, -, -, h2, -, -, -, hre⟩ := learned_of (by decide) hI
    have hl : a.asPath.length = 4 := by simp [len, ha, dist] at hlen; simp [dist] at h2; omega
    obtain ⟨a1, a2, a3, a4, hpl, t1, t2, t3, t4⟩ := ep_path a.asPath hl (hre hl)
    refine ⟨[0, 1, 2, 1, 0], ?_, [0, 1, 2], [1, 0], rfl, by decide, by decide⟩
    unfold FatTree.pathTiers
    simp only [Route.asPath, ha, Option.map_some, Option.getD_some, hpl, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, AsSet.single, List.mapM_cons,
      List.mapM_nil, t1, t2, t3, t4, ht]
    rfl

/-- **The requirement follows from the invariant and the converged predicates.** -/
theorem requirement (Y : Fin network.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (hD : ∀ v, DstQ v (Y v)) : FatTree.EdgeValleyFree.Requirement network Y := by
  refine ⟨fun i => ?_, fun i hi r hr => ?_⟩
  · obtain ⟨r, hr, hrn, -⟩ := (hD i).2.2
    exact ⟨r, hr, hrn⟩
  · obtain ⟨hrb, hrn⟩ := hr
    have hI : Iface (role i.val) r := (Every.ofKeepsP (hY i)).2.2.1 r hrb (inBlock_iff.mpr hrn)
    exact valley i hi hI ((hD i).2.1 r hrb hrn)

end FatTree.Plain.K12.Proof
