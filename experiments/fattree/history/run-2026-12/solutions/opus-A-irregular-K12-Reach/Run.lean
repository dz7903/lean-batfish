import experiments.fattree.runs.trial.Core

/-!
# Runs: every router eventually selects a route for the destination, forever

Under a fair schedule, by induction on the levels of a spanning tree rooted at the router
that originates the destination.
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

theorem run_succ {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)
    (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X t i := by
  rw [System.run]

/-- Once a router has updated at `t0`, a property that holds after each of its updates holds
from `t0` on. -/
theorem ev_of_active {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)
    (i : Fin n) (P : S.State → Prop) (t0 : Nat) (h0 : ψ.active t0 i = true)
    (hgood : ∀ s, t0 ≤ s → ψ.active s i = true → P (S.run ψ env X s i)) :
    ∀ t, t0 ≤ t → P (S.run ψ env X t i) := by
  have : ∀ d, P (S.run ψ env X (t0 + d) i) := by
    intro d
    induction d with
    | zero => exact hgood t0 (Nat.le_refl _) h0
    | succ d ih =>
      by_cases ha : ψ.active (t0 + d + 1) i = true
      · exact hgood _ (by omega) ha
      · rw [← Nat.add_assoc, run_succ, if_neg ha]; exact ih
  intro t ht
  have := this (t - t0)
  rwa [show t0 + (t - t0) = t by omega] at this

/-- Finitely many properties that each hold from some time on all hold from some time on. -/
theorem ev_all {n : Nat} (P : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, P i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ i hi => by cases hi⟩
    | cons a l ih =>
      obtain ⟨T1, h1⟩ := h a
      obtain ⟨T2, h2⟩ := ih
      refine ⟨max T1 T2, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h1 t (by omega)
      · exact h2 t (by omega) i hi
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

variable {N : Network} {U : Nat → Array Route}

section
variable (hF : Facts N U) (ψ : Schedule N.size) (hψ : ψ.Fair) (env : N.system.Env) (X : N.system.States)
  (henv : ∀ t i, Quiet N i (env t i)) (hX : ∀ k : Fin N.size, Inv U k (X k))
include hF henv hX

theorem inv_all : ∀ t (k : Fin N.size), Inv U k (N.system.run ψ env X t k) :=
  N.system.run_invariant_adm (Quiet N) (fun k x => Inv U k x) X
    hX
    (fun i Y x hx hY => by
      have hx : x = #[] := hx
      subst hx
      exact (update_inv hF i Y hY).1) ψ env henv

include hψ

/-- A router whose update gives `Sel` from good reads, and whose reads are eventually good,
eventually selects forever. -/
theorem sel_ev (i : Fin N.size) (Q : (Fin N.size → RouterState) → Prop)
    (hQ : ∀ Y, (∀ k : Fin N.size, Inv U k (Y k)) → Q Y → Sel (N.system.update i Y #[]))
    (T : Nat) (hT : ∀ s, T ≤ s → Q (fun k => N.system.run ψ env X (ψ.dataTime s i k) k)) :
    ∃ T', ∀ t, T' ≤ t → Sel (N.system.run ψ env X t i) := by
  obtain ⟨t0, ht0, ha0⟩ := hψ.1 i T
  refine ⟨t0, ev_of_active _ ψ env _ i Sel t0 ha0 fun s hs ha => ?_⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [run_succ, if_pos ha]
  have he : env (s' + 1) i = #[] := henv _ _
  rw [he]
  exact hQ _ (fun k => inv_all hF ψ env X henv hX _ k) (hT _ (by omega))

theorem res_ev (i : Fin N.size) :
    ∃ T, ∀ t, T ≤ t → Res N.routers[i] (N.system.run ψ env X t i) := by
  obtain ⟨t0, ht0, ha0⟩ := hψ.1 i 0
  refine ⟨t0, ev_of_active _ ψ env _ i _ t0 ha0 fun s hs ha => ?_⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [run_succ, if_pos ha]
  have he : env (s' + 1) i = #[] := henv _ _
  rw [he]
  exact (update_inv hF i _ (fun k => inv_all hF ψ env X henv hX _ k)).2

theorem root_ev (i : Fin N.size) (hroot : rootRouterOk U i N.routers[i] = true) :
    ∃ T, ∀ t, T ≤ t → Sel (N.system.run ψ env X t i) := by
  obtain ⟨T1, h1⟩ := res_ev hF ψ hψ env X henv hX i
  obtain ⟨T2, h2⟩ := hψ.2 i i T1
  exact sel_ev hF ψ hψ env X henv hX i (fun Y => Res N.routers[i] (Y i))
    (fun Y hY hQ => update_sel_root hF i hroot Y hY hQ) T2 (fun s hs => h1 _ (h2 s hs))

theorem child_ev (i : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks)
    (hok : linkOk N U N.routers[i] l = true) (j : Fin N.size) (hj : j.val = l.sender)
    (hj' : ∃ T, ∀ t, T ≤ t → Sel (N.system.run ψ env X t j)) :
    ∃ T, ∀ t, T ≤ t → Sel (N.system.run ψ env X t i) := by
  obtain ⟨T1, h1⟩ := res_ev hF ψ hψ env X henv hX i
  obtain ⟨T2, h2⟩ := hψ.2 i i T1
  obtain ⟨Tj, hTj⟩ := hj'
  obtain ⟨T3, h3⟩ := hψ.2 i j Tj
  exact sel_ev hF ψ hψ env X henv hX i (fun Y => Res N.routers[i] (Y i) ∧ Sel (Y j))
    (fun Y hY hQ => update_sel_child hF i hl hok j hj Y hY hQ.1 hQ.2) (max T2 T3)
    (fun s hs => ⟨h1 _ (h2 s (by omega)), hTj _ (h3 s (by omega))⟩)

/-- **Every router eventually selects a route for the destination, forever.** -/
theorem all_ev (L : Array Nat) (root : Nat) (htree : treeCheck N U L root = true)
    (hroot : N.routers.any (rootRouterOk U root) = true) (i : Fin N.size) :
    ∃ T, ∀ t, T ≤ t → Sel (N.system.run ψ env X t i) := by
  suffices ∀ m, ∀ i : Fin N.size, L.getD i.val 1000 = m →
      ∃ T, ∀ t, T ≤ t → Sel (N.system.run ψ env X t i) from this _ i rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro i hm
    have hidx := hF.idx i
    by_cases hr : i.val = root
    · -- The root.
      obtain ⟨r, hr', hrc⟩ := Array.any_eq_true'.mp hroot
      obtain ⟨m', hm', rfl⟩ := Array.mem_iff_getElem.mp hr'
      have hidx' := hF.idx ⟨m', hm'⟩
      have hrc' := hrc
      unfold rootRouterOk at hrc'
      simp only [Bool.and_eq_true, beq_iff_eq] at hrc'
      have hri : (⟨m', hm'⟩ : Fin N.size) = i := by
        apply Fin.ext
        show m' = i.val
        rw [hr, ← hrc'.1.1.1]
        exact hidx'.symm
      subst hri
      apply root_ev hF ψ hψ env X henv hX
      rw [show (root : Nat) = m' from hr.symm ▸ rfl] at hrc
      exact hrc
    · -- A router with a parent of a lower level.
      have ht := htree
      unfold treeCheck at ht
      rw [Array.all_eq_true'] at ht
      have hti := ht _ (Array.getElem_mem i.isLt)
      rw [show N.routers[i.val].index = i.val from hF.idx i] at hti
      simp only [Bool.or_eq_true, beq_iff_eq, hr, false_or] at hti
      obtain ⟨l, hl, hlc⟩ := Array.any_eq_true'.mp hti
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlc
      have hlt := ((rf_of (hF.router i)).links l hl).2.2
      exact child_ev hF ψ hψ env X henv hX i hl hlc.1 ⟨l.sender, hlt⟩ rfl
        (ih _ (hm ▸ hlc.2) ⟨l.sender, hlt⟩ rfl)

end

end FatTree.Irregular.K12.Sol
