import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Run

/-!
# VF for the fat tree with 4 pods under `plain`

See `NOTES.md`. Every route for the destination a router can hold is among a computed list
(`Sol.U`), which gives an invariant (`Sol.inv_all`). By induction on the distance to `edge0_0`,
every router that keeps a shortest path over working links (`Sol.rob`, which includes every
edge router whatever link fails) eventually selects only routes of AS-path length at most its
distance (`Sol.G`); those of the edge routers are valley-free (`Sol.req_of`).
-/

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Plain.K4.Sol

namespace Sol

theorem noSelf : (List.finRange network.size).all
    (fun a => (R a).bgpLinks.all (·.sender != a.val)) = true := by native_decide

theorem states_eq (Y : Fin network.size → RouterState) (n : Nat) (hs : n < network.size) :
    network.states Y n = Y ⟨n, hs⟩ := by
  simp [Network.states, hs]

theorem dist12 : dist 12 = 0 := by native_decide

theorem not_link_self (a : Fin network.size) : ¬ Link network a a := by
  rintro ⟨l, hl, hs⟩
  have := List.all_eq_true.mp noSelf a (List.mem_finRange a)
  have := Array.all_eq_true_iff_forall_mem.mp this l hl
  simp [hs] at this

theorem rob_spec {F : List (Fin network.size × Fin network.size)} (h : robOk F = true)
    (i : Fin network.size) :
    (isEdgeB i = true → rob F i = true) ∧
    (rob F i = true → i.val = 12 ∨ ∃ l ∈ (R i).bgpLinks, rob F l.sender = true ∧
      dist l.sender + 1 = dist i ∧
      ∀ (hs : l.sender < network.size), ((⟨l.sender, hs⟩ : Fin network.size), i) ∉
        bothWays network F) := by
  have := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨fun he => ?_, fun hr => ?_⟩
  · rcases h1 with h1 | h1
    · rw [he] at h1; cases h1
    · exact h1
  · rcases h2 with (h2 | h2) | h2
    · rw [hr] at h2; cases h2
    · left; simpa using h2
    · right
      obtain ⟨l, hl, hc⟩ := Array.any_eq_true'.mp h2
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨hr', hd⟩, hn⟩ := hc
      refine ⟨l, hl, hr', hd, fun hs hmem => ?_⟩
      have : (bothWays network F).any (fun (u, v) => u.val == l.sender && v.val == i.val) = true :=
        List.any_eq_true.mpr ⟨_, hmem, by simp⟩
      rw [this] at hn; cases hn

theorem uniform {P : Fin network.size → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ i t, T ≤ t → P i t := by
  suffices ∀ l : List (Fin network.size), ∃ T, ∀ i ∈ l, ∀ t, T ≤ t → P i t by
    obtain ⟨T, hT⟩ := this (List.finRange network.size)
    exact ⟨T, fun i t ht => hT i (List.mem_finRange i) t ht⟩
  intro l
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a as ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨Ta, hTa⟩ := h a
    refine ⟨max T Ta, fun i hi t ht => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hTa t (by omega)
    · exact hT i hi t (by omega)

section
variable (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
  (ψ : Schedule network.size) (hψ : ψ.FairExcept (bothWays network F))
  (env : network.system.Env) (henv : ∀ t i, FatTree.Quiet network i (env t i))
include hF hψ henv

set_option linter.unusedSectionVars false in
theorem self_fresh (i : Fin network.size) : ψ.Fresh i i := by
  apply hψ.2 i i
  intro hmem
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  obtain ⟨⟨a, b⟩, hab, h⟩ := hmem
  have hl := hF _ hab
  rcases h with h | h <;>
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact not_link_self _ hl

theorem old_read (i : Fin network.size) :
    ∃ T, ∀ s, T ≤ s → OldOk i (run ψ env (ψ.dataTime s i i) i) := by
  obtain ⟨T, hT⟩ := eventually_from ψ env (Q := OldOk i) (T := 0)
    (fun t _ ha => by rw [run_active ψ env henv ha]; exact oldOk_update i _) (hψ.1 i)
  exact fresh_read ψ env (self_fresh F hF ψ hψ env henv i) hT

theorem live (hrob : robOk F = true) :
    ∀ n, ∀ i : Fin network.size, rob F i = true → dist i = n →
      ∃ T, ∀ t, T ≤ t → G (dist i) (run ψ env t i) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro i hr hn
    obtain ⟨T1, hT1⟩ := old_read F hF ψ hψ env henv i
    rcases (rob_spec hrob i).2 hr with h12 | ⟨l, hl, hrl, hd, hnot⟩
    · have hi : i = e00 := Fin.ext h12
      subst hi
      refine eventually_from ψ env (T := T1) (fun t ht ha => ?_) (hψ.1 _)
      rw [run_active ψ env henv ha]
      have : dist e00 = 0 := dist12
      rw [this]
      exact upd_origin _ (fun k => inv_all ψ env henv _ k) (hT1 (t + 1) (by omega))
    · have hs := (facts i).sender l hl
      let j : Fin network.size := ⟨l.sender, hs⟩
      obtain ⟨Tj, hTj⟩ := ih (dist j) (by rw [← hn, ← hd]; simp [j]) j hrl rfl
      obtain ⟨T2, hT2⟩ := fresh_read ψ env (hψ.2 j i (hnot hs)) hTj
      have hi12 : i.val ≠ 12 := by
        intro h
        have := (rob_spec hrob i).2 hr
        have hdi : dist i = 0 := by rw [h]; exact dist12
        omega
      refine eventually_from ψ env (T := max T1 T2) (fun t ht ha => ?_) (hψ.1 _)
      rw [run_active ψ env henv ha]
      refine upd_learn i hi12 l hl hd _ (fun k => inv_all ψ env henv _ k) (hT1 (t + 1) (by omega)) ?_
      have : network.states (fun k => run ψ env (ψ.dataTime (t + 1) i k) k) l.sender =
          run ψ env (ψ.dataTime (t + 1) i j) j := by
        exact states_eq _ _ hs
      rw [this]
      exact hT2 (t + 1) (by omega)

end

end Sol

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have hrob : robOk F = true := by
    match F, hk with
    | [], _ => exact rob_ok.1
    | [(a, b)], _ =>
      have := List.all_eq_true.mp rob_ok.2 a (List.mem_finRange a)
      exact List.all_eq_true.mp this b (List.mem_finRange b)
    | _ :: _ :: _, hk => simp at hk
  have hT : ∀ i : Fin network.size, ∃ T, ∀ t, T ≤ t → (IsEdge network i →
      (∃ r, Selects (run ψ env t i) r) ∧
        ∀ r, Selects (run ψ env t i) r → ValleyFree network i r) := by
    intro i
    by_cases he : isEdgeB i = true
    · obtain ⟨T, hT⟩ := live F hF ψ hψ env henv hrob (dist i) i ((rob_spec hrob i).1 he) rfl
      exact ⟨T, fun t ht hedge => req_of hedge (inv_all ψ env henv t i) (hT t ht)⟩
    · refine ⟨0, fun t _ hedge => absurd ?_ he⟩
      unfold isEdgeB; exact beq_iff_eq.mpr hedge
  obtain ⟨T, hT⟩ := uniform hT
  exact ⟨T, fun t ht i hi => hT i t ht hi⟩

end FatTree.Plain.K4
