import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Count

/-!
# VF for the fat tree with 20 pods, policy `irregular`

* Safety: every router keeps the routes for the destination among `U` (`inv_update`), and the
  routes of `U` are valley-free (checked).
* Liveness: `edge0_0` originates the destination; every other edge router has 10 link-disjoint
  branches to it (through each aggregation index `j`), each of which carries the destination
  when none of its links fails; 9 failed links cannot cut all 10 (`classes_le`).
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Sol

theorem checks :
    N.stepCheck = true ∧ e00 < N.size ∧
    (∀ i (h : i < N.size), routerCheck N U e00 i = true) ∧ edgeCheck = true ∧
    edgeNames = true := by
  have h := allChecks_true
  simp only [allChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, fun i hi => ?_, h5, h6⟩
  simp only [List.all_eq_true, List.mem_range] at h4
  exact h4 i hi

theorem hsc : N.stepCheck = true := checks.1
theorem he00 : e00 < N.size := checks.2.1
theorem hrc (i : Fin N.size) : RC N U e00 i := rc_of N U (checks.2.2.1 i.val i.isLt)

def E00 : Fin N.size := ⟨e00, he00⟩

/-! ## Failed links -/

def dead (F : List (Nat × Nat)) (u v : Nat) : Prop := (u, v) ∈ F ∨ (v, u) ∈ F

def natF (F : List (Fin N.size × Fin N.size)) : List (Nat × Nat) := F.map fun l => (l.1.val, l.2.val)

theorem not_bothWays {F : List (Fin N.size × Fin N.size)} {u v : Fin N.size}
    (h : ¬ dead (natF F) u.val v.val) : (u, v) ∉ FatTree.bothWays N F := by
  intro hm
  apply h
  unfold FatTree.bothWays at hm
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain ⟨⟨a, b⟩, hab, h1 | h1⟩ := hm
  · simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    left; exact List.mem_map.mpr ⟨_, hab, rfl⟩
  · simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    right; exact List.mem_map.mpr ⟨_, hab, rfl⟩

theorem self_ok {F : List (Fin N.size × Fin N.size)} (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2)
    (i : Fin N.size) : (i, i) ∉ FatTree.bothWays N F := by
  intro hm
  unfold FatTree.bothWays at hm
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain ⟨⟨a, b⟩, hab, h1 | h1⟩ := hm
  all_goals
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨l, hl, hs⟩ := hF _ hab
    exact ((hrc i).links l hl).1 hs

/-! ## Branches -/

theorem branch_dead {p x j : Nat} (hc : branchCheck p x j = true) {F : List (Nat × Nat)}
    (hl : ∃ l ∈ branchLinks p x j, dead F l.1 l.2) : ∃ l ∈ F, owner p x l = some j := by
  obtain ⟨l, hl, hd⟩ := hl
  unfold branchCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  have ho := hc.2 l hl
  rcases hd with hd | hd
  · exact ⟨_, hd, ho.1⟩
  · exact ⟨_, hd, ho.2⟩

/-- The branch through `j` works for edge router `edge<p>_<x>`. -/
def Alive (F : List (Nat × Nat)) (p x j : Nat) : Prop :=
  ¬ dead F e00 (aggrIdx 0 j) ∧
  (if p = 0 then ¬ dead F (aggrIdx 0 j) (edgeIdx 0 x)
   else ¬ dead F (aggrIdx p j) (edgeIdx p x) ∧
     ∃ c ∈ coresOf p j, ¬ dead F (aggrIdx 0 j) c ∧ ¬ dead F c (aggrIdx p j))

theorem some_alive {p x : Nat} (hpx : (p, x) ∈ edges) {F : List (Nat × Nat)}
    (hF : F.length ≤ 9) : ∃ j < 10, Alive F p x j := by
  have hec := checks.2.2.2.1
  unfold edgeCheck at hec
  simp only [List.all_eq_true, List.mem_range] at hec
  have hb := hec (p, x) hpx
  apply Classical.byContradiction
  intro hno
  have : 10 ≤ F.length := classes_le (owner p x) 10 F fun j hj => by
    have hbc := hb j hj
    apply branch_dead hbc
    have hna : ¬ Alive F p x j := fun ha => hno ⟨j, hj, ha⟩
    unfold Alive at hna
    have hbc' := hbc
    unfold branchCheck at hbc'
    simp only [Bool.and_eq_true] at hbc'
    by_cases h0 : dead F e00 (aggrIdx 0 j)
    · refine ⟨(e00, aggrIdx 0 j), ?_, h0⟩
      unfold branchLinks; split <;> simp
    by_cases hp : p = 0
    · subst hp
      simp only [h0, not_false_eq_true, ite_true, true_and, Classical.not_not] at hna
      exact ⟨(aggrIdx 0 j, edgeIdx 0 x), by unfold branchLinks; simp, hna⟩
    · simp only [h0, not_false_eq_true, hp, ite_false, true_and, not_and, Classical.not_not] at hna
      have hpb : (p == 0) = false := by simpa using hp
      by_cases h1 : dead F (aggrIdx p j) (edgeIdx p x)
      · exact ⟨(aggrIdx p j, edgeIdx p x), by unfold branchLinks; simp [hpb], h1⟩
      · have hcs := hbc'.1.2
        simp only [hpb, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at hcs
        obtain ⟨⟨⟨_, _⟩, hne⟩, _⟩ := hcs
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
        have := fun h2 h3 => hna h1 ⟨c, hc, h2, h3⟩
        by_cases h2 : dead F (aggrIdx 0 j) c
        · refine ⟨(aggrIdx 0 j, c), ?_, h2⟩
          unfold branchLinks; simp only [hpb]; simp
          exact Or.inr (Or.inr ⟨c, hc, Or.inl rfl⟩)
        · refine ⟨(c, aggrIdx p j), ?_, Classical.byContradiction (this h2)⟩
          unfold branchLinks; simp only [hpb]; simp
          exact Or.inr (Or.inr ⟨c, hc, Or.inr rfl⟩)
  omega

/-! ## Runs -/

section Run

variable {F : List (Fin N.size × Fin N.size)} {ψ : Schedule N.size} {env : N.system.Env}

theorem inv_run (henv : ∀ t i, FatTree.Quiet N i (env t i)) :
    ∀ t k, Inv N U k (N.system.run ψ env N.init t k) :=
  N.system.run_invariant_adm (FatTree.Quiet N) (Inv N U) N.init (fun _ => keepsBlock_empty)
    (fun i Y x hx hY => by
      have hx : x = #[] := hx
      subst hx
      exact inv_update hsc (hrc i) Y hY) ψ env henv

theorem ev_base (hψ : ψ.FairExcept (FatTree.bothWays N F))
    (henv : ∀ t i, FatTree.Quiet N i (env t i)) (i : Fin N.size) :
    N.system.EvForever ψ env N.init i (Base (rt N i)) :=
  N.system.spread ψ _ hψ (FatTree.Quiet N) env henv N.init (Inv N U) (inv_run henv) i _ []
    (by simp)
    (fun Y x hx _ _ => by
      have hx : x = #[] := hx
      subst hx
      exact base_update hsc i Y) (by simp)

theorem ev_e00 (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2) (hψ : ψ.FairExcept (FatTree.bothWays N F))
    (henv : ∀ t i, FatTree.Quiet N i (env t i)) :
    N.system.EvForever ψ env N.init E00 (Act FatTree.dst (rt N E00)) :=
  N.system.spread ψ _ hψ (FatTree.Quiet N) env henv N.init (Inv N U) (inv_run henv) E00 _
    [(E00, Base (rt N E00))]
    (by
      intro d hd
      simp only [List.mem_singleton] at hd
      subst hd
      exact self_ok hF E00)
    (fun Y x hx hY hd => by
      have hx : x = #[] := hx
      subst hx
      exact act_e00 (e00 := E00) hsc (hrc E00) Y hY (hd _ (List.mem_singleton_self _)))
    (by
      intro d hd
      simp only [List.mem_singleton] at hd
      subst hd
      exact ev_base hψ henv E00)

theorem ev_step (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2) (hψ : ψ.FairExcept (FatTree.bothWays N F))
    (henv : ∀ t i, FatTree.Quiet N i (env t i)) (k i : Fin N.size)
    (hch : chainOK N U k.val i.val = true) (hne : i.val ≠ e00)
    (hlive : (k, i) ∉ FatTree.bothWays N F)
    (hk : N.system.EvForever ψ env N.init k (Act FatTree.dst (rt N k))) :
    N.system.EvForever ψ env N.init i (Act FatTree.dst (rt N i)) :=
  N.system.spread ψ _ hψ (FatTree.Quiet N) env henv N.init (Inv N U) (inv_run henv) i _
    [(i, Base (rt N i)), (k, Act FatTree.dst (rt N k))]
    (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact self_ok hF i
      · exact hlive)
    (fun Y x hx hY hd => by
      have hx : x = #[] := hx
      subst hx
      exact act_step hsc (hrc i) (hrc k) hne hch Y hY (hd (i, Base (rt N i)) (by simp)) (hd (k, Act FatTree.dst (rt N k)) (by simp)))
    (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact ev_base hψ henv i
      · exact hk)

theorem notE00_iff {i : Nat} (h : notE00 i = true) : i < N.size ∧ i ≠ e00 := by
  unfold notE00 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact h

theorem ev_edge (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2) (hk : F.length ≤ 9)
    (hψ : ψ.FairExcept (FatTree.bothWays N F)) (henv : ∀ t i, FatTree.Quiet N i (env t i))
    {p x : Nat} (hpx : (p, x) ∈ edges) (hi : edgeIdx p x < N.size) :
    N.system.EvForever ψ env N.init ⟨edgeIdx p x, hi⟩
      (Act FatTree.dst (rt N ⟨edgeIdx p x, hi⟩)) := by
  obtain ⟨j, hj, halive⟩ := some_alive hpx (F := natF F) (by rw [natF, List.length_map]; exact hk)
  have hec := checks.2.2.2.1
  unfold edgeCheck at hec
  simp only [List.all_eq_true, List.mem_range] at hec
  have hb := hec (p, x) hpx j hj
  unfold branchCheck at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨hch0, hn0⟩, hne⟩, hrest⟩, _⟩ := hb
  obtain ⟨ha0, hne0⟩ := notE00_iff hn0
  obtain ⟨_, hnee⟩ := notE00_iff hne
  have ev0 := ev_step hF hψ henv E00 ⟨aggrIdx 0 j, ha0⟩ hch0 hne0
    (not_bothWays halive.1) (ev_e00 hF hψ henv)
  unfold Alive at halive
  by_cases hp : p = 0
  · subst hp
    simp only [beq_self_eq_true, ite_true] at hrest
    simp only [ite_true] at halive
    exact ev_step hF hψ henv ⟨aggrIdx 0 j, ha0⟩ ⟨edgeIdx 0 x, hi⟩ hrest hnee
      (not_bothWays halive.2) ev0
  · have hpb : (p == 0) = false := by simpa using hp
    simp only [hpb, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hrest
    simp only [hp, ite_false] at halive
    obtain ⟨⟨⟨hche, hnp⟩, _⟩, hcs⟩ := hrest
    obtain ⟨hap, hnep⟩ := notE00_iff hnp
    obtain ⟨hl1, c, hc, hl2, hl3⟩ := halive.2
    simp only [List.all_eq_true, Bool.and_eq_true] at hcs
    obtain ⟨⟨hnc, hch1⟩, hch2⟩ := hcs c hc
    obtain ⟨hcl, hnec⟩ := notE00_iff hnc
    have ev1 := ev_step hF hψ henv ⟨aggrIdx 0 j, ha0⟩ ⟨c, hcl⟩ hch1 hnec (not_bothWays hl2) ev0
    have ev2 := ev_step hF hψ henv ⟨c, hcl⟩ ⟨aggrIdx p j, hap⟩ hch2 hnep (not_bothWays hl3) ev1
    exact ev_step hF hψ henv ⟨aggrIdx p j, hap⟩ ⟨edgeIdx p x, hi⟩ hche hnee
      (not_bothWays hl1) ev2

end Run

end FatTree.Irregular.K20.Sol

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Sol FatTree.Irregular.K20.Sol

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have hinv := inv_run (ψ := ψ) henv
  have hev : ∀ i : Fin N.size, FatTree.IsEdge N i →
      N.system.EvForever ψ env N.init i (Act FatTree.dst (rt N i)) := by
    intro i hi
    have hn := checks.2.2.2.2
    unfold edgeNames at hn
    simp only [List.all_eq_true, List.mem_range] at hn
    have := hn i.val i.isLt
    simp only [i.isLt, dite_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      List.any_eq_true] at this
    rcases this with (h | h) | ⟨⟨p, x⟩, hpx, heq⟩
    · exact absurd hi h
    · have : i = E00 := Fin.ext h
      subst this
      exact ev_e00 hF hψ henv
    · obtain ⟨iv, hiv⟩ := i
      simp only at heq
      subst heq
      exact ev_edge hF hk hψ henv hpx hiv
  obtain ⟨T, hT⟩ := System.common_bound (List.finRange N.size)
    (fun i t => FatTree.IsEdge N i → ∃ r, FatTree.Selects (N.system.run ψ env N.init t i) r)
    (fun i _ => by
      by_cases h : FatTree.IsEdge N i
      · obtain ⟨T, hT⟩ := hev i h
        exact ⟨T, fun t ht _ => by
          obtain ⟨b, hb, hbn, _⟩ := hT t ht
          exact ⟨b, hb, hbn⟩⟩
      · exact ⟨0, fun t _ h' => absurd h' h⟩)
  refine ⟨T, fun t ht => ⟨fun i hi => hT i (List.mem_finRange i) t ht hi, fun i r hr => ?_⟩⟩
  have hU : r ∈ U i := (hinv t i).1 r (by simp [hr.1]) (by simp [hr.2])
  exact vfB_sound N ((hrc i).vf r hU (by simp [hr.2]))

end FatTree.Irregular.K20
