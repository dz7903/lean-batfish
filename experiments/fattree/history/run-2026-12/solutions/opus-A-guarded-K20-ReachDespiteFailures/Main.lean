import experiments.fattree.runs.trial.FactsProof
import experiments.fattree.runs.trial.Run
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# The theorem, for any network that passes the checks
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree FatTree.Trial

theorem sameLink_trans {a b f : Nat × Nat} (ha : sameLink a f = true) (hb : sameLink b f = true) :
    sameLink a b = true := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨f1, f2⟩ := f
  simp only [sameLink, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha hb ⊢
  omega

/-- A failed link `f` hits path `P`. -/
def hits {n : Nat} (f : Fin n × Fin n) (P : List Nat) : Bool :=
  (hops P).any fun h => sameLink h (f.1.val, f.2.val)

theorem filter_hits_le {n : Nat} (f : Fin n × Fin n) :
    ∀ Ps : List (List Nat), pairwiseDisjoint Ps = true → (Ps.filter (hits f)).length ≤ 1 := by
  intro Ps
  induction Ps with
  | nil => intro _; simp
  | cons P Ps ih =>
    intro h
    simp only [pairwiseDisjoint, Bool.and_eq_true] at h
    obtain ⟨hall, hrest⟩ := h
    by_cases hP : hits f P = true
    · rw [List.filter_cons_of_pos hP]
      have : Ps.filter (hits f) = [] := by
        rw [List.filter_eq_nil_iff]
        intro Q hQ hQh
        have hd := List.all_eq_true.mp hall Q hQ
        obtain ⟨a, ha, hfa⟩ := List.any_eq_true.mp hP
        obtain ⟨b, hb, hfb⟩ := List.any_eq_true.mp hQh
        have := List.all_eq_true.mp (List.all_eq_true.mp hd a ha) b hb
        rw [sameLink_trans hfa hfb] at this
        cases this
      rw [this]; simp
    · rw [List.filter_cons_of_neg hP]
      exact ih hrest

theorem evf_list {n : Nat} (P : Fin n → Nat → Prop) (h : ∀ i, EvF (P i)) :
    ∀ l : List (Fin n), EvF fun t => ∀ i ∈ l, P i t := by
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

theorem main (N : Network) (h : allChecksN N = true) (F : List (Fin N.size × Fin N.size))
    (hF : ∀ l ∈ F, Link N l.1 l.2) (hlen : F.length < 10) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (ReachDespiteFailures.Requirement N) := by
  have FN := facts_of N h
  have hedges : chkEdges N = true := by
    simp only [allChecksN, Bool.and_eq_true] at h
    exact h.2
  intro ψ ⟨hlive, hfresh⟩ env henv
  -- A link of `bothWays F` is hit by an element of `F`.
  have hmemF : ∀ u v : Fin N.size, (u, v) ∈ bothWays N F →
      ∃ f ∈ F, sameLink (u.val, v.val) (f.1.val, f.2.val) = true := by
    intro u v huv
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at huv
    obtain ⟨⟨a, b⟩, hab, hm⟩ := huv
    refine ⟨(a, b), hab, ?_⟩
    rcases hm with hm | hm <;> simp only [Prod.mk.injEq] at hm <;> obtain ⟨rfl, rfl⟩ := hm <;>
      simp [sameLink]
  have hself : ∀ i : Fin N.size, ψ.Fresh i i := by
    intro i
    apply hfresh
    intro hi
    obtain ⟨f, hf, hs⟩ := hmemF i i hi
    obtain ⟨l, hl, hls⟩ := hF f hf
    have hne := FN.noSelf f.1.val f.1.isLt l hl
    simp only [sameLink, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    apply hne
    rw [hls]
    omega
  have he00 := good_e00 FN ψ env henv hlive (hself _)
  -- Every edge router is eventually always good.
  have hgood : ∀ i : Fin N.size, EvF fun t =>
      IsEdge N i → ∃ r, Selects (X ψ env t i) r := by
    intro i
    by_cases hedge : IsEdge N i
    case neg => exact ⟨0, fun _ _ h => absurd h hedge⟩
    have hok : edgeOK N i.val = true := by
      have := range_all hedges i.val i.isLt
      rw [getElem!_eq i.isLt] at this
      have hedge' : tier N.routers[i.val].config.hostname = some 0 := hedge
      simpa [hedge'] using this
    have hgi : EvF fun t => Good (X ψ env t i) := by
      unfold edgeOK at hok
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hok
      rcases hok with he | ⟨⟨hlen10, hall⟩, hdisj⟩
      · have : i = ⟨e00, FN.e00Lt⟩ := Fin.ext he
        subst this
        exact he00
      · have hlen10 : (pathsFor N i.val).length = 10 := by simpa using hlen10
        obtain ⟨P, hP, hfree⟩ := exists_free hits F (pathsFor N i.val)
          (fun f => filter_hits_le f _ hdisj) (by omega)
        have hpok := List.all_eq_true.mp hall P hP
        unfold pathOK at hpok
        simp only [Bool.and_eq_true, beq_iff_eq] at hpok
        obtain ⟨⟨hhead, hlast⟩, hhops⟩ := hpok
        obtain ⟨rest, rfl⟩ : ∃ rest, P = e00 :: rest := by
          cases P with
          | nil => cases hhead
          | cons a rest => simp at hhead; exact ⟨rest, by rw [hhead]⟩
        have := good_path FN ψ env henv hlive hself rest e00 ⟨FN.e00Lt, he00⟩ (by
          intro hp hpm
          refine ⟨by simpa using List.all_eq_true.mp hhops hp hpm, fun hk hi => ?_⟩
          apply hfresh
          intro hin
          obtain ⟨f, hf, hs⟩ := hmemF _ _ hin
          have hfP := hfree f hf
          have : hits f (e00 :: rest) = true := by
            apply List.any_eq_true.mpr
            refine ⟨hp, hpm, ?_⟩
            simp only [sameLink, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs ⊢
            omega
          rw [hfP] at this
          cases this)
        rw [List.getLast?_eq_getLast (by simp)] at hlast
        simp only [Option.some.injEq] at hlast
        rw [hlast] at this
        obtain ⟨_, hev⟩ := this
        exact hev
    obtain ⟨T, hT⟩ := hgi
    refine ⟨T, fun t ht _ => ?_⟩
    obtain ⟨y, hy, hyn, _⟩ := hT t ht
    exact ⟨y, hy, hyn⟩
  obtain ⟨T, hT⟩ := evf_list _ hgood (List.finRange N.size)
  exact ⟨T, fun t ht i hi => hT t ht i (List.mem_finRange i) hi⟩

end FatTree.Guarded.K20.Trial
