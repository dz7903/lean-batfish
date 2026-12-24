import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.runs.trial.Theory
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# The proof, from the checks
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Sol

theorem pairwise_of_pairwiseB : ∀ E : List (List (Nat × Nat)), pairwiseB E = true →
    E.Pairwise (fun A B => ∀ e ∈ A, ∀ e' ∈ B, e ≠ e' ∧ e ≠ e'.swap)
  | [], _ => List.Pairwise.nil
  | A :: rest, h => by
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true] at h
    refine List.pairwise_cons.mpr ⟨fun B hB e he e' he' => ?_, pairwise_of_pairwiseB rest h.2⟩
    have := h.1 B hB
    simp only [disjB, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact this e he e' he'

theorem lt_of_linkB {N : Network} {U : Nat → Array Route} {e0 a b : Nat}
    (h : linkB N U e0 a b = true) : b < N.size := by
  unfold linkB at h
  split at h
  · rename_i rb ra hb ha
    exact (Array.getElem?_eq_some_iff.mp hb).1
  · cases h

theorem lastD_cons_cons (a b : Nat) (rest : List Nat) : lastD (a :: b :: rest) = lastD (b :: rest) := by
  cases rest <;> simp [lastD]

theorem main (hall : allB = true) (he0 : e00 < network.size)
    (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  unfold allB at hall
  simp only [Bool.and_eq_true] at hall
  obtain ⟨⟨⟨⟨hc, hidx⟩, hblock⟩, horig⟩, hedges⟩ := hall
  intro ψ hψ env henv
  have henv' : ∀ t i, env t i = #[] := henv
  let S := network.system
  have hKB : ∀ t k, KB network U k (S.run ψ env network.init t k) :=
    S.run_invariant_adm (Quiet network) (fun k st => KB network U k st) network.init
      (fun _ => keepsBlock_empty)
      (fun i Y x hx hY => by
        have hx : x = #[] := hx
        subst hx
        exact kb_update hc hidx hblock i Y hY) ψ env henv
  have hlive := hψ.1
  have hfresh := hψ.2
  have hself : ∀ b, ψ.Fresh b b := by
    intro b
    refine hfresh b b fun hmem => ?_
    unfold bothWays at hmem
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    obtain ⟨⟨i, j⟩, hij, h⟩ := hmem
    have hl := hF _ hij
    rcases h with h | h <;>
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨l, hl, hs⟩ := hl
      exact (index_of hidx _).2 l hl hs
  have hbase : ∀ b, ∃ T, ∀ t, T ≤ t → BaseIn network b (S.run ψ env network.init t b) :=
    fun b => eventually_of_updates S ψ env network.init (hlive b) (BaseIn network b) 0
      (fun t _ _ => by rw [henv']; exact base_update hc b _)
  let e0F : Fin network.size := ⟨e00, he0⟩
  have hgood0 : ∃ T, ∀ t, T ≤ t → Good network e00 e0F (S.run ψ env network.init t e0F) :=
    propagate S ψ env network.init (hlive _) (hself _) (hself _) (KB network U) hKB
      (BaseIn network e0F) (BaseIn network e0F) (Good network e00 e0F) (hbase _) (hbase _)
      (fun Y t hY _ hB => by rw [henv']; exact origin hc hidx hblock horig he0 Y hY hB)
  let F' := F.map fun f => (f.1.val, f.2.val)
  have hnot : ∀ u v : Fin network.size, (∀ f ∈ F', (u.val, v.val) ≠ f ∧ (u.val, v.val) ≠ f.swap) →
      (u, v) ∉ bothWays network F := by
    intro u v h hmem
    unfold bothWays at hmem
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    obtain ⟨⟨i, j⟩, hij, hh⟩ := hmem
    have := h (i.val, j.val) (List.mem_map.mpr ⟨(i, j), hij, rfl⟩)
    rcases hh with hh | hh <;> simp only [Prod.mk.injEq] at hh <;> obtain ⟨rfl, rfl⟩ := hh <;>
      simp at this
  have hpath : ∀ (p : List Nat) (a : Fin network.size), chainB network U e00 (a.val :: p) = true →
      (∀ e ∈ edgesOf (a.val :: p), ∀ f ∈ F', e ≠ f ∧ e ≠ f.swap) →
      (∃ T, ∀ t, T ≤ t → Good network e00 a (S.run ψ env network.init t a)) →
      ∃ b : Fin network.size, b.val = lastD (a.val :: p) ∧
        ∃ T, ∀ t, T ≤ t → Good network e00 b (S.run ψ env network.init t b) := by
    intro p
    induction p with
    | nil => intro a _ _ hA; exact ⟨a, by simp [lastD], hA⟩
    | cons b rest ih =>
      intro a hch hun hA
      simp only [chainB, Bool.and_eq_true] at hch
      obtain ⟨⟨hlink, htarget⟩, hch⟩ := hch
      let bF : Fin network.size := ⟨b, lt_of_linkB hlink⟩
      have hfab : ψ.Fresh bF a := hfresh a bF (hnot a bF (hun (a.val, b) (by simp [edgesOf])))
      have hB := propagate S ψ env network.init (hlive bF) hfab (hself bF) (KB network U) hKB
        (Good network e00 a) (BaseIn network bF) (Good network e00 bF) hA (hbase bF)
        (fun Y t hY hA hB => by
          rw [henv']
          exact transfer (N := network) (U := U) (e0 := e00) (a := a) (b := bF) hc hidx hblock
            hlink htarget Y hY hA hB)
      obtain ⟨c, hc', hgc⟩ := ih bF hch (fun e he => hun e (List.mem_cons_of_mem _ he)) hB
      exact ⟨c, by rw [hc', lastD_cons_cons], hgc⟩
  have hedge : ∀ i : Fin network.size, ∃ T, ∀ t, T ≤ t →
      (IsEdge network i → ∃ r, Selects (S.run ψ env network.init t i) r) := by
    intro i
    have hsel : (∃ T, ∀ t, T ≤ t → Good network e00 i (S.run ψ env network.init t i)) →
        ∃ T, ∀ t, T ≤ t →
          (IsEdge network i → ∃ r, Selects (S.run ψ env network.init t i) r) := by
      rintro ⟨T, hT⟩
      refine ⟨T, fun t ht _ => ?_⟩
      obtain ⟨y, hy, hyn, _⟩ := hT t ht
      exact ⟨y, hy, hyn⟩
    by_cases hi0 : i.val = e00
    · have : i = e0F := Fin.ext hi0
      subst this
      exact hsel hgood0
    by_cases hie : IsEdge network i
    · unfold edgesB at hedges
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hedges
      have hisE : isEdgeB i.val = true := by
        unfold isEdgeB
        rw [Array.getElem?_eq_getElem i.isLt]
        have h1 : FatTree.tier (FatTree.hostOf network i) = some 0 := hie
        unfold FatTree.hostOf at h1
        simp only [Fin.getElem_fin] at h1
        dsimp only
        rw [h1]
        rfl
      rcases hedges i.val i.isLt with (h | h) | h
      · rw [hisE] at h; cases h
      · exact absurd h hi0
      unfold edgeOkB at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨hlen, hall⟩, hpw⟩ := h
      obtain ⟨A, hA, hAu⟩ := exists_untouched ((pathsFor i.val).map edgesOf) F'
        (pairwise_of_pairwiseB _ hpw) (by simp [F']; omega)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
      have hpok := hall p hp
      unfold pathOkB at hpok
      simp only [Bool.and_eq_true, beq_iff_eq] at hpok
      obtain ⟨⟨hhead, hlast⟩, hch⟩ := hpok
      cases p with
      | nil => simp at hhead
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        obtain ⟨b, hb, hgb⟩ := hpath rest e0F hch hAu hgood0
        have : b = i := Fin.ext (by rw [hb]; exact hlast)
        subst this
        exact hsel hgb
    · exact ⟨0, fun _ _ h => absurd h hie⟩
  obtain ⟨T, hT⟩ := uniform_bound hedge
  exact ⟨T, fun t ht i hi => hT t ht i hi⟩

end FatTree.Irregular.K20.Sol
