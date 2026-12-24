import experiments.fattree.runs.trial.Run
import experiments.fattree.runs.trial.Chains

namespace FatTree.Plain.K20.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

set_option linter.unusedSimpArgs false

/-- Routers that a chain of working links, one hop further from `edge0_0` at each step, joins
to `edge0_0`. -/
inductive Reach (Fb : List (Fin N.size × Fin N.size)) : Nat → Prop
  | base : Reach Fb e00
  | step {k j : Nat} (l : BgpLink) : Reach Fb k → j < 500 → j ≠ e00 → l ∈ (rtr j).bgpLinks →
      l.sender = k → dist j = dist k + 1 →
      (∀ (hk : k < N.size) (hj : j < N.size), ((⟨k, hk⟩, ⟨j, hj⟩) : Fin N.size × Fin N.size) ∉ Fb) →
      Reach Fb j

theorem ev_of_reach {Fb : List (Fin N.size × Fin N.size)} (ψ : Schedule N.size) (env : S.Env)
    (hfair : ψ.FairExcept Fb) (hself : ∀ j : Fin N.size, (j, j) ∉ Fb)
    (henv : ∀ t i, env t i = #[]) {j : Nat} (hr : Reach Fb j) :
    ∀ hj : j < N.size, ∃ T, ∀ t, T ≤ t → Tight j (S.run ψ env N.init t ⟨j, hj⟩) := by
  induction hr with
  | base =>
    intro hj
    exact ev_tight_e00 ψ env henv ⟨e00, hj⟩ rfl (hfair.1 _) (hfair.2 _ _ (hself _))
  | step l _ hj500 hjne hl hlk hd hnot ih =>
    rename_i k j' _
    intro hj
    subst hlk
    have hks : l.sender < N.size := by rw [size_N]; exact ((routerFacts hj500).links l hl).lt
    exact ev_tight_step ψ env henv ⟨j', hj⟩ hjne (hfair.1 _) (hfair.2 _ _ (hself _)) hl hks hd
      (hfair.2 _ _ (hnot hks hj)) (ih hks)

/-- Pigeonhole: a list containing `0, ..., n - 1` has at least `n` elements. -/
theorem le_length_of_range : ∀ (n : Nat) (L : List Nat), (∀ i < n, i ∈ L) → n ≤ L.length := by
  intro n
  induction n with
  | zero => intro L _; exact Nat.zero_le _
  | succ n ih =>
    intro L h
    have hn : n ∈ L := h n (Nat.lt_succ_self n)
    have := ih (L.erase n) (fun i hi => (List.mem_erase_of_ne (by omega)).mpr (h i (by omega)))
    rw [List.length_erase_of_mem hn] at this
    have : 0 < L.length := List.length_pos_of_mem hn
    omega

theorem free_group (p x : Nat) (F : List (Fin N.size × Fin N.size)) (hk : F.length ≤ 9) :
    ∃ i < 10, ∀ f ∈ F, grp p x f.1.val f.2.val ≠ some i := by
  let G := F.filterMap (fun f => grp p x f.1.val f.2.val)
  have hG : G.length ≤ 9 := Nat.le_trans (List.length_filterMap_le _ _) hk
  by_cases h : ∀ i < 10, i ∈ G
  · have := le_length_of_range 10 G h; omega
  · simp only [Classical.not_forall] at h
    obtain ⟨i, hi, hnot⟩ := h
    refine ⟨i, hi, fun f hf he => hnot ?_⟩
    exact List.mem_filterMap.mpr ⟨f, hf, he⟩

theorem mem_bothWays {F : List (Fin N.size × Fin N.size)} {u v : Fin N.size}
    (h : (u, v) ∈ bothWays N F) : (u, v) ∈ F ∨ (v, u) ∈ F := by
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨⟨a, b⟩, hab, h⟩ := h
  rcases h with h | h
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl hab
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inr hab

theorem hop_reach {F : List (Fin N.size × Fin N.size)} {p x i k j : Nat}
    (hfree : ∀ f ∈ F, grp p x f.1.val f.2.val ≠ some i) (h : hopB p x i k j = true)
    (hk : Reach (bothWays N F) k) : Reach (bothWays N F) j := by
  simp only [hopB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    and_assoc] at h
  obtain ⟨hl, hd, hne, hj, hk5, hg1, hg2⟩ := h
  obtain ⟨l, hl, hs⟩ := Array.any_eq_true'.mp hl
  refine Reach.step l hk hj hne hl (by simpa using hs) hd ?_
  intro hk' hj' hmem
  rcases mem_bothWays hmem with hm | hm
  · exact hfree _ hm hg1
  · exact hfree _ hm hg2

theorem reach_edge (F : List (Fin N.size × Fin N.size)) (hk : F.length ≤ 9) (j : Nat)
    (hj : j < 500) (he : tierN j = some 0) : Reach (bothWays N F) j := by
  have h := edges_ok j hj
  simp only [edgeB, he, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, hp⟩, hx⟩, hidx⟩ := h
  rcases hd : decode j with ⟨kind, p, x⟩
  rw [hd] at h0 hp hx hidx
  simp only at h0 hp hx
  subst h0
  obtain ⟨i, hi, hfree⟩ := free_group p x F hk
  have hc := chains_ok p hp x hx i hi
  unfold chainB at hc
  rw [hidx] at hc
  by_cases hp0 : p = 0
  · subst hp0
    simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hc
    rcases hc with hx0 | ⟨h1, h2⟩
    · subst hx0
      rw [← hidx, idx_e00]; exact Reach.base
    · exact hop_reach hfree h2 (hop_reach hfree h1 Reach.base)
  · simp only [hp0, ↓reduceIte, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    exact hop_reach hfree h4 (hop_reach hfree h3 (hop_reach hfree h2 (hop_reach hfree h1 Reach.base)))


theorem upThenDown_tiersOf (d : Nat × Nat × Nat) : UpThenDown (tiersOf d) := by
  unfold tiersOf
  split
  · exact ⟨[0], [], rfl, by decide, by decide⟩
  · exact ⟨[0, 1], [], rfl, by decide, by decide⟩
  · exact ⟨[0, 1, 2], [], rfl, by decide, by decide⟩
  · exact ⟨[0, 1], [0], rfl, by decide, by decide⟩
  · exact ⟨[0, 1, 2], [1], rfl, by decide, by decide⟩
  · exact ⟨[0, 1, 2], [1, 0], rfl, by decide, by decide⟩

theorem common_bound {P : Fin N.size → Nat → Prop}
    (h : ∀ j, ∃ T, ∀ t, T ≤ t → P j t) :
    ∀ L : List (Fin N.size), ∃ T, ∀ j ∈ L, ∀ t, T ≤ t → P j t := by
  intro L
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a as ih =>
    obtain ⟨T1, h1⟩ := h a
    obtain ⟨T2, h2⟩ := ih
    refine ⟨max T1 T2, fun j hj t ht => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h1 t (by omega)
    · exact h2 j hj t (by omega)

theorem main (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) := by
  intro ψ hfair env henv
  have henv' : ∀ t i, env t i = #[] := henv
  have hself : ∀ j : Fin N.size, (j, j) ∉ bothWays N F := by
    intro j hmem
    have hjj : (j, j) ∈ F := by rcases mem_bothWays hmem with h | h <;> exact h
    obtain ⟨bl, hbl, hs⟩ := hF _ hjj
    simp only at hbl hs
    rw [routers_fin_gen N j, ← rtr_def] at hbl
    exact ((routerFacts (size_N ▸ j.isLt)).links bl hbl).ne hs
  have hev : ∀ j : Fin N.size, ∃ T, ∀ t, T ≤ t →
      (IsEdge N j → Tight j.val (S.run ψ env N.init t j)) := by
    intro j
    by_cases hj : IsEdge N j
    · have he : tierN j.val = some 0 := by
        have : hostOf N j = host j.val := by rw [hostOf_eq N j]; simp only [host, rtr]
        unfold IsEdge at hj; rw [this] at hj; exact hj
      obtain ⟨T, hT⟩ := ev_of_reach ψ env hfair hself henv'
        (reach_edge F hk j.val (size_N ▸ j.isLt) he) j.isLt
      exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun _ _ h => absurd h hj⟩
  obtain ⟨T0, hT⟩ := common_bound hev (List.finRange N.size)
  refine ⟨T0, fun t ht i hi => ?_⟩
  have htight := hT i (List.mem_finRange i) t ht hi
  have hinv := inv_run ψ env henv' t i
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, hrd⟩ := htight.1
    exact ⟨r, hr, hrd⟩
  · intro r hsel
    obtain ⟨hr, hrd⟩ := hsel
    have hl := htight.2 r hr hrd
    have hg := hinv.2.1 r hr hrd
    have hpt := (hg.basic.tight hl).1
    exact ⟨T i.val, by rw [pathTiers_eq]; exact hpt, upThenDown_tiersOf _⟩

end FatTree.Plain.K20.Proof
