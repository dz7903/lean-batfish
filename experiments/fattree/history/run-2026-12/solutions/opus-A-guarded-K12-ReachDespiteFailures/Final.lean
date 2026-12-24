import experiments.fattree.runs.trial.Main

/-!
# The theorem

At most 5 links fail, so one of the 6 groups of links has none failed (`exists_not_mem`). In
that group every edge router is reached from `edge0_0` by certified sessions (`reach_ok`), and
by induction along them every router reached eventually always selects a route for the
destination (`ev_propagate` with `good_update_origin` and `good_update_link`).
-/

namespace FatTree.Guarded.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

attribute [local irreducible] FatTree.Guarded.K12.network

theorem reach_all {g : Nat} (hg : g < 6) (j : Fin N.size) (hj : IsEdge N j) :
    j.val ∈ reachL g 4 := by
  have h := reach_ok
  simp only [reachB, Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.contains_iff_mem] at h
  rcases h.2 g hg j (List.mem_finRange j) with h | h
  · exact absurd hj h
  · exact h

theorem main_thm (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have hI := inv_run ψ env henv
  have hBase : ∀ j, ∃ T, ∀ t, T ≤ t → BaseIn j (N.system.run ψ env N.init t j) := fun j =>
    ev_of_updates N.system (hψ.1 j) (BaseIn j) 0 fun s _ _ => by
      have : env (s + 1) j = #[] := henv (s + 1) j
      rw [this]; exact baseIn_update j _
  obtain ⟨g, hg, hgF⟩ := exists_not_mem 6 (F.map fun l => grp l.1.val l.2.val)
    (by simp; omega)
  have hmemF : ∀ u v : Fin N.size, (u, v) ∈ bothWays N F → (u, v) ∈ F ∨ (v, u) ∈ F := by
    intro u v h
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at h
    obtain ⟨⟨a, b⟩, hab, h⟩ := h
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl hab
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inr hab
  have hself : ∀ j : Fin N.size, ψ.Fresh j j := fun j => hψ.2 j j fun h => by
    have hjj : (j, j) ∈ F := (hmemF j j h).elim id id
    obtain ⟨l, hl, hs⟩ := hF _ hjj
    exact (sessions_at j).2 l hl |>.1 hs
  have hfresh : ∀ k j : Fin N.size, grp k.val j.val = g → grp j.val k.val = g → ψ.Fresh j k :=
    fun k j h1 h2 => hψ.2 k j fun h => by
      rcases hmemF k j h with h | h
      · exact hgF (List.mem_map.mpr ⟨_, h, h1⟩)
      · exact hgF (List.mem_map.mpr ⟨_, h, h2⟩)
  have hreach : ∀ f j (hj : j < N.size), j ∈ reachL g f →
      ∃ T, ∀ t, T ≤ t → Good (N.system.run ψ env N.init t ⟨j, hj⟩) := by
    intro f
    induction f with
    | zero =>
      intro j hj hmem
      simp only [reachL, List.mem_cons, List.mem_nil_iff, or_false] at hmem
      subst hmem
      refine ev_propagate N.system (hψ.1 _) Inv hI (fun _ x => BaseIn ⟨e00, hj⟩ x)
        [⟨e00, hj⟩] (by simp [hself]) (by simpa using hBase _) (Quiet N) henv Good
        fun Y x hadm hY hQ => ?_
      have hx : x = #[] := hadm
      subst hx
      exact good_update_origin _ rfl Y hY (hQ _ (by simp))
    | succ f ih =>
      intro j hj hmem
      simp only [reachL, List.mem_filter, List.mem_range, Bool.or_eq_true,
        List.contains_iff_mem, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at hmem
      rcases hmem.2 with h | ⟨l, hl, ⟨⟨⟨hR, hg1⟩, hg2⟩, hcert⟩⟩
      · exact ih j hj h
      · have hj' : N.routers.getD j default = N.routers[(⟨j, hj⟩ : Fin N.size)] :=
          routers_getD ⟨j, hj⟩
        rw [hj'] at hl
        obtain ⟨hne, hk, _⟩ := (sessions_at ⟨j, hj⟩).2 l hl
        let J : Fin N.size := ⟨j, hj⟩
        let K : Fin N.size := ⟨l.sender, hk⟩
        have hKJ : K ≠ J := fun h => hne (congrArg Fin.val h)
        refine ev_propagate N.system (hψ.1 J) Inv hI
          (fun m x => (m = J → BaseIn J x) ∧ (m = K → Good x)) [J, K] ?_ ?_ (Quiet N) henv Good
          fun Y x hadm hY hQ => ?_
        · intro m hm
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hm with rfl | rfl
          · exact hself _
          · exact hfresh K J hg1 hg2
        · intro m hm
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hm with rfl | rfl
          · obtain ⟨T, hT⟩ := hBase J
            exact ⟨T, fun t ht => ⟨fun _ => hT t ht, fun h => absurd h.symm hKJ⟩⟩
          · obtain ⟨T, hT⟩ := ih l.sender hk hR
            exact ⟨T, fun t ht => ⟨fun h => absurd h hKJ, fun _ => hT t ht⟩⟩
        · have hx : x = #[] := hadm
          subst hx
          exact good_update_link J Y hY ((hQ J (by simp)).1 rfl) hl hcert hk
            ((hQ K (by simp)).2 rfl)
  obtain ⟨T, hT⟩ := ev_fin (fun i t => IsEdge network i →
      ∃ r, Selects (N.system.run ψ env N.init t i) r) fun i => by
    by_cases he : IsEdge network i
    · obtain ⟨T, hT⟩ := hreach 4 i.val i.isLt (reach_all hg i he)
      refine ⟨T, fun t ht _ => ?_⟩
      obtain ⟨r, hr, hrn, _⟩ := hT t ht
      exact ⟨r, hr, hrn⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩
  exact ⟨T, fun t ht i hi => hT t ht i hi⟩

end FatTree.Guarded.K12.Sol
