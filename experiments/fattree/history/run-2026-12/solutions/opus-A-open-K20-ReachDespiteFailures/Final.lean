import experiments.fattree.runs.trial.Reach
import experiments.fattree.runs.trial.Checks

/-!
# The property, for a generic network with the computed facts
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem idx_of_bool {N : Network}
    (h : (List.range N.routers.size).all (fun i => (N.routers[i]?.map (·.index)) == some i) = true) :
    ∀ i : Fin N.size, N.routers[i].index = i.val := by
  intro i
  have := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  simpa [i.isLt] using this

theorem get?_fin {N : Network} (v : Fin N.size) : N.routers[v.val]? = some N.routers[v] := by
  simp [v.isLt]

/-- What `parentOk` gives. -/
theorem child_of_parentOk {N : Network} {U : Nat → Array Route} {j : Nat} (v : Fin N.size)
    (h : parentOk N U j v.val = true) :
    ∃ u : Fin N.size, ∃ l, rank N u.val < rank N v.val ∧
      (u.val = root ∨ (parent N j u.val).isSome = true) ∧
      planeOf N u.val v.val = j ∧ planeOf N v.val u.val = j ∧ ChildFacts N U v u l := by
  unfold parentOk at h
  rw [get?_fin v] at h
  split at h
  · rename_i u l r hpu hpl hr
    cases hr
    split at h
    · rename_i k hk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
        Bool.not_eq_true', bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hrk⟩, hpar⟩, hpl1⟩, hpl2⟩, hkb⟩, hap⟩, hhop⟩, hch⟩, -⟩ := h
      have hu : u < N.size := by
        rcases Array.getElem?_eq_some_iff.mp hk with ⟨hu, _⟩; exact hu
      have hk' : k = N.routers[u] := by
        rcases Array.getElem?_eq_some_iff.mp hk with ⟨_, hk⟩; exact hk.symm
      subst hk'
      refine ⟨⟨u, hu⟩, l, hrk, hpar, hpl1, hpl2, ?_, hs, hkb, hap, hhop, hch⟩
      unfold parentLink at hpl
      rw [hpu] at hpl
      simp only [Option.bind_some, get?_fin v, Option.bind_some] at hpl
      exact Array.mem_of_find?_eq_some hpl
    · cases h
  · cases h

theorem isEdge_host {N : Network} (v : Fin N.size) (h : IsEdge N v) :
    (host N v.val).startsWith "edge" = true := by
  unfold IsEdge tier hostOf at h
  unfold host
  rw [get?_fin v]
  simp only [Option.map_some, Option.getD_some]
  split at h
  · assumption
  · split at h <;> (try split at h) <;> simp at h

/-- With fewer than `m` elements, a list misses some number below `m`. -/
theorem exists_not_mem : ∀ (m : Nat) (L : List Nat), L.length < m → ∃ j < m, j ∉ L := by
  intro m
  induction m with
  | zero => intro L h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro L h
    by_cases hm : m ∈ L
    · obtain ⟨j, hj, hjL⟩ := ih (L.erase m) (by have := List.length_pos_of_mem hm; rw [List.length_erase_of_mem hm]; omega)
      refine ⟨j, by omega, fun hjm => hjL ?_⟩
      exact (List.mem_erase_of_ne (by omega)).mpr hjm
    · exact ⟨m, by omega, hm⟩

theorem planes_spec {N : Network}
    (h : (List.range N.size).all (fun a => (N.routers[a]?.map fun r =>
      r.bgpLinks.all fun l => planeOf N a l.sender < 10 && l.sender != a).getD true) = true)
    {a b : Fin N.size} (hl : Link N a b) : planeOf N a.val b.val < 10 ∧ a ≠ b := by
  obtain ⟨l, hl, hs⟩ := hl
  have := List.all_eq_true.mp h a.val (List.mem_range.mpr a.isLt)
  rw [get?_fin a] at this
  simp only [Option.map_some, Option.getD_some, Array.all_eq_true', Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  obtain ⟨h1, h2⟩ := this l hl
  rw [hs] at h1 h2
  exact ⟨h1, fun hab => h2 (by rw [hab])⟩

theorem not_mem_bothWays {N : Network} {F : List (Fin N.size × Fin N.size)} {u v : Fin N.size}
    (h : (u, v) ∈ bothWays N F) : (u, v) ∈ F ∨ (v, u) ∈ F := by
  unfold bothWays at h
  obtain ⟨⟨a, b⟩, hab, h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hab
  · exact Or.inr hab

theorem main_generic (N : Network) (U : Nat → Array Route)
    (hstep : N.stepCheck = true)
    (hidxB : (List.range N.routers.size).all (fun i => (N.routers[i]?.map (·.index)) == some i) = true)
    (hblock : N.routers.all (N.blockRouterCheck dstB U (fun _ _ => #[])) = true)
    (hwan : N.routers.all (fun r => r.externalPeers.all fun e => wanOk r.config e.2 FatTree.dst) = true)
    (hroot : root < N.size) (hrootB : rootB N U root = true)
    (hpar : (List.range 10).all (fun j => (List.range N.size).all fun v =>
      (parent N j v).isNone || parentOk N U j v) = true)
    (hcov : (List.range 10).all (fun j => (List.range N.size).all fun v =>
      !(host N v).startsWith "edge" || v == root || (parent N j v).isSome) = true)
    (hplanes : (List.range N.size).all (fun a => (N.routers[a]?.map fun r =>
      r.bgpLinks.all fun l => planeOf N a l.sender < 10 && l.sender != a).getD true) = true)
    (horig : (List.range N.size).all (fun i => (U i).all fun r => !dstB r.network || fromOriginB r) = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length ≤ 9) :
    N.system.EventuallyStableExcept (bothWays N F) (Open N) N.init
      (ReachOriginDespiteFailures.Requirement N) := by
  have hidx := idx_of_bool hidxB
  intro ψ hψ env henv
  -- A plane with no failed link.
  obtain ⟨j, hj, hjF⟩ := exists_not_mem 10 (F.map fun e => planeOf N e.1.val e.2.val)
    (by simp; omega)
  have hfresh : ∀ u v : Fin N.size, planeOf N u.val v.val = j → planeOf N v.val u.val = j →
      ψ.Fresh v u := by
    intro u v h1 h2
    apply hψ.2
    intro hm
    rcases not_mem_bothWays hm with h | h
    · exact hjF (List.mem_map.mpr ⟨_, h, h1⟩)
    · exact hjF (List.mem_map.mpr ⟨_, h, h2⟩)
  have hself : ∀ i : Fin N.size, ψ.Fresh i i := by
    intro i
    apply hψ.2
    intro hm
    rcases not_mem_bothWays hm with h | h
    · exact (planes_spec hplanes (hF _ h)).2 rfl
    · exact (planes_spec hplanes (hF _ h)).2 rfl
  let r0 : Fin N.size := ⟨root, hroot⟩
  have hparj : ∀ v : Fin N.size, (parent N j v.val).isSome = true → parentOk N U j v.val = true := by
    intro v hv
    have := List.all_eq_true.mp (List.all_eq_true.mp hpar j (List.mem_range.mpr hj)) v.val
      (List.mem_range.mpr v.isLt)
    simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at this
    rcases this with h | h
    · simp [h] at hv
    · exact h
  have hev := ev_good hstep hidx hblock hwan ψ hψ.1 hself env henv r0 hrootB (parent N j) (rank N)
    (by
      intro v hvr hv
      obtain ⟨u, l, hrk, hu, hp1, hp2, hf⟩ := child_of_parentOk v (hparj v hv)
      refine ⟨u, l, hrk, ?_, hfresh u v hp1 hp2, hf⟩
      rcases hu with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr h)
  have hedges : ∀ v ∈ List.finRange N.size, ∃ T, ∀ t, T ≤ t →
      (IsEdge N v → Good N v (N.system.run ψ env N.init t v)) := by
    intro v _
    by_cases he : IsEdge N v
    · have hc := List.all_eq_true.mp (List.all_eq_true.mp hcov j (List.mem_range.mpr hj)) v.val
        (List.mem_range.mpr v.isLt)
      have hh := isEdge_host v he
      simp only [hh, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hc
      obtain ⟨T, hT⟩ := hev v (by
        rcases hc with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr h)
      exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩
  obtain ⟨T, hT⟩ := eventually_list _ _ hedges
  have hkeep := keeps_always (U := U) hstep hidx hblock hwan ψ env henv
  refine ⟨T, fun t ht => ⟨fun i hi => ?_, fun i r hr => ?_⟩⟩
  · obtain ⟨r, hr, hrn, _⟩ := hT i (List.mem_finRange i) t ht hi
    exact ⟨r, hr, hrn⟩
  · obtain ⟨hr1, hr2⟩ := hr
    have hrU : r ∈ U i.val := fits_dst (Every.ofKeeps (hkeep t i)).2.2.1 hr1 hr2
    have := List.all_eq_true.mp horig i.val (List.mem_range.mpr i.isLt)
    exact fromOrigin_of (all_dst this hrU hr2)

end FatTree.Open.K20.Trial
