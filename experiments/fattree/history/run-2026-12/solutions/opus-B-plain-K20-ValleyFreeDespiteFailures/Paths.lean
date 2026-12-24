import experiments.fattree.runs.trial.Defs

/-!
# AS paths one hop longer

`PathOk` at a router follows from `PathOk` at a neighbor one hop closer to `edge0_0`, for the
path with the neighbor's AS prepended.
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model FatTree

theorem upThenDown_down {L : List Nat} {x y : Nat} (h : UpThenDown (L ++ [x])) (hy : y ≤ x) :
    UpThenDown (L ++ [x] ++ [y]) := by
  obtain ⟨u, d, he, hu, hd⟩ := h
  by_cases hdn : d = []
  · subst hdn
    simp only [List.append_nil] at he
    refine ⟨u, [y], by rw [he], hu, by simp⟩
  · refine ⟨u, d ++ [y], by rw [he, List.append_assoc], hu, ?_⟩
    rw [List.pairwise_append]
    refine ⟨hd, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    -- `x` is the last element of `d`
    obtain ⟨d', z, rfl⟩ := List.eq_nil_or_concat d |>.resolve_left hdn
    have hz : z = x := by
      have := congrArg List.getLast? he
      simp at this
      exact this.symm
    subst hz
    rw [List.concat_eq_append] at ha hd
    rcases List.mem_append.mp ha with ha | ha
    · have := (List.pairwise_append.mp hd).2.2 a ha z (by simp)
      omega
    · simp at ha; omega

theorem pairwise_snoc {L : List Nat} {x y : Nat} (h : (L ++ [x]).Pairwise (· ≤ ·)) (hy : x ≤ y) :
    (L ++ [x] ++ [y]).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨h, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  rcases List.mem_append.mp ha with ha | ha
  · have := (List.pairwise_append.mp h).2.2 a ha x (by simp)
    omega
  · simp at ha; omega

theorem upThenDown_of_pairwise {L : List Nat} (h : L.Pairwise (· ≤ ·)) : UpThenDown L :=
  ⟨L, [], by simp, h, by simp⟩

theorem upThenDown_up {L : List Nat} {x y : Nat} (h : (L ++ [x]).Pairwise (· ≤ ·)) :
    UpThenDown (L ++ [x] ++ [y]) := by
  by_cases hy : x ≤ y
  · exact upThenDown_of_pairwise (pairwise_snoc h hy)
  · exact ⟨L ++ [x], [y], rfl, h, by simp⟩

theorem length_prepend (a : Nat) (p : AsPath) :
    AsPath.length (#[AsSet.single a] ++ p) = p.length + 1 := by
  simp [AsPath.length, AsSet.single, Array.filter_append]
  omega

section
variable (N : Network)

theorem tiersOf_prepend {p : AsPath} {a : Nat} {ts : List Nat} {t : Nat}
    (hp : tiersOf N p = some ts) (ha : tierOfAs N a = some t) :
    tiersOf N (#[AsSet.single a] ++ p) = some (ts ++ [t]) := by
  unfold tiersOf at *
  simp [AsSet.single, List.mapM_append, hp, ha]

theorem pathOk_prepend {du dv : Nat} {uu uv : Bool} {tu tv : Nat} {p : AsPath} {a : Nat}
    (hp : PathOk N du uu tu p) (hle : dv ≤ du + 1)
    (hstep : dv = du + 1 → asDist N a = some du ∧ tierOfAs N a = some tu ∧
      (uu = true ∨ (tv ≤ tu ∧ uv = false)) ∧ (uu = false ∨ tu ≤ tv ∨ uv = false)) :
    PathOk N dv uv tv (#[AsSet.single a] ++ p) := by
  obtain ⟨hlen, hshort⟩ := hp
  rw [PathOk, length_prepend]
  refine ⟨by omega, fun hl => ?_⟩
  have hpl : p.length = du := by omega
  have hdv : dv = du + 1 := by omega
  obtain ⟨hasd, hta, hm1, hm2⟩ := hstep hdv
  obtain ⟨⟨ts, hts, hutd, hpw⟩, hall⟩ := hshort hpl
  refine ⟨⟨ts ++ [tu], tiersOf_prepend N hts hta, ?_, ?_⟩, ?_⟩
  · cases uu with
    | true => exact upThenDown_up (hpw rfl)
    | false =>
      rcases hm1 with h | ⟨h, _⟩
      · cases h
      · exact upThenDown_down hutd h
  · intro huv
    cases uu with
    | true =>
      rcases hm2 with h | h | h
      · cases h
      · exact pairwise_snoc (hpw rfl) h
      · rw [huv] at h; cases h
    | false =>
      rcases hm1 with h | ⟨_, h⟩
      · cases h
      · rw [huv] at h; cases h
  · intro s hs x hx
    rcases Array.mem_append.mp hs with hs | hs
    · simp [AsSet.single] at hs
      subst hs
      simp at hx
      subst hx
      exact ⟨du, hasd, by omega⟩
    · obtain ⟨k, hk, hlt⟩ := hall s hs x hx
      exact ⟨k, hk, by omega⟩

/-- A path whose ASes all have distance below that of AS `b` does not contain `b`. -/
theorem not_contains {d : Nat} {p : AsPath} {b : Nat}
    (hall : ∀ s ∈ p, ∀ a ∈ s.asns, ∃ k, asDist N a = some k ∧ k < d)
    (hb : ∃ k, asDist N b = some k ∧ d ≤ k) : Bgp.AsPath.containsAs p b = false := by
  unfold Bgp.AsPath.containsAs Bgp.AsSet.contains
  rw [Array.any_eq_false]
  intro i hi hc
  obtain ⟨kb, hkb, hle⟩ := hb
  have := hall p[i] (Array.getElem_mem hi) b (by simpa using hc)
  obtain ⟨k, hk, hlt⟩ := this
  rw [hkb] at hk
  cases hk
  omega

end

end FatTreeVF
