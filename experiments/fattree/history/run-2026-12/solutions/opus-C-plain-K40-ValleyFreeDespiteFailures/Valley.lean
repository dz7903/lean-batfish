import experiments.fattree.runs.trial.Paths

/-!
# Shortest paths are valley-free

The ASes a class regex finds are those of a finite list (an inclusion of regular languages,
decided by computation), and the tiers of the ASes of each list are known (by computation on
the topology). So a path that `decode2` or `decode4` reads back climbs and then descends.
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The ASes of the aggregation routers. -/
def aggrAses : List Nat :=
  (List.range 40).flatMap fun p => (List.range 20).map fun i => 4200000000 + 1000 * p + 100 + i
/-- The ASes of the aggregation routers of pod 0. -/
def aggr0Ases : List Nat := (List.range 20).map fun i => 4200000100 + i
/-- The ASes of the cores. -/
def coreAses : List Nat := (List.range 400).map fun c => 4200100000 + c

/-- The decimal strings of a list of numbers, as a regex over character codes. -/
def wordsCre (l : List Nat) : Cre := Cre.unionOf (l.map fun n => Cre.word ((toString n).toList.map Char.toNat))

theorem mem_of_find {r : Regex} {l : List Nat} (hrep : r.dropEmpty.repFree = true)
    (hsafe : r.dropEmpty.anchorsSafe = true) (hincl : Cre.incl (findCre r) (wordsCre l) = true)
    {a : Nat} (h : Regex.find r (toString a) = true) : a ∈ l := by
  have h1 := Cre.incl_sound hincl _ (lang_of_find (plain_repr a) hrep hsafe h)
  rw [wordsCre, Cre.lang_unionOf] at h1
  obtain ⟨x, hx, hl⟩ := h1
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
  have : (toString a).toList = (toString n).toList := Cre.map_toNat_inj.mp hl
  have : toString a = toString n := String.toList_injective this
  have : a = n := Nat.repr_inj.mp this
  exact this ▸ hn

theorem ag_mem {a : Nat} (h : Regex.find cAg (toString a) = true) : a ∈ aggrAses :=
  mem_of_find (by native_decide) (by native_decide) (by native_decide) h
theorem ag0_mem {a : Nat} (h : Regex.find cAg0 (toString a) = true) : a ∈ aggr0Ases :=
  mem_of_find (by native_decide) (by native_decide) (by native_decide) h
theorem co_mem {a : Nat} (h : Regex.find cCo (toString a) = true) : a ∈ coreAses :=
  mem_of_find (by native_decide) (by native_decide) (by native_decide) h

theorem tier_aggr : ∀ a ∈ aggrAses, tierOfAs network a = some 1 := by native_decide
theorem tier_aggr0 : ∀ a ∈ aggr0Ases, tierOfAs network a = some 1 := by native_decide
theorem tier_core : ∀ a ∈ coreAses, tierOfAs network a = some 2 := by native_decide
theorem tier_origin : tierOfAs network 4200000200 = some 0 := by native_decide

theorem origin_of {a : Nat} (h : toString a = "4200000200") : a = 4200000200 :=
  Nat.repr_inj.mp (h.trans rfl)

/-- A route with an empty path at an edge router is valley-free. -/
theorem vf_empty {i : Fin network.size} (hi : IsEdge network i) {r : Route}
    (h : r.asPath.render = "") : ValleyFree network i r := by
  have hp : r.asPath = #[] := (AsPath.render_eq_empty_iff _).mp h
  refine ⟨[0], ?_, ⟨[0], [], by simp, by simp, by simp⟩⟩
  simp only [pathTiers, hp]
  simp [IsEdge] at hi
  simp [hi]

/-- A shortest path at an edge router of pod 0 is valley-free. -/
theorem vf_two {i : Fin network.size} (hi : IsEdge network i) {r : Route}
    (h : Regex.find reC r.asPath.render = true) : ValleyFree network i r := by
  obtain ⟨a1, a2, hl, h1, h2⟩ := decode2 _ h
  have t1 := tier_aggr0 _ (ag0_mem h1)
  have t2 := origin_of h2
  subst t2
  refine ⟨[0, 1, 0], ?_, ⟨[0, 1], [0], by simp, by decide, by decide⟩⟩
  simp only [IsEdge] at hi
  simp [pathTiers, hl, AsSet.single, t1, tier_origin, hi]

/-- A shortest path at an edge router of another pod is valley-free. -/
theorem vf_four {i : Fin network.size} (hi : IsEdge network i) {r : Route}
    (h : Regex.find reEP r.asPath.render = true) : ValleyFree network i r := by
  obtain ⟨a1, a2, a3, a4, hl, h1, h2, h3, h4⟩ := decode4 _ h
  have t1 := tier_aggr _ (ag_mem h1)
  have t2 := tier_core _ (co_mem h2)
  have t3 := tier_aggr0 _ (ag0_mem h3)
  have t4 := origin_of h4
  subst t4
  refine ⟨[0, 1, 2, 1, 0], ?_, ⟨[0, 1, 2], [1, 0], by simp, by decide, by decide⟩⟩
  simp only [IsEdge] at hi
  simp [pathTiers, hl, AsSet.single, t1, t2, t3, tier_origin, hi]

end FatTree.Plain.K40.Sol
