import experiments.fattree.runs.trial.Spec

/-!
# From the setting to the announcements' interface, and from the interfaces to the requirement

Facts about single routes, with no solver: the classes of AS paths as parsed regexes, the facets of a case.
-/

namespace Company.Policies.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

theorem parse1 : parsesTo (classRegex 1) classRe1 = true := by native_decide
theorem parse2 : parsesTo (classRegex 2) classRe2 = true := by native_decide
theorem parse3 : parsesTo (classRegex 3) classRe3 = true := by native_decide
theorem parse4 : parsesTo (classRegex 4) classRe4 = true := by native_decide

theorem pure_ok_iff (b : Bool) : ((pure b : EvalM Bool) = .ok true ↔ b = true) := by
  cases b <;> simp [pure, Except.pure]

theorem inClass_iff (r : Route) :
    (InClass 1 r ↔ classRe1.find (AsPath.render r.asPath) = true) ∧
    (InClass 2 r ↔ classRe2.find (AsPath.render r.asPath) = true) ∧
    (InClass 3 r ↔ classRe3.find (AsPath.render r.asPath) = true) ∧
    (InClass 4 r ↔ classRe4.find (AsPath.render r.asPath) = true) := by
  simp only [InClass, regexFind_of_parsesTo parse1, regexFind_of_parsesTo parse2,
    regexFind_of_parsesTo parse3, regexFind_of_parsesTo parse4, pure_ok_iff]
  simp

theorem bool_false {b : Bool} : ¬ b = true ↔ b = false := by cases b <;> simp

theorem mem_caseList {d t s : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s)
    (hs3 : s ≤ 3) : (d, t, s) ∈ caseList := by
  simp only [caseList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨d - 1, by omega, t - 1, by omega, s - 1, by omega, by omega, by omega, by omega⟩

theorem facet_class {r : Route} {t : Nat} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) : Facet (10 + t) r ↔ InClass t r := by
  have hc := inClass_iff r
  have h5 : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases h5 with rfl | rfl | rfl | rfl
  · exact hc.1.symm
  · exact hc.2.1.symm
  · exact hc.2.2.1.symm
  · exact hc.2.2.2.symm

theorem facet_nclass {r : Route} {t : Nat} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) : Facet (20 + t) r ↔ ¬ InClass t r := by
  have hc := inClass_iff r
  have h5 : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases h5 with rfl | rfl | rfl | rfl
  · rw [hc.1, bool_false]; rfl
  · rw [hc.2.1, bool_false]; rfl
  · rw [hc.2.2.1, bool_false]; rfl
  · rw [hc.2.2.2, bool_false]; rfl

theorem facet_svc {r : Route} {s : Nat} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    Facet (30 + s) r ↔ (communitiesOf r).contains (serviceTag s) = true := by
  have h5 : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases h5 with rfl | rfl | rfl <;> exact Iff.rfl

theorem facet_nsvc {r : Route} {s : Nat} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    Facet (40 + s) r ↔ ¬ (communitiesOf r).contains (serviceTag s) = true := by
  have h5 : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases h5 with rfl | rfl | rfl <;> exact bool_false.symm

/-- What the facets of a case give: the route is of the case's class and service. -/
theorem class_service_of {r : Route} {d t s : Nat} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3)
    (h : ∀ q ∈ facetsOf (d, t, s), Facet q r) : OfClass t r ∧ OfService s r := by
  refine ⟨fun u hu1 hu4 => ?_, fun u hu1 hu3 => ?_⟩
  · by_cases hu : u = t
    · subst hu
      exact iff_of_true ((facet_class hu1 hu4).mp (h _ (by simp [facetsOf]))) rfl
    · refine iff_of_false ((facet_nclass hu1 hu4).mp (h _ ?_)) hu
      simp only [facetsOf, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq,
        List.not_mem_nil]
      first | omega | exact Or.inl (Or.inr ⟨u, ⟨by omega, hu⟩, rfl⟩) | (simp; omega)
  · by_cases hu : u = s
    · subst hu
      exact iff_of_true ((facet_svc hu1 hu3).mp (h _ (by simp [facetsOf]))) rfl
    · refine iff_of_false ((facet_nsvc hu1 hu3).mp (h _ ?_)) hu
      simp only [facetsOf, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq,
        List.not_mem_nil]
      first | omega | exact Or.inr ⟨u, ⟨by omega, hu⟩, rfl⟩ | (simp; omega)

theorem facet_dest {r : Route} {d : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) : Facet d r ↔ InDestR d r := by
  have h5 : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases h5 with rfl | rfl | rfl | rfl <;> exact Iff.rfl

/-- The facets of a case, from what a route is. -/
theorem facets_of {r : Route} {d t s : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (hd : InDest d r.network) (ht : OfClass t r) (hs : OfService s r) :
    ∀ q ∈ facetsOf (d, t, s), Facet q r := by
  intro q hq
  simp only [facetsOf, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq,
    List.not_mem_nil, or_false] at hq
  rcases hq with (((rfl | rfl) | ⟨u, ⟨hu, hut⟩, rfl⟩) | rfl) | ⟨u, ⟨hu, hus⟩, rfl⟩
  · exact (facet_dest hd1 hd4).mpr hd
  · exact (facet_class ht1 ht4).mpr ((ht t ht1 ht4).mpr rfl)
  · have : 1 ≤ u ∧ u ≤ 4 := by first | omega | (simp at hu; omega)
    exact (facet_nclass this.1 this.2).mpr fun h => hut ((ht u this.1 this.2).mp h)
  · exact (facet_svc hs1 hs3).mpr ((hs s hs1 hs3).mpr rfl)
  · have : 1 ≤ u ∧ u ≤ 3 := by first | omega | (simp at hu; omega)
    exact (facet_nsvc this.1 this.2).mpr fun h => hus ((hs u this.1 this.2).mp h)

end Company.Policies.K4.Trial
