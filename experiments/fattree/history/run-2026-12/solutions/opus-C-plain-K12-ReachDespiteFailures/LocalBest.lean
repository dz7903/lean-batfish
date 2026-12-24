import LeanBatfishLib

/-!
# `localBest` keeps a route of each network it is offered
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model

theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) (n : Prefix)
    (h : (∃ y ∈ acc, y.network = n) ∨ r.network = n) :
    ∃ y ∈ (let mech := (Option.map (fun x => x.originMechanism) r.bgp).getD OriginMechanism.learned
      match Array.findIdx? (fun o => o.network == r.network &&
          (Option.map (fun x => x.originMechanism) o.bgp).getD OriginMechanism.learned == mech) acc with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! = true then acc.set! i r else acc),
      y.network = n := by
  simp only []
  split
  · rcases h with ⟨y, hy, hyn⟩ | hr
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
    · exact ⟨r, Array.mem_push_self, hr⟩
  · rename_i i hi
    obtain ⟨hil, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hai : acc[i]! = acc[i] := getElem!_pos acc i hil
    split
    · rw [Array.set!_eq_setIfInBounds]
      rcases h with ⟨y, hy, hyn⟩ | hr
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        have hj' : j < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hj
        refine ⟨(acc.setIfInBounds i r)[j], Array.getElem_mem hj', ?_⟩
        rw [Array.getElem_setIfInBounds hj]
        split
        · rename_i hij; subst hij; rw [← hyn, hpi.1]
        · exact hyn
      · have hi' : i < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hil
        refine ⟨(acc.setIfInBounds i r)[i], Array.getElem_mem hi', ?_⟩
        rw [Array.getElem_setIfInBounds hil]
        simp [hr]
    · rcases h with ⟨y, hy, hyn⟩ | hr
      · exact ⟨y, hy, hyn⟩
      · exact ⟨acc[i], Array.getElem_mem hil, by rw [hpi.1, hr]⟩

theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl _ acc, y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (localBest_step p acc x x.network (Or.inr rfl))
      · exact Or.inl h
    · exact Or.inr (localBest_step p acc a x.network (Or.inl h))

end FatTree.Plain.K12.Sol
