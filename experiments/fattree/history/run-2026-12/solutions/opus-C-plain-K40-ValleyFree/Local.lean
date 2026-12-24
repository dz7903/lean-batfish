import LeanBatfishLib.Lemmas.Routing.BestRoutes

namespace FatTree.PlainVF

open LeanBatfish LeanBatfish.Model

theorem mem_set_of {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size) :
    r ∈ acc.setIfInBounds i r := by
  have h : i < (acc.setIfInBounds i r).size := by simpa using hi
  have := Array.getElem_mem h
  simpa using this

theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    let f := fun (acc : Array Route) (r : Route) =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    (∃ y ∈ f acc r, y.network = r.network) ∧
      ∀ y ∈ acc, ∃ y' ∈ f acc r, y'.network = y.network := by
  intro f
  simp only [f]
  split
  · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hget : acc[i]! = acc[i] := by simp [getElem!_pos, hlt]
    split
    · refine ⟨⟨r, ?_, rfl⟩, fun y hy => ?_⟩
      · simp only [Array.set!_eq_setIfInBounds]; exact mem_set_of hlt
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hij : i = j
        · subst hij
          refine ⟨r, ?_, hp.1.symm⟩
          simp only [Array.set!_eq_setIfInBounds]; exact mem_set_of hlt
        · refine ⟨acc[j], ?_, rfl⟩
          simp only [Array.set!_eq_setIfInBounds]
          have h : j < (acc.setIfInBounds i r).size := by simpa using hj
          have := Array.getElem_mem h
          rwa [Array.getElem_setIfInBounds_ne hj hij] at this
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hp.1⟩, fun y hy => ⟨y, hy, rfl⟩⟩

/-- Local origination keeps a route of each prefix it is offered. -/
theorem localBest_net (p : BgpProcess) {rs : Array Route} {o : Route} (ho : o ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = o.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have ho := Array.mem_toList_iff.mpr ho
  suffices ∀ (l : List Route) (acc : Array Route), (o ∈ l ∨ ∃ y ∈ acc, y.network = o.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = o.network from this _ _ (Or.inl ho)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    have hs := localBest_step p acc a
    rcases h with h | ⟨y, hy, hyo⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr hs.1
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := hs.2 y hy
      exact Or.inr ⟨y', hy', hn.trans hyo⟩

end FatTree.PlainVF
