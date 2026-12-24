import LeanBatfishLib

/-! # Folds over routes that keep a route of every network -/

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model

/-- A step of a fold over routes that keeps a route of every network it had, and adds one of the
network of the route it takes. -/
def KeepsNets (f : Array Route → Route → Array Route) : Prop :=
  ∀ acc r, (∃ y ∈ f acc r, y.network = r.network) ∧ ∀ y ∈ acc, ∃ y' ∈ f acc r, y'.network = y.network

theorem foldl_nets {f : Array Route → Route → Array Route} (hf : KeepsNets f) :
    ∀ (l : List Route) (acc : Array Route) (x : Route), (x ∈ l ∨ x ∈ acc) →
      ∃ y ∈ l.foldl f acc, y.network = x.network
  | [], acc, x, h => by
    rcases h with h | h
    · cases h
    · exact ⟨x, h, rfl⟩
  | a :: l, acc, x, h => by
    simp only [List.foldl_cons]
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨y, hy, hn⟩ := (hf acc x).1
        obtain ⟨y', hy', hn'⟩ := foldl_nets hf l (f acc x) y (Or.inr hy)
        exact ⟨y', hy', hn'.trans hn⟩
      · exact foldl_nets hf l _ x (Or.inl h)
    · obtain ⟨y, hy, hn⟩ := (hf acc a).2 x h
      obtain ⟨y', hy', hn'⟩ := foldl_nets hf l (f acc a) y (Or.inr hy)
      exact ⟨y', hy', hn'.trans hn⟩

theorem push_nets (acc : Array Route) (r : Route) :
    (∃ y ∈ acc.push r, y.network = r.network) ∧ ∀ y ∈ acc, ∃ y' ∈ acc.push r, y'.network = y.network :=
  ⟨⟨r, Array.mem_push_self, rfl⟩, fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩⟩

theorem set_nets {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hnet : acc[i].network = r.network) :
    (∃ y ∈ acc.set! i r, y.network = r.network) ∧
      ∀ y ∈ acc, ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  rw [Array.set!_eq_setIfInBounds]
  have hs : i < (acc.setIfInBounds i r).size := by simpa using hi
  refine ⟨⟨r, ?_, rfl⟩, fun y hy => ?_⟩
  · have := Array.getElem_mem hs
    rwa [Array.getElem_setIfInBounds_self] at this
  · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
    by_cases hij : i = j
    · subst hij
      refine ⟨r, ?_, hnet.symm⟩
      have := Array.getElem_mem hs
      rwa [Array.getElem_setIfInBounds_self] at this
    · refine ⟨acc[j], ?_, rfl⟩
      have hs' : j < (acc.setIfInBounds i r).size := by simpa using hj
      have := Array.getElem_mem hs'
      rwa [Array.getElem_setIfInBounds_ne hj hij] at this

theorem localBest_nets (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_nets ?_ rs.toList #[] x (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc r
  dsimp only
  split
  · exact push_nets acc r
  · rename_i i hi
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    split
    · exact set_nets hlt hp.1
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hp.1⟩, fun y hy => ⟨y, hy, rfl⟩⟩

theorem evictSameSource_nets {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ evictSameSource rs, y.network = x.network := by
  unfold evictSameSource
  rw [← Array.foldl_toList]
  refine foldl_nets ?_ rs.toList #[] x (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc r
  dsimp only
  split
  · exact push_nets acc r
  · refine ⟨⟨r, Array.mem_push_self, rfl⟩, fun y hy => ?_⟩
    by_cases hs : (y.network, y.bgp.map (·.receivedFrom), y.bgp.map (·.pathId)) =
        (r.network, r.bgp.map (·.receivedFrom), r.bgp.map (·.pathId))
    · exact ⟨r, Array.mem_push_self, by simp only [Prod.mk.injEq] at hs; exact hs.1.symm⟩
    · exact ⟨y, Array.mem_push_of_mem _ (Array.mem_filter.mpr ⟨hy, by simpa using hs⟩), rfl⟩

end FatTree.PlainProof
