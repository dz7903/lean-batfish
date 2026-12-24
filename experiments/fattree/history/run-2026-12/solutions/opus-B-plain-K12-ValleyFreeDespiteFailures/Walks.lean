import experiments.fattree.runs.trial.Defs

/-!
# Walks of locations from `O`
-/

namespace FatTree.Plain.K12.Sol

/-- All lists of locations of length at most `n`. -/
def allLists : Nat → List (List Loc)
  | 0 => [[]]
  | n + 1 => [] :: (allLists n).flatMap fun l => Loc.all.map (· :: l)

theorem mem_allLists : ∀ (n : Nat) (l : List Loc), l.length ≤ n → l ∈ allLists n
  | 0, [], _ => by simp [allLists]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp [allLists]
  | n + 1, a :: l, h => by
    simp only [allLists, List.mem_cons, List.mem_flatMap, List.mem_map]
    right
    exact ⟨l, mem_allLists n l (by simp at h; omega), a, Loc.mem_all a, rfl⟩

/-- The shortest walk from `O` to each location. -/
def canon : Loc → List Loc
  | .O => [.O]
  | .A0 => [.O, .A0]
  | .E0 => [.O, .A0, .E0]
  | .C => [.O, .A0, .C]
  | .A1 => [.O, .A0, .C, .A1]
  | .E1 => [.O, .A0, .C, .A1, .E1]

def canonCheck : Bool :=
  (allLists 4).all fun ls => Loc.all.all fun l =>
    !(goodWalk (ls ++ [l]) && decide (ls.length ≤ l.depth)) || (ls ++ [l] == canon l)

theorem canonCheck_true : canonCheck = true := by native_decide

/-- A walk from `O` no longer than the depth of its end is the shortest one. -/
theorem walk_canon {ls : List Loc} {l : Loc} (hw : goodWalk (ls ++ [l]) = true)
    (hlen : ls.length ≤ l.depth) : ls ++ [l] = canon l := by
  have hd : l.depth ≤ 4 := by cases l <;> decide
  have hm := mem_allLists 4 ls (by omega)
  have := canonCheck_true
  simp only [canonCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_iff_eq] at this
  rcases this ls hm l (Loc.mem_all l) with (h | h) | h
  · rw [h] at hw; cases hw
  · exact absurd hlen h
  · exact h

theorem walk_depth_lt {ls : List Loc} {l : Loc} (hw : goodWalk (ls ++ [l]) = true)
    (hlen : ls.length ≤ l.depth) : ∀ x ∈ ls, x.depth < l.depth := by
  have hc := walk_canon hw hlen
  have hls : ls = (canon l).dropLast := by rw [← hc]; simp
  rw [hls]
  cases l <;> decide

theorem chainAdj_snoc : ∀ (ls : List Loc) (a b : Loc), chainAdj (ls ++ [a]) = true →
    a.adj b = true → chainAdj (ls ++ [a] ++ [b]) = true
  | [], a, b, _, hab => by simp [chainAdj, hab]
  | [x], a, b, h, hab => by
    simp only [List.cons_append, List.nil_append, chainAdj, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hab, trivial⟩
  | x :: y :: t, a, b, h, hab => by
    simp only [List.cons_append, chainAdj, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, by simpa using chainAdj_snoc (y :: t) a b (by simpa using h.2) hab⟩

theorem goodWalk_snoc {ls : List Loc} {a b : Loc} (h : goodWalk (ls ++ [a]) = true)
    (hab : a.adj b = true) : goodWalk (ls ++ [a] ++ [b]) = true := by
  cases ls with
  | nil =>
    simp only [List.nil_append, List.cons_append, goodWalk, chainAdj, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨h.1, hab, trivial⟩
  | cons x t =>
    simp only [List.cons_append, goodWalk, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨h.1, by simpa using chainAdj_snoc (x :: t) a b (by simpa using h.2) hab⟩

theorem goodWalk_head {ls : List Loc} {l : Loc} (h : goodWalk (ls ++ [l]) = true) (hl : l ≠ .O) :
    Loc.O ∈ ls := by
  cases ls with
  | nil => simp [goodWalk] at h; exact absurd h.1 hl
  | cons x t =>
    simp only [List.cons_append, goodWalk, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1]; simp

/-- An up-then-down list of tiers, for the walks to edge locations. -/
theorem canon_upThenDown {l : Loc} (he : l.isEdge = true) :
    FatTree.UpThenDown ((canon l).map Loc.tier) := by
  cases l <;> simp [Loc.isEdge] at he
  · exact ⟨[0], [], by decide, by decide, by decide⟩
  · exact ⟨[0, 1], [0], by decide, by decide, by decide⟩
  · exact ⟨[0, 1, 2], [1, 0], by decide, by decide, by decide⟩

end FatTree.Plain.K12.Sol
