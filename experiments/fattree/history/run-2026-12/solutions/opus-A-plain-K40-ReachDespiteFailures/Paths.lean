import experiments.fattree.runs.trial.Step

set_option linter.unusedSimpArgs false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model

/-- The AS path of a list of single ASes. -/
def pathOf (L : List Nat) : AsPath := (L.map AsSet.single).toArray

/-- Every AS of the path is no farther than the rest of the path is long. -/
def okN (dist : Nat → Nat) : List Nat → Prop
  | [] => True
  | a :: rest => dist a ≤ rest.length ∧ okN dist rest

theorem pathOf_size (L : List Nat) : (pathOf L).size = L.length := by
  simp [pathOf]

theorem pathOf_length (L : List Nat) : AsPath.length (pathOf L) = L.length := by
  unfold AsPath.length pathOf
  simp [AsSet.single]
  induction L <;> simp_all [List.filter_cons, AsSet.single]

theorem pathOf_cons (a : Nat) (L : List Nat) : #[AsSet.single a] ++ pathOf L = pathOf (a :: L) := by
  simp [pathOf]

theorem containsAs_pathOf (L : List Nat) (a : Nat) :
    Bgp.AsPath.containsAs (pathOf L) a = true ↔ a ∈ L := by
  simp [Bgp.AsPath.containsAs, pathOf, Bgp.AsSet.contains, AsSet.single]

theorem okN_lt {dist : Nat → Nat} : ∀ {L : List Nat}, okN dist L → ∀ a ∈ L, dist a < L.length
  | [], _, a, ha => by cases ha
  | b :: rest, ⟨hb, hr⟩, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · simp; omega
    · have := okN_lt hr a ha; simp; omega

theorem okN_last {dist : Nat → Nat} {e : Nat} (h0 : ∀ a, dist a = 0 → a = e) :
    ∀ {L : List Nat}, okN dist L → L ≠ [] → e ∈ L
  | [], _, h => absurd rfl h
  | [b], ⟨hb, _⟩, _ => by simp at hb; simp [h0 b hb]
  | b :: c :: rest, ⟨_, hr⟩, _ => List.mem_cons_of_mem _ (okN_last h0 hr (by simp))

end FatTreeProof
