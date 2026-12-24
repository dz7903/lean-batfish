import experiments.fattree.spec.Spec

/-! Valley-freedom, decided. -/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model

def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {l : List Nat} (h : upDownB l = true) : FatTree.UpThenDown l := by
  unfold upDownB at h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, hu, hd⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hu, hd⟩

def vfB (N : Network) (i : Fin N.size) (r : Route) : Bool :=
  match FatTree.pathTiers N i r with
  | some l => upDownB l
  | none => false

theorem valleyFree_of {N : Network} {i : Fin N.size} {r : Route} (h : vfB N i r = true) :
    FatTree.ValleyFree N i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

end FatTree.Guarded.K12.Proof
