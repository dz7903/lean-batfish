import experiments.fattree.spec.Spec

/-! Deciding `UpThenDown`. -/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

def utdB (l : List Nat) : Bool :=
  decide (∃ k, k < l.length + 1 ∧ (l.take k).Pairwise (· ≤ ·) ∧ (l.drop k).Pairwise (· ≥ ·))

theorem utd_of_utdB {l : List Nat} (h : utdB l = true) : FatTree.UpThenDown l := by
  unfold utdB at h
  obtain ⟨k, _, h1, h2⟩ := of_decide_eq_true h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

def vfB (N : Network) (i : Fin N.size) (r : Route) : Bool :=
  match FatTree.pathTiers N i r with
  | some l => utdB l
  | none => false

theorem vf_of_vfB {N : Network} {i : Fin N.size} {r : Route} (h : vfB N i r = true) :
    FatTree.ValleyFree N i r := by
  unfold vfB at h
  split at h
  · exact ⟨_, ‹_›, utd_of_utdB h⟩
  · cases h

end FatTree.Trial
