import experiments.fattree.runs.trial.CheckS0
import experiments.fattree.runs.trial.CheckS1
import experiments.fattree.runs.trial.CheckS2
import experiments.fattree.runs.trial.CheckS3
import experiments.fattree.runs.trial.CheckW
import experiments.fattree.runs.trial.SessFacts

/-! # The session facts, from `QsortMem` -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

attribute [local irreducible] network

theorem canon_split : canonLists = lists0 ++ lists1 ++ lists2 ++ lists3 := by decide

theorem sessAll {S : List Nat} (h : S ∈ canonLists) : allSessions S = true := by
  rw [canon_split] at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact List.all_eq_true.mp sess0_eq S h
  · exact List.all_eq_true.mp sess1_eq S h
  · exact List.all_eq_true.mp sess2_eq S h
  · exact List.all_eq_true.mp sess3_eq S h

def canon : List Nat → List Nat
  | [t] => [t]
  | [t, t'] => if t = t' then [t] else if t < t' then [t, t'] else [t', t]
  | S => S

theorem canon_ok {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    canon S ∈ canonLists ∧ ∀ t, t ∈ S ↔ t ∈ canon S := by
  match S, hne, h2 with
  | [t], _, _ =>
    have := hS t (by simp)
    refine ⟨?_, fun _ => Iff.rfl⟩
    simp only [canon, canonLists, List.mem_append, List.mem_map, List.mem_range'_1]
    exact .inl ⟨t, by omega, rfl⟩
  | [t, t'], _, _ =>
    have h1 := hS t (by simp)
    have h2 := hS t' (by simp)
    simp only [canon]
    split
    · rename_i heq
      subst heq
      refine ⟨?_, fun x => by simp⟩
      simp only [canonLists, List.mem_append, List.mem_map, List.mem_range'_1]
      exact .inl ⟨t, by omega, rfl⟩
    · split
      · refine ⟨?_, fun _ => Iff.rfl⟩
        simp only [canonLists, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range'_1, decide_eq_true_eq]
        exact .inr ⟨t, by omega, t', ⟨by omega, by omega⟩, rfl⟩
      · refine ⟨?_, fun x => by simp; omega⟩
        simp only [canonLists, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range'_1, decide_eq_true_eq]
        exact .inr ⟨t', by omega, t, ⟨by omega, by omega⟩, rfl⟩
  | _ :: _ :: _ :: _, _, h => simp at h

theorem wanAll_canon {S : List Nat} (h : S ∈ canonLists) : wanAll S = true :=
  List.all_eq_true.mp wanAll_eq S h

/-- **The session facts**, for good routes `GoodS S`, from `QsortMem`. -/
theorem sessionFacts (hq : QsortMem) (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) (W : List (Fin n)) :
    SessionFacts p S W (GoodS S) := by
  obtain ⟨hmemC, hmem⟩ := canon_ok hS hne h2
  exact ⟨transferOk_goodS hq p S (canon S) (cls_congr hmem) (sessAll hmemC) atomsAll_eq,
    wanOk_goodS hq p S (canon S) W hS hmem (wanAll_canon hmemC) atomsAll_eq,
    fun v r h => by simp [Route.isBgpRoute, h.bgp, h.gen],
    fun v r h => h.nr,
    transferLive_goodS hq p S (canon S) hS (cls_congr hmem) (sessAll hmemC) atomsAll_eq,
    wanLive_goodS hq p hp S (canon S) W hS hmem (wanAll_canon hmemC) atomsAll_eq,
    fun v r h => goodS_req hS h⟩

end FatTree.Exits.K40.Trial
