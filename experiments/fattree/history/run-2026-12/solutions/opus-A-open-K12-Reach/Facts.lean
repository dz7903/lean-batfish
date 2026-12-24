import experiments.fattree.runs.trial.Data

/-! # The checks, unpacked, for a network `M` that passes them -/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model

variable {M : Network} (hM : allChecks M = true)
include hM

theorem checks_split :
    M.stepCheck = true ∧
    M.routers.all (M.blockRouterCheck blk U (fun _ _ => #[])) = true ∧
    Ufin.all (·.all fun r => !blk r.network || fromOriginB r) = true ∧
    (List.range M.size).all (fun i => (M.routers.getD i default).index == i) = true ∧
    M.routers.all wanB = true ∧ M.routers.all baseB = true ∧ Ufin.all prefB = true ∧
    M.routers.all shapeB = true ∧ rootOk M = true ∧
    M.routers.all (parentB M) = true ∧
    (List.range M.size).all (fun i => lvl i < 5) = true := by
  have h := hM
  simp only [allChecks, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem hStep : M.stepCheck = true := (checks_split hM).1

theorem hBlock {r : Router} (hr : r ∈ M.routers) :
    M.blockRouterCheck blk U (fun _ _ => #[]) r = true :=
  Array.all_eq_true'.mp (checks_split hM).2.1 r hr

omit hM in
theorem mem_U {i : Nat} {r : Route} (h : r ∈ U i) : ∃ us ∈ Ufin, r ∈ us := by
  unfold U at h
  rw [Array.getD_eq_getD_getElem?] at h
  cases hu : Ufin[i]? with
  | none => rw [hu] at h; simp at h
  | some us =>
    rw [hu] at h
    exact ⟨us, Array.mem_of_getElem? hu, h⟩

theorem hFrom {i : Nat} {r : Route} (h : r ∈ U i) (hb : blk r.network = true) :
    fromOriginB r = true := by
  obtain ⟨us, hus, hr⟩ := mem_U h
  have := Array.all_eq_true'.mp (Array.all_eq_true'.mp (checks_split hM).2.2.1 us hus) r hr
  simpa [hb] using this

theorem hIndex (i : Fin M.size) : M.routers[i].index = i.val := by
  have := List.all_eq_true.mp (checks_split hM).2.2.2.1 i.val (List.mem_range.mpr i.isLt)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem i.isLt, Option.getD_some] at this
  exact beq_iff_eq.mp this

theorem hWan {r : Router} (hr : r ∈ M.routers) : wanB r = true :=
  Array.all_eq_true'.mp (checks_split hM).2.2.2.2.1 r hr

theorem hBase {r : Router} (hr : r ∈ M.routers) : baseB r = true :=
  Array.all_eq_true'.mp (checks_split hM).2.2.2.2.2.1 r hr

theorem hPref {i : Nat} {a b : Route} (ha : a ∈ U i) (hb : b ∈ U i)
    (hba : blk a.network = true) (hbb : blk b.network = true)
    (hna : a.nonRouting = false) (hnb : b.nonRouting = false) :
    Rib.mainPreference a = Rib.mainPreference b := by
  unfold U at ha hb
  rw [Array.getD_eq_getD_getElem?] at ha hb
  cases hu : Ufin[i]? with
  | none => rw [hu] at ha; simp at ha
  | some us =>
    rw [hu] at ha hb
    simp only [Option.getD_some] at ha hb
    have := Array.all_eq_true'.mp (checks_split hM).2.2.2.2.2.2.1 us (Array.mem_of_getElem? hu)
    have := Array.all_eq_true'.mp (Array.all_eq_true'.mp this a ha) b hb
    simpa [hba, hbb, hna, hnb] using this

theorem hShape {r : Router} (hr : r ∈ M.routers) : shapeB r = true :=
  Array.all_eq_true'.mp (checks_split hM).2.2.2.2.2.2.2.1 r hr

theorem hRoot : rootOk M = true := (checks_split hM).2.2.2.2.2.2.2.2.1

theorem hParent {r : Router} (hr : r ∈ M.routers) : parentB M r = true :=
  Array.all_eq_true'.mp (checks_split hM).2.2.2.2.2.2.2.2.2.1 r hr

theorem hLvl (i : Nat) (h : i < M.size) : lvl i < 5 := by
  have := List.all_eq_true.mp (checks_split hM).2.2.2.2.2.2.2.2.2.2 i (List.mem_range.mpr h)
  simpa using this

end FatTree.Open.K12.Trial
