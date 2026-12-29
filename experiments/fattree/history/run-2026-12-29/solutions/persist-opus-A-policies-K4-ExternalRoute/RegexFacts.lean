import experiments.fattree.runs.trial.Plan
import experiments.fattree.runs.trial.Paths

/-!
# Regex facts on rendered AS paths
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model Company Company.Rx

def pr (ρ : String) : Regex := match Regex.parse ρ with | .ok r => r | .error _ => .empty

theorem regexFind_pr (ρ s : String) (h : (Regex.parse ρ).isOk = true) : regexFind ρ s = .ok ((pr ρ).find s) := by
  unfold regexFind pr
  cases hp : Regex.parse ρ with
  | ok r => rfl
  | error e => rw [hp] at h; cases h

theorem render_chars (P : List Nat) : String.ofList (pathChars P) = AsPath.render ((P.map AsSet.single).toArray) := by
  simp [pathChars]

theorem find_runQ (r : Regex) (hr : CB r = true) (P : List Nat) :
    r.find (AsPath.render ((P.map AsSet.single).toArray)) = runQ r true (false, []) (pathChars P) := by
  have := find_eq_runQ (pathChars P).toArray (by
    intro k hk
    exact pathChars_ok P _ (by simp)) r hr
  simpa [render_chars] using this

theorem finals_eq (rs : List Regex) (hcb : ∀ r ∈ rs, CB r = true) (P : List Nat) (hP : P ≠ []) :
    finalT rs false (advT rs true (initT rs) (pathChars P)) =
      rs.map (fun r => r.find (AsPath.render ((P.map AsSet.single).toArray))) := by
  have hne : (pathChars P).isEmpty = false := by
    obtain ⟨a, P', rfl⟩ := List.exists_cons_of_ne_nil hP
    rw [pathChars_W]
    have := toString_ne_nil a
    cases h : (toString a).toList with
    | nil => exact absurd h this
    | cons c cs => simp
  have := finalT_advT rs (pathChars P) true (initT rs)
  rw [hne, Bool.and_false] at this
  rw [this]
  unfold initT
  clear this
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [find_runQ r (hcb r (List.mem_cons_self ..)) P, ih (fun r' hr' => hcb r' (List.mem_cons_of_mem _ hr'))]

def classRes : List String := [classRegex 1, classRegex 2, classRegex 3, classRegex 4]

theorem class_checks :
    classRes.all (fun ρ => (Regex.parse ρ).isOk && CB (pr ρ) &&
      check [pr ρ] [pr ρ] netAsns (fun a b => a == b)) = true := by
  native_decide

theorem class_inv' (Ns : List Nat) (hNs : ∀ a ∈ Ns, a ∈ netAsns) (asns : List Nat)
    (hasns : ∀ b ∈ asns, 0 < b ∧ b < 4200000000) (ρ : String) (hρ : ρ ∈ classRes) :
    regexFind ρ (AsPath.render (((Ns ++ 64500 :: asns).map AsSet.single).toArray)) =
      regexFind ρ (AsPath.render (((64500 :: asns).map AsSet.single).toArray)) := by
  have h := class_checks
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hok, hcb⟩, hchk⟩ := h ρ hρ
  rw [regexFind_pr _ _ hok, regexFind_pr _ _ hok]
  have := check_sound [pr ρ] [pr ρ] netAsns _ hchk Ns hNs asns hasns
  rw [finals_eq _ (by simpa using hcb) _ (by simp), finals_eq _ (by simpa using hcb) _ (by simp)] at this
  simp only [List.map_cons, List.map_nil, beq_iff_eq, List.cons.injEq, and_true] at this
  rw [this]
  simp

end Company.Policies.K4
