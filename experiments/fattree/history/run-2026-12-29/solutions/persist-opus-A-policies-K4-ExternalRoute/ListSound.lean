import experiments.fattree.runs.trial.ListFacts

/-!
# The exact environments are true
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model Company Company.Rx Company.Abs

theorem permits_eq (l : AsPathAccessList) (path : AsPath)
    (hok : ∀ x ∈ l.lines.toList, (Regex.parse x.regex).isOk = true) (b : Bool)
    (hb : predKey (fun ρ => some ((pr ρ).find path.render)) (keyOf l) = some b) :
    l.permits path = .ok b := by
  unfold AsPathAccessList.permits
  simp only [keyOf] at hb
  dsimp only
  rw [← Array.forIn_toList]
  generalize l.lines.toList = ls at hok hb
  induction ls with
  | nil => simp [predKey] at hb; subst hb; rfl
  | cons x ls ih =>
    simp only [List.map_cons, predKey] at hb
    simp only [List.forIn_cons]
    rw [regexFind_pr _ _ (hok x (List.mem_cons_self ..))]
    cases hf : (pr x.regex).find path.render with
    | true =>
      rw [hf] at hb; simp only [Option.some.injEq] at hb; subst hb
      simp [bind, Except.bind, pure, Except.pure]
    | false =>
      rw [hf] at hb
      simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
      exact ih (fun y hy => hok y (List.mem_cons_of_mem _ hy)) hb

theorem lookupV_eq (k : List (Bool × String)) (f : String → Bool) (ρ : String) (hρ : ρ ∈ k.map (·.2)) :
    lookupV (k.map (·.2)) (k.map (fun x => f x.2)) ρ = f ρ := by
  unfold lookupV
  induction k with
  | nil => simp at hρ
  | cons x k ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    by_cases h : x.2 = ρ
    · simp [h]
    · have hne : (x.2 == ρ) = false := by simpa using h
      simp only [hne]
      simp only [List.map_cons, List.mem_cons] at hρ
      rcases hρ with h' | h'
      · exact absurd h'.symm h
      · exact ih h'

theorem predKey_congr (f g : String → Option Bool) : ∀ k : List (Bool × String),
    (∀ x ∈ k, f x.2 = g x.2) → predKey f k = predKey g k := by
  intro k
  induction k with
  | nil => intro _; rfl
  | cons x k ih =>
    intro h
    simp only [predKey, h x (List.mem_cons_self ..)]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

end Company.Policies.K4
