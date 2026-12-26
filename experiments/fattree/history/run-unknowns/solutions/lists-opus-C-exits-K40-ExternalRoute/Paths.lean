import experiments.fattree.runs.trial.Extra

/-!
# The rendering of an AS path without the fabric's AS numbers

A maximal run of digits in the rendering of a path (`AsPath.render`) is the decimal string of
one of its AS numbers (`runs_render`). An AS number written `42dddddddd` is at least
4200000000 (`ge_of_repr`). So the rendering of a path whose AS numbers are all below
4200000000 is in `lCore` (`render_lCore`).
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Smt

/-- Every maximal run of digits of `w` is in `S`. -/
def RunsIn (S : List Char → Prop) (w : List Char) : Prop :=
  ∀ pre f post, w = pre ++ f ++ post → f ≠ [] → (∀ c ∈ f, c.isDigit = true) →
    (∀ x, pre.getLast? = some x → x.isDigit = false) →
    (∀ x, post.head? = some x → x.isDigit = false) → S f

theorem runsIn_nil (S : List Char → Prop) : RunsIn S [] := by
  intro pre f post h hf _ _ _
  have := congrArg List.length h
  simp at this
  exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hf

theorem runsIn_digits {S : List Char → Prop} {w : List Char} (hw : ∀ c ∈ w, c.isDigit = true) (hS : S w) :
    RunsIn S w := by
  intro pre f post h hf hdig hpre hpost
  rcases List.eq_nil_or_concat pre with rfl | ⟨ys, y, rfl⟩
  · cases post with
    | nil =>
      have : f = w := by simpa using h.symm
      rw [this]; exact hS
    | cons x xs =>
      have hx : x ∈ w := by rw [h]; simp
      have := hpost x rfl
      rw [hw x hx] at this; cases this
  · have hy : y ∈ w := by rw [h]; simp
    have := hpre y (by simp)
    rw [hw y hy] at this; cases this

theorem runsIn_sep {S : List Char → Prop} {w1 w2 : List Char} {c : Char} (hc : c.isDigit = false)
    (h1 : RunsIn S w1) (h2 : RunsIn S w2) : RunsIn S (w1 ++ c :: w2) := by
  intro pre f post h hf hdig hpre hpost
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨a', hpre', hrest⟩ | ⟨c', hw1, hrest⟩
  · cases a' with
    | nil =>
      simp only [List.nil_append] at hrest
      cases f with
      | nil => exact absurd rfl hf
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        rw [hrest.1, hdig x (by simp)] at hc; cases hc
    | cons y a'' =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, hw2⟩ := hrest
      refine h2 a'' f post (by rw [hw2, List.append_assoc]) hf hdig ?_ hpost
      intro x hx
      apply hpre x
      rw [hpre']
      rcases List.eq_nil_or_concat a'' with rfl | ⟨zs, z, rfl⟩
      · simp at hx
      · simp_all
        rw [show c :: (zs ++ [x]) = (c :: zs) ++ [x] from rfl, List.getLast?_append]
        simp
  · rcases List.append_eq_append_iff.mp hrest with ⟨b, hc', hpost'⟩ | ⟨b, hf', hrest'⟩
    · refine h1 pre f b (by rw [hw1, hc', List.append_assoc]) hf hdig hpre ?_
      intro x hx
      apply hpost x
      rw [hpost']
      cases b with
      | nil => simp at hx
      | cons z zs => simpa using hx
    · cases b with
      | nil =>
        simp only [List.append_nil] at hf'
        refine h1 pre f [] (by rw [hw1, hf']; simp) hf hdig hpre (by simp)
      | cons y b' =>
        simp only [List.cons_append, List.cons.injEq] at hrest'
        have : y ∈ f := by rw [hf']; simp
        rw [hrest'.1, hdig y this] at hc; cases hc

theorem runsIn_intercalate {S : List Char → Prop} {c : Char} (hc : c.isDigit = false) :
    ∀ (ws : List (List Char)), (∀ w ∈ ws, RunsIn S w) → RunsIn S ([c].intercalate ws)
  | [], _ => by simpa using runsIn_nil S
  | [w], h => by simpa using h w (by simp)
  | w :: w' :: ws, h => by
    rw [List.intercalate_cons_cons]
    have := runsIn_sep hc (h w (by simp))
      (runsIn_intercalate hc (w' :: ws) (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    simpa [List.append_assoc] using this

theorem runsIn_mono {S T : List Char → Prop} {w : List Char} (h : RunsIn S w) (hST : ∀ f, S f → T f) :
    RunsIn T w := fun pre f post hw hf hd hp hq => hST f (h pre f post hw hf hd hp hq)

theorem runsIn_bracket {S : List Char → Prop} {w : List Char} {a b : Char} (ha : a.isDigit = false)
    (hb : b.isDigit = false) (h : RunsIn S w) : RunsIn S (a :: (w ++ [b])) := by
  have := runsIn_sep ha (runsIn_nil S) (runsIn_sep hb h (runsIn_nil S))
  simpa using this

theorem toList_intercalate (sep : String) (ws : List String) :
    (sep.intercalate ws).toList = sep.toList.intercalate (ws.map String.toList) := by
  match ws with
  | [] => simp
  | [w] => simp
  | w :: w' :: ws =>
    rw [String.intercalate_cons_cons, List.map_cons, List.map_cons, List.intercalate_cons_cons]
    simp only [String.toList_append]
    rw [← List.map_cons, ← toList_intercalate sep (w' :: ws)]

theorem isDigit_repr {a : Nat} : ∀ c ∈ (toString a).toList, c.isDigit = true := by
  intro c hc
  rw [Nat.toString_eq_repr, Nat.toList_repr] at hc
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

/-- The decimal strings of the AS numbers of `p`. -/
def AsnStr (p : AsPath) (f : List Char) : Prop := ∃ seg ∈ p, ∃ a ∈ seg.asns, (toString a).toList = f

theorem runs_render (p : AsPath) : RunsIn (AsnStr p) (AsPath.render p).toList := by
  unfold AsPath.render
  rw [toList_intercalate]
  refine runsIn_intercalate (c := ' ') (by decide) _ ?_
  intro w hw
  simp only [List.map_map, List.mem_map, Function.comp] at hw
  obtain ⟨seg, hseg, rfl⟩ := hw
  have hseg' : seg ∈ p := Array.mem_toList_iff.mp hseg
  have hbody : RunsIn (AsnStr p) (",".intercalate (seg.asns.toList.map toString)).toList := by
    rw [toList_intercalate]
    refine runsIn_intercalate (c := ',') (by decide) _ ?_
    intro w hw
    simp only [List.map_map, List.mem_map, Function.comp] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact runsIn_digits isDigit_repr ⟨seg, hseg', a, Array.mem_toList_iff.mp ha, rfl⟩
  show RunsIn (AsnStr p) (AsSet.toString seg).toList
  unfold AsSet.toString
  split
  · exact hbody
  · simpa using runsIn_bracket (by decide) (by decide) hbody
  · simpa using runsIn_bracket (by decide) (by decide) hbody
  · simpa using runsIn_bracket (by decide) (by decide) hbody

/-- An AS number written `42` and eight more digits is at least 4200000000. -/
theorem ge_of_repr {a : Nat} {ds : List Char} (hlen : ds.length = 8)
    (h : (toString a).toList = '4' :: '2' :: ds) : 4200000000 ≤ a := by
  have ha : Nat.ofDigitChars 10 (toString a).toList 0 = a := by
    rw [Nat.toString_eq_repr, Nat.toList_repr]; exact Nat.ofDigitChars_ten_toDigits
  rw [h, show '4' :: '2' :: ds = ['4', '2'] ++ ds from rfl, Nat.ofDigitChars_append,
    Nat.ofDigitChars_eq_ofDigitChars_zero, hlen] at ha
  have : Nat.ofDigitChars 10 ['4', '2'] 0 = 42 := by decide
  rw [this] at ha
  omega

theorem digit_of_range {w : List Char} (h : lDigit w) : ∃ c, w = [c] ∧ c.isDigit = true := by
  obtain ⟨a, b, c, ha, hb, rfl, h1, h2⟩ := h
  rw [show "0".toList = ['0'] by decide] at ha
  rw [show "9".toList = ['9'] by decide] at hb
  cases ha; cases hb
  refine ⟨c, rfl, ?_⟩
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h1, h2⟩

theorem digits4 {w : List Char} (h : lDigits4 w) : w.length = 4 ∧ ∀ c ∈ w, c.isDigit = true := by
  obtain ⟨u1, v1, rfl, h1, u2, v2, rfl, h2, u3, v3, rfl, h3, h4⟩ := h
  obtain ⟨c1, rfl, d1⟩ := digit_of_range h1
  obtain ⟨c2, rfl, d2⟩ := digit_of_range h2
  obtain ⟨c3, rfl, d3⟩ := digit_of_range h3
  obtain ⟨c4, rfl, d4⟩ := digit_of_range h4
  refine ⟨rfl, ?_⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl) <;> assumption

theorem delim_char {w : List Char} (h : lDelim w) : ∃ c, w = [c] ∧ c.isDigit = false := by
  simp only [lDelim, reUnion, reStr] at h
  rcases h with h | h | h | h | h | h | h | h <;> exact ⟨_, h, by decide⟩

/-- **The rendering of a path without the fabric's AS numbers.** -/
theorem render_lCore {p : AsPath} (h : ∀ s ∈ p, ∀ a ∈ s.asns, a < 4200000000) :
    InRe (AsPath.render p) lCore := by
  intro hbad
  obtain ⟨u, post, hw, ⟨pre, f, rfl, hpre, hf⟩, hpost⟩ := hbad
  obtain ⟨u42, rest, rfl, h42, r1, r2, rfl, hr1, hr2⟩ := hf
  simp only [reStr] at h42
  subst h42
  rw [show "42".toList = ['4', '2'] by decide] at hw
  obtain ⟨l1, d1⟩ := digits4 hr1
  obtain ⟨l2, d2⟩ := digits4 hr2
  have hruns := runs_render p
  have hdig : ∀ c ∈ ['4', '2'] ++ (r1 ++ r2), c.isDigit = true := by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with hc | hc | hc
    · simp at hc; rcases hc with rfl | rfl <;> decide
    · exact d1 c hc
    · exact d2 c hc
  obtain ⟨seg, hseg, a, ha, hstr⟩ := hruns pre (['4', '2'] ++ (r1 ++ r2)) post (by rw [hw])
    (by simp) hdig
    (by
      intro x hx
      rcases hpre with hpre | ⟨y, z, rfl, _, hz⟩
      · simp only [reStr] at hpre; subst hpre; simp at hx
      · obtain ⟨c, rfl, hc⟩ := delim_char hz
        simp at hx; rw [← hx]; exact hc)
    (by
      intro x hx
      rcases hpost with hpost | ⟨y, z, rfl, hy, _⟩
      · simp only [reStr] at hpost; subst hpost; simp at hx
      · obtain ⟨c, rfl, hc⟩ := delim_char hy
        simp at hx; rw [← hx]; exact hc)
  have hge := ge_of_repr (ds := r1 ++ r2) (by simp [l1, l2]) (by rw [hstr]; rfl)
  exact absurd hge (Nat.not_le.mpr (h seg hseg a ha))

end FatTree.Exits.K40.Sol
