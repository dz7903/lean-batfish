import LeanBatfishLib

/-!
# An AS path from its rendering

A rendering made of AS numbers separated by single spaces is the rendering of exactly one AS
path: those AS numbers, each a segment of its own (`render_inv`).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish

/-- A string without spaces. -/
def NoSp (s : String) : Prop := ∀ c ∈ s.toList, c ≠ ' '

theorem noSp_append {a b : String} (ha : NoSp a) (hb : NoSp b) : NoSp (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

theorem noSp_intercalate {sep : String} (hsep : NoSp sep) :
    ∀ {l : List String}, (∀ x ∈ l, NoSp x) → NoSp (sep.intercalate l)
  | [], _ => by intro c hc; simp at hc
  | [x], h => by simpa using h x (by simp)
  | x :: y :: l, h => by
    rw [String.intercalate_cons_cons]
    exact noSp_append (noSp_append (h x (by simp)) hsep)
      (noSp_intercalate hsep (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem noSp_repr (n : Nat) : NoSp (toString n) := by
  intro c hc he
  subst he
  have : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr
  rw [this] at hc
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp [Char.isDigit] at this

theorem noSp_lit {s : String} (h : s.toList.all (· != ' ') = true) : NoSp s := by
  intro c hc he
  have := List.all_eq_true.mp h c hc
  simp [he] at this

theorem noSp_seg (s : AsSet) : NoSp s.toString := by
  have hbody : NoSp (",".intercalate (s.asns.toList.map toString)) :=
    noSp_intercalate (noSp_lit (by decide)) (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨n, _, rfl⟩ := hy; exact noSp_repr n)
  unfold AsSet.toString
  split
  · exact hbody
  all_goals exact noSp_append (noSp_append (noSp_lit (by decide)) hbody) (noSp_lit (by decide))

/-- A segment written as a number is that number, alone. -/
theorem seg_of_toString {s : AsSet} {n : Nat} (h : s.toString = toString n) : s = AsSet.single n := by
  have hdig : ∀ c ∈ (toString n).toList, c.isDigit = true := by
    intro c hc
    have : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr
    rw [this] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hhead : ∀ (b : String) (t : String), (b ++ t) = toString n → b.toList.all Char.isDigit = true := by
    intro b t hbt
    apply List.all_eq_true.mpr
    intro c hc
    exact hdig c (by rw [← hbt, String.toList_append]; exact List.mem_append_left _ hc)
  obtain ⟨⟨asns⟩, conf⟩ := s
  have hbad : ∀ (b t : String), b ++ t = toString n → b.toList.all Char.isDigit = false → False :=
    fun b t hbt hb => by rw [hhead b t hbt] at hb; cases hb
  cases conf with
  | false =>
    match asns, h with
    | [a], h =>
      simp only [AsSet.toString, List.size_toArray, List.length_cons, List.length_nil,
        List.map_cons, List.map_nil, String.intercalate_singleton] at h
      have := Nat.repr_injective h
      subst this; rfl
    | [], h => exact (hbad "{" _ (by rw [← h]; exact String.append_assoc.symm) (by decide)).elim
    | a :: b :: l, h =>
      exact (hbad "{" _ (by rw [← h]; exact String.append_assoc.symm) (by decide)).elim
  | true =>
    match asns, h with
    | [a], h => exact (hbad "(" _ (by rw [← h]; exact String.append_assoc.symm) (by decide)).elim
    | [], h => exact (hbad "[" _ (by rw [← h]; exact String.append_assoc.symm) (by decide)).elim
    | a :: b :: l, h =>
      exact (hbad "[" _ (by rw [← h]; exact String.append_assoc.symm) (by decide)).elim

/-- **The AS path of a rendering** of AS numbers separated by single spaces. -/
theorem render_inv {p : AsPath} {l : List Nat} (hl : l ≠ [])
    (h : p.render = " ".intercalate (l.map toString)) : p = (l.map AsSet.single).toArray := by
  have hp : p.toList ≠ [] := by
    intro hp
    have : p = #[] := Array.toList_eq_nil_iff.mp hp
    subst this
    obtain ⟨a, l', rfl⟩ : ∃ a l', l = a :: l' := by
      cases l with
      | nil => exact absurd rfl hl
      | cons a l' => exact ⟨a, l', rfl⟩
    have h0 : ("" : String) = " ".intercalate ((a :: l').map toString) := h
    have : (" ".intercalate ((a :: l').map toString)).toList ≠ [] := by
      cases l' with
      | nil => simpa using (Nat.repr_ne_empty (n := a))
      | cons b l'' =>
        simp only [List.map_cons, String.intercalate_cons_cons, String.toList_append]
        simp [Nat.repr_ne_empty]
    rw [← h0] at this; simp at this
  have h2 := congrArg (fun s => s.toList.splitOn ' ') h
  simp only [AsPath.render, String.toList_intercalate, show " ".toList = [' '] from rfl] at h2
  simp only [List.map_map] at h2
  rw [List.splitOn_intercalate _ (by
      intro x hx; simp only [List.mem_map, Function.comp] at hx; obtain ⟨s, _, rfl⟩ := hx
      exact fun hc => noSp_seg s _ hc rfl) (by simpa using hp),
    List.splitOn_intercalate _ (by
      intro x hx; simp only [List.mem_map, Function.comp] at hx; obtain ⟨n, _, rfl⟩ := hx
      exact fun hc => noSp_repr n _ hc rfl) (by simpa using hl)] at h2
  try simp only [List.map_map] at h2
  apply Array.toList_inj.mp
  simp only [List.toList_toArray]
  clear hp h hl
  generalize p.toList = ps at h2 ⊢
  induction ps generalizing l with
  | nil => cases l with
    | nil => rfl
    | cons _ _ => simp at h2
  | cons s ps ih =>
    cases l with
    | nil => simp at h2
    | cons n l =>
      simp only [List.map_cons, List.cons.injEq, Function.comp] at h2
      have hs : s.toString = toString n := String.toList_inj.mp (by simpa using h2.1)
      simp only [List.map_cons, seg_of_toString hs, ih h2.2]

end FatTree.Plain.K4.Sol
