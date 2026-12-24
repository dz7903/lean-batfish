import LeanBatfishLib

/-!
# AS paths from their rendering

The interfaces of the proof describe AS paths by their rendering (`AsPath.render`), the way the
solver sees them. A path of single ASes is determined by its rendering (`render_inj`): no
segment's rendering contains a space, and a single AS renders as its decimal string, which no
other segment does.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish

/-- The path of the single ASes `l`, in order. -/
def singles (l : List Nat) : AsPath := (l.map AsSet.single).toArray

theorem digit_of_mem_repr {n : Nat} {c : Char} (h : c ∈ (toString n).toList) : c.isDigit = true := by
  have h' : c ∈ n.repr.toList := h
  rw [Nat.toList_repr] at h'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h'

theorem space_not_mem_repr (n : Nat) : ' ' ∉ (toString n).toList := fun h => by
  have := digit_of_mem_repr h
  revert this
  decide

theorem not_mem_intercalate {c : Char} {sep : List Char} (hs : c ∉ sep) :
    ∀ {L : List (List Char)}, (∀ x ∈ L, c ∉ x) → c ∉ sep.intercalate L
  | [], _ => by simp
  | [x], h => by simpa using h x (by simp)
  | x :: y :: L, h => by
    rw [List.intercalate_cons_cons]
    simp only [List.mem_append, not_or]
    exact ⟨⟨h x (by simp), hs⟩, not_mem_intercalate hs (fun z hz => h z (List.mem_cons_of_mem _ hz))⟩

theorem space_not_mem_body (l : List Nat) :
    ' ' ∉ (",".intercalate (l.map toString)).toList := by
  rw [String.toList_intercalate]
  refine not_mem_intercalate (by decide) ?_
  intro x hx
  simp only [List.map_map, List.mem_map, Function.comp] at hx
  obtain ⟨n, _, rfl⟩ := hx
  exact space_not_mem_repr n

theorem space_not_mem_asSet (s : AsSet) : ' ' ∉ s.toString.toList := by
  have hb := space_not_mem_body s.asns.toList
  unfold AsSet.toString
  split <;> simp_all

/-- A segment that renders as a decimal number is that single AS. -/
theorem asSet_eq_of_toString {s : AsSet} {a : Nat} (h : s.toString = toString a) :
    s = AsSet.single a := by
  have hd : ∀ c ∈ (toString a).toList, c.isDigit = true := fun c hc => digit_of_mem_repr hc
  obtain ⟨⟨l⟩, conf⟩ := s
  unfold AsSet.toString at h
  simp only at h
  split at h
  · rename_i hsz
    match l, hsz with
    | [x], _ =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
      have : x = a := Nat.repr_injective h
      subst this; rfl
  · exfalso; rw [← h] at hd; have := hd '{' (by simp); revert this; decide
  · exfalso; rw [← h] at hd; have := hd '(' (by simp); revert this; decide
  · exfalso; rw [← h] at hd; have := hd '[' (by simp); revert this; decide

theorem map_toString_eq : ∀ (xs : List AsSet) (ns : List Nat),
    xs.map AsSet.toString = ns.map toString → xs = ns.map AsSet.single
  | [], [], _ => rfl
  | x :: xs, n :: ns, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [asSet_eq_of_toString h.1, map_toString_eq xs ns h.2]; rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem singles_toList (l : List Nat) : (singles l).toList = l.map AsSet.single := by
  simp [singles]

theorem render_singles (l : List Nat) :
    (singles l).render = " ".intercalate (l.map toString) := by
  simp only [AsPath.render, singles_toList, List.map_map]
  congr 1

theorem repr_toList_ne_nil (a : Nat) : (toString a).toList ≠ [] := by
  intro h
  have : toString a = "" := String.toList_inj.mp (by simpa using h)
  exact Nat.repr_ne_empty this

/-- **A path of single ASes is determined by its rendering.** -/
theorem render_inj {p : AsPath} {l : List Nat} (h : p.render = (singles l).render) :
    p = singles l := by
  rw [render_singles] at h
  cases l with
  | nil =>
    simp only [List.map_nil, String.intercalate_nil] at h
    rw [(AsPath.render_eq_empty_iff p).mp h]; rfl
  | cons a l =>
    have h2 := congrArg (fun s => s.toList.splitOn ' ') h
    simp only [AsPath.render, String.toList_intercalate] at h2
    have hsp : " ".toList = [' '] := rfl
    rw [hsp] at h2
    have hr : ([' '].intercalate (((a :: l).map toString).map String.toList)).splitOn ' ' =
        ((a :: l).map toString).map String.toList :=
      List.splitOn_intercalate ' ' (by
        intro x hx
        simp only [List.map_map, List.mem_map, Function.comp] at hx
        obtain ⟨n, _, rfl⟩ := hx
        exact space_not_mem_repr n) (by simp)
    rw [hr] at h2
    have hL : p.toList ≠ [] := by
      intro he
      rw [he] at h2
      simp only [List.map_nil, List.intercalate_nil, List.splitOn_nil, List.map_cons,
        List.cons.injEq] at h2
      exact repr_toList_ne_nil a h2.1.symm
    rw [List.splitOn_intercalate ' ' (by
        intro x hx
        simp only [List.map_map, List.mem_map, Function.comp] at hx
        obtain ⟨s, _, rfl⟩ := hx
        exact space_not_mem_asSet s) (by simpa using hL)] at h2
    have h3 : p.toList.map AsSet.toString = (a :: l).map toString := by
      have hinj : Function.Injective String.toList := fun x y hxy => String.toList_inj.mp hxy
      apply (List.map_inj_right (fun x y hxy => hinj hxy)).mp
      simp only [List.map_map] at h2 ⊢; exact h2
    apply Array.toList_inj.mp
    rw [singles_toList]
    exact map_toString_eq _ _ h3

end FatTree.Open.K12.Trial
