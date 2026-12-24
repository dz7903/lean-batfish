import LeanBatfishLib

/-!
# AS paths from their renderings

The interfaces say which AS paths a router holds through their renderings. A rendering of
AS numbers separated by spaces is the rendering of exactly one path: the path of those ASes,
each a segment of its own (`eq_of_render`).
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish

/-- The rendering of the path whose segments are the single ASes of `l`. -/
def renderNats (l : List Nat) : String := " ".intercalate (l.map toString)

/-- No space in a string. -/
def NoSp (s : String) : Prop := ' ' ∉ s.toList

theorem noSp_append {a b : String} (ha : NoSp a) (hb : NoSp b) : NoSp (a ++ b) := by
  unfold NoSp at *
  rw [String.toList_append, List.mem_append]
  rintro (h | h)
  · exact ha h
  · exact hb h

theorem digit_of_mem_repr {n : Nat} {c : Char} (h : c ∈ (toString n).toList) : c.isDigit = true := by
  have h' : c ∈ (Nat.repr n).toList := h
  rw [Nat.toList_repr] at h'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h'

theorem noSp_repr (n : Nat) : NoSp (toString n) := fun h => by
  have := digit_of_mem_repr h
  revert this; decide

theorem noSp_intercalate_comma : ∀ {l : List String}, (∀ x ∈ l, NoSp x) →
    NoSp (",".intercalate l)
  | [], _ => by simp [NoSp]
  | [x], h => by simpa using h x (by simp)
  | x :: y :: l, h => by
    rw [String.intercalate_cons_cons]
    refine noSp_append (noSp_append (h x (by simp)) (by simp [NoSp])) ?_
    exact noSp_intercalate_comma (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem noSp_asSet (s : AsSet) : NoSp s.toString := by
  have hb : NoSp (",".intercalate (s.asns.toList.map toString)) :=
    noSp_intercalate_comma (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨n, _, rfl⟩ := hy; exact noSp_repr n)
  unfold AsSet.toString
  split
  · exact hb
  all_goals exact noSp_append (noSp_append (by simp [NoSp]) hb) (by simp [NoSp])

/-- A segment rendered as an AS number is that AS, alone. -/
theorem asSet_eq_single {s : AsSet} {a : Nat} (h : s.toString = toString a) : s = AsSet.single a := by
  have hno : ∀ (c : Char), c.isDigit = false → ∀ (b : String), c ∈ b.toList → b = toString a →
      False := by
    intro c hc b hb he
    subst he
    have := digit_of_mem_repr hb
    rw [hc] at this; cases this
  obtain ⟨asns, conf⟩ := s
  unfold AsSet.toString at h
  split at h
  · rename_i hc hsz
    obtain ⟨b, hb⟩ := Array.size_eq_one_iff.mp hsz
    simp only at hb
    subst hb
    simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
    have : b = a := Nat.repr_inj.mp h
    simp only at hc
    subst hc; subst this; rfl
  · exact (hno '{' (by decide) _ (by simp [String.toList_append]) h).elim
  · exact (hno '(' (by decide) _ (by simp [String.toList_append]) h).elim
  · exact (hno '[' (by decide) _ (by simp [String.toList_append]) h).elim

theorem split_space : ∀ {x x' y y' : List Char}, ' ' ∉ x → ' ' ∉ x' →
    x ++ ' ' :: y = x' ++ ' ' :: y' → x = x' ∧ y = y'
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: x', _, _, _, hx', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self ..) hx'
  | c :: x, [], _, _, hx, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self ..) hx
  | c :: x, c' :: x', _, _, hx, hx', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := split_space (fun hm => hx (List.mem_cons_of_mem _ hm))
      (fun hm => hx' (List.mem_cons_of_mem _ hm)) h
    exact ⟨by rw [this.1], this.2⟩

theorem render_mk_cons_cons (s t : AsSet) (r : List AsSet) :
    AsPath.render ⟨s :: t :: r⟩ = s.toString ++ " " ++ AsPath.render ⟨t :: r⟩ := by
  simp [AsPath.render]

theorem render_mk_single (s : AsSet) : AsPath.render ⟨[s]⟩ = s.toString := by
  simp [AsPath.render]

theorem renderNats_cons_cons (a b : Nat) (l : List Nat) :
    renderNats (a :: b :: l) = toString a ++ " " ++ renderNats (b :: l) := by
  simp [renderNats]

theorem renderNats_single (a : Nat) : renderNats [a] = toString a := by
  simp [renderNats]

theorem space_mem_of {x y : String} : ' ' ∈ (x ++ " " ++ y).toList := by
  simp [String.toList_append]

/-- **A rendering of AS numbers is the rendering of exactly one path.** -/
theorem eq_of_render : ∀ (l : List Nat) (ps : List AsSet), l ≠ [] →
    AsPath.render ⟨ps⟩ = renderNats l → ps = l.map AsSet.single
  | [], _, hl, _ => absurd rfl hl
  | [a], [], _, h => by
    simp only [renderNats_single] at h
    exact absurd h.symm (by simpa [AsPath.render] using Nat.repr_ne_empty (n := a))
  | [a], [s], _, h => by
    rw [render_mk_single, renderNats_single] at h
    simp [asSet_eq_single h]
  | [a], s :: t :: r, _, h => by
    rw [render_mk_cons_cons, renderNats_single] at h
    exact absurd (h ▸ space_mem_of) (noSp_repr a)
  | a :: b :: l, [], _, h => by
    rw [renderNats_cons_cons] at h
    have := congrArg (fun s => s.toList.length) h
    simp [AsPath.render, String.toList_append] at this
  | a :: b :: l, [s], _, h => by
    rw [render_mk_single, renderNats_cons_cons] at h
    exact absurd (h ▸ space_mem_of) (noSp_asSet s)
  | a :: b :: l, s :: t :: r, _, h => by
    rw [render_mk_cons_cons, renderNats_cons_cons] at h
    have h' := congrArg String.toList h
    simp only [String.toList_append, List.append_assoc] at h'
    have hsp : (" " : String).toList = [' '] := rfl
    rw [hsp, List.singleton_append, List.singleton_append] at h'
    obtain ⟨h1, h2⟩ := split_space (noSp_asSet s) (noSp_repr a) h'
    have hs := asSet_eq_single (String.ext h1)
    have ih := eq_of_render (b :: l) (t :: r) (by simp) (String.ext h2)
    simp [hs, ih]

end FatTree.Guarded.K12.Trial
