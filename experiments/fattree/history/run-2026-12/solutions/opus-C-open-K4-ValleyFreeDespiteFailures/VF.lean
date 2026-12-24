import experiments.fattree.runs.trial.Iface

/-!
# Valley-free paths from the interfaces

A route of router `i`'s interface has one of the AS paths its interface lists, by their
renderings (`P_strs`). The rendering of a path of single ASes determines the path
(`render_inj`), and the tiers along each listed path climb, then descend (checked by
computation on the listed paths, which mention no route).
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model

/-! ## Lists joined by spaces -/

/-- What follows the first word of a list of words joined by spaces. -/
def tl : List (List Char) → List Char
  | [] => []
  | x :: xs => ' ' :: [' '].intercalate (x :: xs)

theorem interc_cons (a : List Char) (L : List (List Char)) :
    [' '].intercalate (a :: L) = a ++ tl L := by
  cases L with
  | nil => simp [tl]
  | cons x xs => simp [tl, List.intercalate_cons_cons]

theorem split_eq : ∀ (a b X Y : List Char), ' ' ∉ a → ' ' ∉ b →
    (X = [] ∨ ∃ X', X = ' ' :: X') → (Y = [] ∨ ∃ Y', Y = ' ' :: Y') →
    a ++ X = b ++ Y → a = b ∧ X = Y
  | [], [], _, _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], d :: b', X, Y, _, hb, hX, _, h => by
    simp only [List.nil_append, List.cons_append] at h
    rcases hX with rfl | ⟨X', rfl⟩
    · cases h
    · simp only [List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hb
  | c :: a', [], X, Y, ha, _, _, hY, h => by
    simp only [List.nil_append, List.cons_append] at h
    rcases hY with rfl | ⟨Y', rfl⟩
    · cases h
    · simp only [List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) ha
  | c :: a', d :: b', X, Y, ha, hb, hX, hY, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := split_eq a' b' X Y (fun h' => ha (List.mem_cons_of_mem _ h'))
      (fun h' => hb (List.mem_cons_of_mem _ h')) hX hY h
    exact ⟨by rw [this.1], this.2⟩

theorem tl_shape (L : List (List Char)) : tl L = [] ∨ ∃ X', tl L = ' ' :: X' := by
  cases L with
  | nil => exact Or.inl rfl
  | cons x xs => exact Or.inr ⟨_, rfl⟩

/-- Joining words without spaces by spaces is injective. -/
theorem interc_inj : ∀ (L1 L2 : List (List Char)), (∀ w ∈ L1, ' ' ∉ w ∧ w ≠ []) →
    (∀ w ∈ L2, ' ' ∉ w ∧ w ≠ []) → [' '].intercalate L1 = [' '].intercalate L2 → L1 = L2
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, h2, h => by
    rw [interc_cons] at h
    have := (h2 b List.mem_cons_self).2
    simp only [List.intercalate_nil] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 this
  | a :: as, [], h1, _, h => by
    rw [interc_cons] at h
    have := (h1 a List.mem_cons_self).2
    simp only [List.intercalate_nil] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 this
  | a :: as, b :: bs, h1, h2, h => by
    rw [interc_cons, interc_cons] at h
    obtain ⟨rfl, ht⟩ := split_eq a b _ _ (h1 a List.mem_cons_self).1 (h2 b List.mem_cons_self).1
      (tl_shape as) (tl_shape bs) h
    congr 1
    cases as with
    | nil =>
      cases bs with
      | nil => rfl
      | cons _ _ => cases ht
    | cons x xs =>
      cases bs with
      | nil => cases ht
      | cons y ys =>
        simp only [tl, List.cons.injEq, true_and] at ht
        exact interc_inj _ _ (fun w hw => h1 w (List.mem_cons_of_mem _ hw))
          (fun w hw => h2 w (List.mem_cons_of_mem _ hw)) ht

/-! ## Renderings of AS sets -/

theorem mem_interc {P : Char → Prop} {sep : List Char} (hs : ∀ c ∈ sep, P c) :
    ∀ (L : List (List Char)), (∀ w ∈ L, ∀ c ∈ w, P c) → ∀ c ∈ sep.intercalate L, P c
  | [], _, c, hc => by simp at hc
  | [w], hL, c, hc => by
    simp only [List.intercalate_singleton] at hc
    exact hL w List.mem_cons_self c hc
  | w :: w' :: ws, hL, c, hc => by
    rw [List.intercalate_cons_cons] at hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact hL w List.mem_cons_self c hc
    · exact hs c hc
    · exact mem_interc hs (w' :: ws) (fun v hv => hL v (List.mem_cons_of_mem _ hv)) c hc

theorem repr_digit {n : Nat} {c : Char} (hc : c ∈ (toString n).toList) : c.isDigit = true := by
  have hc' : c ∈ n.repr.toList := hc
  rw [Nat.toList_repr] at hc'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc'

theorem body_noSpace (l : List Nat) :
    ∀ c ∈ (",".intercalate (l.map toString)).toList, c ≠ ' ' := by
  rw [String.toList_intercalate]
  refine mem_interc (by intro c hc; simp at hc; subst hc; decide) _ ?_
  intro w hw c hc
  simp only [List.map_map, List.mem_map, Function.comp] at hw
  obtain ⟨n, -, rfl⟩ := hw
  have := repr_digit hc
  intro h; subst h; simp at this

theorem asSet_noSpace (s : AsSet) : ' ' ∉ s.toString.toList := by
  intro hm
  have hb := body_noSpace s.asns.toList
  unfold AsSet.toString at hm
  generalize ",".intercalate (s.asns.toList.map toString) = body at hb hm
  split at hm <;> simp only [String.toList_append, List.mem_append] at hm
  · exact hb ' ' hm rfl
  all_goals
    rcases hm with (hm | hm) | hm
    all_goals first | (simp at hm) | exact hb ' ' hm rfl

theorem asSet_ne (s : AsSet) : s.toString.toList ≠ [] := by
  rw [ne_eq, String.toList_eq_nil_iff]
  exact AsSet.toString_ne_empty s

theorem first_digit {a : Nat} {x : String} (h : x.toList ≠ []) {c : Char} (hc : c.isDigit = false)
    (he : (String.singleton c ++ x) = toString a) : False := by
  have : c ∈ (toString a).toList := by rw [← he]; simp
  rw [repr_digit this] at hc
  cases hc

theorem asSet_single_of {s : AsSet} {a : Nat} (h : s.toString = toString a) : s = AsSet.single a := by
  obtain ⟨asns, conf⟩ := s
  unfold AsSet.toString at h
  simp only at h
  split at h
  · rename_i hc hsz
    obtain ⟨b, rfl⟩ := Array.size_eq_one_iff.mp hsz
    simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
    have : b = a := Nat.repr_inj.mp h
    subst this
    rfl
  · have hd : ∀ c ∈ (toString a).toList, c.isDigit = true := fun c hc => repr_digit hc
    rw [← h] at hd
    exact absurd (hd '{' (by simp)) (by decide)
  · have hd : ∀ c ∈ (toString a).toList, c.isDigit = true := fun c hc => repr_digit hc
    rw [← h] at hd
    exact absurd (hd '(' (by simp)) (by decide)
  · have hd : ∀ c ∈ (toString a).toList, c.isDigit = true := fun c hc => repr_digit hc
    rw [← h] at hd
    exact absurd (hd '[' (by simp)) (by decide)

/-! ## Renderings of AS paths -/

theorem render_toList (p : AsPath) :
    p.render.toList = [' '].intercalate (p.toList.map fun s => s.toString.toList) := by
  simp [AsPath.render, String.toList_intercalate, List.map_map]
  rfl

theorem map_single_inj : ∀ (l1 l2 : List AsSet), (∀ s ∈ l2, ∃ a, s = AsSet.single a) →
    l1.map (fun s => s.toString.toList) = l2.map (fun s => s.toString.toList) → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | s :: l1, t :: l2, hs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨a, rfl⟩ := hs t List.mem_cons_self
    have hst : s.toString = toString a := by
      rw [← AsSet.toString_single]; exact String.ext h.1
    rw [asSet_single_of hst, map_single_inj l1 l2 (fun s hs' => hs s (List.mem_cons_of_mem _ hs')) h.2]

/-- **The rendering of a path of single ASes determines it.** -/
theorem render_inj {p q : AsPath} (hq : ∀ s ∈ q.toList, ∃ a, s = AsSet.single a)
    (h : p.render = q.render) : p = q := by
  have h' := congrArg String.toList h
  rw [render_toList, render_toList] at h'
  have hw : ∀ (r : AsPath), ∀ w ∈ r.toList.map (fun s => s.toString.toList), ' ' ∉ w ∧ w ≠ [] := by
    intro r w hw
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hw
    exact ⟨asSet_noSpace s, asSet_ne s⟩
  have := interc_inj _ _ (hw p) (hw q) h'
  exact Array.toList_inj.mp (map_single_inj _ _ hq this)


/-! ## The paths of the interfaces -/

/-- The renderings of the AS paths of router `u`'s interface, in the order `P` lists them. -/
def strs : Nat → List String
  | 0 => ["4200000200"] | 1 => ["4200000200"]
  | 2 => ["4200100000 4200000100 4200000200", "4200100001 4200000100 4200000200"]
  | 4 => ["4200100000 4200000100 4200000200", "4200100001 4200000100 4200000200"]
  | 6 => ["4200100000 4200000100 4200000200", "4200100001 4200000100 4200000200"]
  | 3 => ["4200100002 4200000101 4200000101 4200000101 4200000101 4200000200", "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 5 => ["4200100002 4200000101 4200000101 4200000101 4200000101 4200000200", "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 7 => ["4200100002 4200000101 4200000101 4200000101 4200000101 4200000200", "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 8 => ["4200000100 4200000200"] | 9 => ["4200000100 4200000200"] | 10 => ["4200000101 4200000101 4200000101 4200000101 4200000200"] | 11 => ["4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 12 => [""] | 13 => ["4200000100 4200000200", "4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 14 => ["4200001100 4200100000 4200000100 4200000200", "4200001100 4200100001 4200000100 4200000200",
       "4200001101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
       "4200001101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"] | 15 => ["4200001100 4200100000 4200000100 4200000200", "4200001100 4200100001 4200000100 4200000200",
       "4200001101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
       "4200001101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 16 => ["4200002100 4200100000 4200000100 4200000200", "4200002100 4200100001 4200000100 4200000200",
       "4200002101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
       "4200002101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"] | 17 => ["4200002100 4200100000 4200000100 4200000200", "4200002100 4200100001 4200000100 4200000200",
       "4200002101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
       "4200002101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 18 => ["4200003100 4200100000 4200000100 4200000200", "4200003100 4200100001 4200000100 4200000200",
       "4200003101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
       "4200003101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"] | 19 => ["4200003100 4200100000 4200000100 4200000200", "4200003100 4200100001 4200000100 4200000200",
       "4200003101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
       "4200003101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | _ => []

theorem P_strs {u : Nat} {r : Route} (h : P u r) : r.asPath.render ∈ strs u := by
  unfold P at h
  split at h
  all_goals first
    | exact h.elim
    | (simp only [pAggr0, pAggrL, pAggrR, pCoreL, pCoreR, pE00, pE01, pEdge1, pEdge2, pEdge3] at h
       simp only [strs, List.mem_cons, List.not_mem_nil, or_false]
       first | exact h.2.2.1 | exact h.2.2)


/-- The AS path a rendering lists. -/
def pathOf (s : String) : AsPath :=
  ((s.splitOn " ").filter (· != "")).toArray.map fun t => AsSet.single t.toNat!

/-- `pathTiers`, as a function of the AS path. -/
def tiersOf (i : Fin network.size) (q : AsPath) : Option (List Nat) := do
  let ts ← q.toList.reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => FatTree.tierOfAs network a
    | _, _ => none
  let t ← FatTree.tier (FatTree.hostOf network i)
  pure (ts ++ [t])

theorem pathTiers_eq (i : Fin network.size) (r : Route) :
    FatTree.pathTiers network i r = tiersOf i r.asPath := rfl

/-- Up, then down, as a check. -/
def utdB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem utd_sound {l : List Nat} (h : utdB l = true) : FatTree.UpThenDown l := by
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hk.1, hk.2⟩

def vfB (i : Fin network.size) (q : AsPath) : Bool :=
  match tiersOf i q with
  | some l => utdB l
  | none => false

/-- Each listed rendering is that of a path of single ASes, whose tiers climb, then descend. -/
theorem paths_ok : ∀ i : Fin network.size, ∀ s ∈ strs i.val, (pathOf s).render = s ∧
    ((pathOf s).all fun a => a.asns.size == 1 && !a.confederation) = true ∧
    vfB i (pathOf s) = true := by
  native_decide

theorem vf_of_P (i : Fin network.size) (r : Route) (h : P i.val r) :
    FatTree.ValleyFree network i r := by
  obtain ⟨hr, hsingle, hvf⟩ := paths_ok i _ (P_strs h)
  have hq : ∀ s ∈ (pathOf r.asPath.render).toList, ∃ a, s = AsSet.single a := by
    intro s hs
    simp only [Array.all_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsingle
    obtain ⟨h1, h2⟩ := hsingle s (Array.mem_toList_iff.mp hs)
    obtain ⟨b, hb⟩ := Array.size_eq_one_iff.mp h1
    obtain ⟨asns, conf⟩ := s
    simp only at hb h2
    subst hb h2
    exact ⟨b, rfl⟩
  have hp : r.asPath = pathOf r.asPath.render := render_inj hq hr.symm
  unfold FatTree.ValleyFree
  rw [pathTiers_eq, hp]
  unfold vfB at hvf
  split at hvf
  · exact ⟨_, ‹_›, utd_sound hvf⟩
  · cases hvf

end FatTree.Open.K4.Sol
