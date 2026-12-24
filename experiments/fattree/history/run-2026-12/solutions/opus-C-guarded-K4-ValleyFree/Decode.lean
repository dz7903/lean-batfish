import experiments.fattree.runs.trial.Facts

/-!
# Valley-free paths from the interfaces

An interface fixes the rendering of a route's AS path. A rendering of AS numbers separated by
spaces is the rendering of exactly that path of single ASes (`render_words`), whose tiers are then
computed on the topology.
-/

namespace FatTree.Guarded.K4.VF
open LeanBatfish LeanBatfish.Model

/-! ## Renderings -/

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

theorem digit_of_mem_repr {n : Nat} {c : Char} (hc : c ∈ (toString n).toList) : c.isDigit = true := by
  show c.isDigit = true
  have hc' : c ∈ n.repr.toList := hc
  rw [Nat.toList_repr] at hc'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc'

theorem noSp_repr (n : Nat) : NoSp (toString n) := by
  intro c hc he
  subst he
  have := digit_of_mem_repr hc
  revert this; decide

theorem noSp_lit : ∀ s ∈ [",", "{", "}", "(", ")", "[", "]"], NoSp s := by
  intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro c hc; simp at hc; subst hc; decide)

theorem noSp_toString (s : AsSet) : NoSp s.toString := by
  have hbody : NoSp (",".intercalate (s.asns.toList.map toString)) :=
    noSp_intercalate (noSp_lit "," (by simp)) (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨n, _, rfl⟩ := hy; exact noSp_repr n)
  unfold AsSet.toString
  split
  · exact hbody
  all_goals exact noSp_append (noSp_append (noSp_lit _ (by simp)) hbody) (noSp_lit _ (by simp))

theorem head_repr (n : Nat) : ∃ c t, (toString n).toList = c :: t ∧ c.isDigit = true := by
  cases h : (toString n).toList with
  | nil =>
    exfalso
    have : toString n = "" := String.toList_inj.mp (by simpa using h)
    exact Nat.repr_ne_empty this
  | cons c t => exact ⟨c, t, rfl, digit_of_mem_repr (by rw [h]; simp)⟩

theorem not_wrapped {n : Nat} {o b e : String} (hne : o.toList ≠ [])
    (ho : ∀ d ∈ o.toList.head?, d.isDigit = false) (h : o ++ b ++ e = toString n) : False := by
  obtain ⟨c, t, hct, hd⟩ := head_repr n
  have h2 := congrArg (fun s => s.toList.head?) h
  simp only [String.toList_append, hct, List.head?_cons] at h2
  cases ho' : o.toList with
  | nil => exact hne ho'
  | cons d u =>
    rw [ho'] at h2
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h2
    subst h2
    have := ho d (by rw [ho']; rfl)
    rw [this] at hd; cases hd

theorem asSet_eq_single {s : AsSet} {n : Nat} (h : s.toString = toString n) : s = AsSet.single n := by
  obtain ⟨⟨l⟩, conf⟩ := s
  unfold AsSet.toString at h
  split at h
  · rename_i hconf hsize
    simp only at hconf hsize
    subst hconf
    match l, hsize with
    | [a], _ =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
      have : a = n := Nat.repr_inj.mp h
      subst this; rfl
  all_goals exact (not_wrapped (by simp) (by intro d hd; simp at hd; subst hd; decide) h).elim

/-- A list of characters with a space, split at its first space. -/
theorem split_space : ∀ (a c b d : List Char), ' ' ∉ a → ' ' ∉ c →
    a ++ ' ' :: b = c ++ ' ' :: d → a = c ∧ b = d
  | [], [], b, d, _, _, h => by simpa using h
  | [], y :: c, b, d, _, hc, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hc
  | x :: a, [], b, d, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) ha
  | x :: a, y :: c, b, d, ha, hc, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := split_space a c b d (fun h' => ha (List.mem_cons_of_mem _ h'))
      (fun h' => hc (List.mem_cons_of_mem _ h')) h
    exact ⟨by rw [this.1], this.2⟩

theorem not_mem_of_noSp {s : String} (h : NoSp s) : ' ' ∉ s.toList := fun hm => h ' ' hm rfl

theorem render_cons_cons (s t : AsSet) (l : List AsSet) :
    AsPath.render ⟨s :: t :: l⟩ = s.toString ++ " " ++ AsPath.render ⟨t :: l⟩ := by
  simp [AsPath.render, String.intercalate_cons_cons]

theorem render_single (s : AsSet) : AsPath.render ⟨[s]⟩ = s.toString := by
  simp [AsPath.render]

/-- The rendering of a path of single ASes. -/
def words (ws : List Nat) : String := " ".intercalate (ws.map toString)

theorem words_cons_cons (w w' : Nat) (ws : List Nat) :
    words (w :: w' :: ws) = toString w ++ " " ++ words (w' :: ws) := by
  simp [words, String.intercalate_cons_cons]

theorem hsp : (" " : String).toList = [' '] := by simp

theorem has_space {a b : String} : ' ' ∈ (a ++ " " ++ b).toList := by
  simp [String.toList_append]

/-- **A rendering of AS numbers determines the path.** -/
theorem render_words : ∀ (ws : List Nat) (l : List AsSet), AsPath.render ⟨l⟩ = words ws →
    l = ws.map AsSet.single
  | [], l, h => by
    have := (AsPath.render_eq_empty_iff ⟨l⟩).mp h
    simpa using this
  | [w], [], h => by
    exfalso; simp [AsPath.render, words] at h
  | [w], [s], h => by
    simp only [render_single, words, List.map_cons, List.map_nil, String.intercalate_singleton] at h
    simp [asSet_eq_single h]
  | [w], s :: t :: l, h => by
    exfalso
    simp only [render_cons_cons, words, List.map_cons, List.map_nil,
      String.intercalate_singleton] at h
    have := congrArg String.toList h
    exact noSp_repr w ' ' (this ▸ has_space) rfl
  | w :: w' :: ws, [], h => by
    exfalso
    simp only [AsPath.render, List.map_nil, String.intercalate_nil, words, List.map_cons,
      String.intercalate_cons_cons] at h
    have := congrArg String.toList h
    exact List.not_mem_nil (this ▸ has_space)
  | w :: w' :: ws, [s], h => by
    exfalso
    simp only [render_single, words, List.map_cons, String.intercalate_cons_cons] at h
    have := congrArg String.toList h
    exact noSp_toString s ' ' (this ▸ has_space) rfl
  | w :: w' :: ws, s :: t :: l, h => by
    rw [render_cons_cons, words_cons_cons] at h
    have h' := congrArg String.toList h
    simp only [String.toList_append, hsp, List.append_assoc, List.singleton_append] at h'
    obtain ⟨h1, h2⟩ := split_space _ _ _ _ (not_mem_of_noSp (noSp_toString s))
      (not_mem_of_noSp (noSp_repr w)) h'
    have hs := asSet_eq_single (String.toList_inj.mp h1)
    have ht := render_words (w' :: ws) (t :: l) (String.toList_inj.mp h2)
    rw [hs, ht]; rfl


/-! ## Tiers -/

/-- `pathTiers` on an AS path. -/
def tiersOf (i : Fin network.size) (p : AsPath) : Option (List Nat) := do
  let ts ← p.toList.reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => FatTree.tierOfAs network a
    | _, _ => none
  let t ← FatTree.tier (FatTree.hostOf network i)
  pure (ts ++ [t])

theorem pathTiers_eq (i : Fin network.size) (r : Route) :
    FatTree.pathTiers network i r = tiersOf i r.asPath := rfl

/-- `UpThenDown`, computed. -/
def utdB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem utd_of {l : List Nat} (h : utdB l = true) : FatTree.UpThenDown l := by
  simp only [utdB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

/-- The renderings an interface allows. -/
def strsOf : Nat → List String
  | 12 => [""]
  | 0 | 1 => ["4200000200"]
  | 8 | 9 => ["4200000100 4200000200"]
  | 10 | 11 => ["4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 13 => ["4200000100 4200000200", "4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 2 | 4 | 6 => ["4200100000 4200000100 4200000200", "4200100001 4200000100 4200000200"]
  | 3 | 5 | 7 => ["4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 14 | 15 => ["4200001100 4200100000 4200000100 4200000200",
      "4200001100 4200100001 4200000100 4200000200",
      "4200001101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200001101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 16 | 17 => ["4200002100 4200100000 4200000100 4200000200",
      "4200002100 4200100001 4200000100 4200000200",
      "4200002101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200002101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 18 | 19 => ["4200003100 4200100000 4200000100 4200000200",
      "4200003100 4200100001 4200000100 4200000200",
      "4200003101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200003101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | _ => []

theorem strs_of_P₀ {n : Nat} {r : Route} (h : P₀ n r) : r.asPath.render ∈ strsOf n := by
  unfold P₀ at h
  split at h <;> simp_all [strsOf]

/-- The AS numbers of a rendering. -/
def parse (s : String) : List Nat := if s = "" then [] else (s.splitOn " ").map String.toNat!

/-- The path of an AS list. -/
def pathOf (ws : List Nat) : AsPath := ⟨ws.map AsSet.single⟩

def vfB (n : Nat) (ws : List Nat) : Bool :=
  if h : n < network.size then (tiersOf ⟨n, h⟩ (pathOf ws)).any utdB else false

theorem strs_ok : ∀ n : Fin 20, ∀ s ∈ strsOf n.val, s = words (parse s) ∧ vfB n.val (parse s) = true := by
  native_decide

/-- **The routes of an interface are valley-free.** -/
theorem vf_of_P₀ (i : Fin network.size) {r : Route} (h : P₀ i.val r) : FatTree.ValleyFree network i r := by
  have hs := strs_of_P₀ h
  have hi : i.val < 20 := by have := i.isLt; have := size_eq; omega
  obtain ⟨h1, h2⟩ := strs_ok ⟨i.val, hi⟩ _ hs
  have key := render_words (parse r.asPath.render) r.asPath.toList h1
  have hp : r.asPath = pathOf (parse r.asPath.render) := by
    unfold pathOf; rw [← key]
  unfold FatTree.ValleyFree
  rw [pathTiers_eq, hp]
  simp only [vfB, i.isLt, ↓reduceDIte] at h2
  cases ht : tiersOf ⟨i.val, i.isLt⟩ (pathOf (parse r.asPath.render)) with
  | none => rw [ht] at h2; cases h2
  | some l =>
    rw [ht] at h2
    exact ⟨l, rfl, utd_of (by simpa using h2)⟩

end FatTree.Guarded.K4.VF
