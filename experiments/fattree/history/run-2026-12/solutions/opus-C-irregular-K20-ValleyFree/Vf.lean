import LeanBatfishLib
import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFree

/-!
# From the rendering of an AS path to its tiers

A regex on the rendering of an AS path whose language is included (`Cre.incl`, by
computation) in a canonical regex `canon bs last` — blocks of AS numbers from the lists `bs`,
each followed by a space, then `last` — determines the path: it is the list of those AS
numbers, one per segment. With the tiers of the AS numbers (looked up on the network by
computation), this gives the tiers of the path.
-/

namespace FatTree.Irregular.K20.Proof

open LeanBatfish LeanBatfish.Smt LeanBatfish.Smt.Cre

/-! ## Canonical regexes -/

def wordOf (s : String) : Cre := .word (s.toList.map Char.toNat)

def tokCre : List Nat → Cre
  | [] => .none
  | a :: as => .union (wordOf (toString a)) (tokCre as)

def tsp (as : List Nat) : Cre := .concat (tokCre as) (wordOf " ")

def blkCre (as : List Nat) : Cre := .concat (tsp as) (.star (tsp as))

def canon : List (List Nat) → Nat → Cre
  | [], last => wordOf (toString last)
  | b :: bs, last => .concat (blkCre b) (canon bs last)

/-- The characters of AS numbers, each followed by a space. -/
def spaced (l : List Nat) : List Char := l.flatMap fun a => (toString a).toList ++ [' ']

theorem lang_wordOf {s : String} {v : List Char} (h : (wordOf s).lang v) : v = s.toList :=
  map_toNat_inj.mp h

theorem lang_tokCre : ∀ {as : List Nat} {v : List Char}, (tokCre as).lang v →
    ∃ a ∈ as, v = (toString a).toList
  | [], _, h => h.elim
  | a :: as, v, h => by
    rcases h with h | h
    · exact ⟨a, by simp, lang_wordOf h⟩
    · obtain ⟨b, hb, rfl⟩ := lang_tokCre h
      exact ⟨b, by simp [hb], rfl⟩

theorem lang_tsp {as : List Nat} {v : List Char} (h : (tsp as).lang v) :
    ∃ a ∈ as, v = (toString a).toList ++ [' '] := by
  obtain ⟨u, w, rfl, hu, hw⟩ := h
  obtain ⟨a, ha, rfl⟩ := lang_tokCre hu
  have := lang_wordOf hw
  subst this
  exact ⟨a, ha, by simp⟩

theorem lang_star_tsp {as : List Nat} {v : List Char} (h : Star (tsp as).lang v) :
    ∃ l : List Nat, (∀ a ∈ l, a ∈ as) ∧ v = spaced l := by
  induction h with
  | nil => exact ⟨[], by simp, by simp [spaced]⟩
  | cons hu _ ih =>
    obtain ⟨a, ha, rfl⟩ := lang_tsp hu
    obtain ⟨l, hl, rfl⟩ := ih
    refine ⟨a :: l, ?_, by simp [spaced]⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hl b hb

theorem lang_blk {as : List Nat} {v : List Char} (h : (blkCre as).lang v) :
    ∃ l : List Nat, l ≠ [] ∧ (∀ a ∈ l, a ∈ as) ∧ v = spaced l := by
  obtain ⟨u, w, rfl, hu, hw⟩ := h
  obtain ⟨a, ha, rfl⟩ := lang_tsp hu
  obtain ⟨l, hl, rfl⟩ := lang_star_tsp hw
  refine ⟨a :: l, by simp, ?_, by simp [spaced]⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact hl b hb

/-- The blocks of a word of `canon bs last`. -/
inductive Blocks : List (List Nat) → List (List Nat) → Prop
  | nil : Blocks [] []
  | cons {l b ls bs} : l ≠ [] → (∀ a ∈ l, a ∈ b) → Blocks ls bs → Blocks (l :: ls) (b :: bs)

theorem lang_canon : ∀ {bs : List (List Nat)} {last : Nat} {v : List Char},
    (canon bs last).lang v →
    ∃ ls, Blocks ls bs ∧ v = spaced ls.flatten ++ (toString last).toList
  | [], last, v, h => ⟨[], Blocks.nil, by simpa [spaced] using lang_wordOf h⟩
  | b :: bs, last, v, h => by
    obtain ⟨u, w, rfl, hu, hw⟩ := h
    obtain ⟨l, hl, hlb, rfl⟩ := lang_blk hu
    obtain ⟨ls, hls, rfl⟩ := lang_canon hw
    exact ⟨l :: ls, Blocks.cons hl hlb hls, by simp [spaced]⟩

/-! ## Renderings -/

theorem spaced_eq (l : List Nat) (last : Nat) :
    spaced l ++ (toString last).toList =
      [' '].intercalate ((l ++ [last]).map fun a => (toString a).toList) := by
  induction l with
  | nil => simp [spaced]
  | cons a l ih =>
    simp only [spaced, List.flatMap_cons, List.append_assoc, List.cons_append, List.map_cons,
      List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [List.intercalate_cons_of_ne_nil (by simp), ← ih]
    simp [spaced]

theorem render_toList (p : AsPath) :
    p.render.toList = [' '].intercalate (p.toList.map fun s => (toString s).toList) := by
  simp only [AsPath.render, String.toList_intercalate, List.map_map]
  rfl

theorem space_not_mem_repr (a : Nat) : ' ' ∉ (toString a).toList := by
  intro h
  rw [show toString a = a.repr from rfl, Nat.toList_repr] at h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  revert this; decide

theorem head_repr (a : Nat) : ∃ c t, (toString a).toList = c :: t ∧ c.isDigit = true := by
  rw [show toString a = a.repr from rfl, Nat.toList_repr]
  cases h : Nat.toDigits 10 a with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons c t => exact ⟨c, t, rfl, Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (by rw [h]; simp)⟩

theorem space_not_mem_intercalate_comma :
    ∀ l : List Nat, ' ' ∉ (",".intercalate (l.map toString)).toList := by
  intro l h
  rw [String.toList_intercalate] at h
  simp only [List.map_map] at h
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => exact space_not_mem_repr a (by simpa using h)
    | cons b l =>
      simp only [List.map_cons, List.intercalate_cons_cons, List.mem_append] at h
      rcases h with (h | h) | h
      · exact space_not_mem_repr a (by simpa using h)
      · revert h; decide
      · exact ih (by simpa using h)

theorem space_not_mem_seg (s : AsSet) : ' ' ∉ (toString s).toList := by
  have hb := space_not_mem_intercalate_comma s.asns.toList
  have e : ∀ n : Nat, toString n = n.repr := fun _ => rfl

  simp only [toString, AsSet.toString]
  split <;> simp_all [String.toList_append] <;> exact hb

/-- A segment written as a number is that AS. -/
theorem seg_eq_of_toString {s : AsSet} {a : Nat} (h : (toString s).toList = (toString a).toList) :
    s = AsSet.single a := by
  obtain ⟨c, t, hct, hd⟩ := head_repr a
  obtain ⟨⟨l⟩, conf⟩ := s
  simp only [toString, AsSet.toString] at h
  split at h
  · rename_i hc hsz

    match l, hsz with
    | [x], _ =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
      have : x = a := Nat.repr_inj.mp (String.toList_inj.mp h)
      subst this
      rfl
  all_goals
    rw [show a.repr.toList = c :: t from hct] at h
    simp [String.toList_append] at h
    obtain ⟨rfl, -⟩ := h
    exact absurd hd (by decide)

theorem intercalate_inj {l₁ l₂ : List (List Char)} (h₁ : ∀ l ∈ l₁, ' ' ∉ l)
    (h₂ : ∀ l ∈ l₂, ' ' ∉ l) (n₁ : l₁ ≠ []) (n₂ : l₂ ≠ [])
    (h : [' '].intercalate l₁ = [' '].intercalate l₂) : l₁ = l₂ := by
  rw [← List.splitOn_intercalate ' ' h₁ n₁, ← List.splitOn_intercalate ' ' h₂ n₂, h]

/-- **A rendering in a canonical language determines the path.** -/
theorem path_of_canon {bs : List (List Nat)} {last : Nat} {p : AsPath}
    (h : (canon bs last).lang p.render.toList) :
    ∃ ls, Blocks ls bs ∧ p.toList = (ls.flatten ++ [last]).map AsSet.single := by
  obtain ⟨ls, hls, hv⟩ := lang_canon h
  refine ⟨ls, hls, ?_⟩
  have hp : p.toList ≠ [] := by
    intro he
    have h0 : p.render.toList = [] := by rw [render_toList, he]; simp
    rw [h0] at hv
    obtain ⟨c, t, hct, -⟩ := head_repr last
    rw [hct] at hv
    simp at hv
  rw [spaced_eq, render_toList] at hv
  have := intercalate_inj
    (by intro l hl; simp only [List.mem_map] at hl; obtain ⟨s, -, rfl⟩ := hl; exact space_not_mem_seg s)
    (by intro l hl; simp only [List.mem_map] at hl; obtain ⟨a, -, rfl⟩ := hl; exact space_not_mem_repr a) (by simpa using hp) (by simp) hv
  clear hv h hls
  generalize ls.flatten ++ [last] = toks at this
  induction toks generalizing p with
  | nil => cases p; simp_all
  | cons a toks ih =>
    obtain ⟨l⟩ := p
    cases l with
    | nil => simp at hp
    | cons s l =>
      simp only [List.map_cons, List.cons.injEq] at this
      obtain ⟨h1, h2⟩ := this
      rw [seg_eq_of_toString h1]
      cases l with
      | nil =>
        cases toks with
        | nil => rfl
        | cons _ _ => simp at h2
      | cons s' l =>
        have := ih (p := ⟨s' :: l⟩) (by simp) h2
        simp only [List.map_cons] at this ⊢
        rw [this]

end FatTree.Irregular.K20.Proof
