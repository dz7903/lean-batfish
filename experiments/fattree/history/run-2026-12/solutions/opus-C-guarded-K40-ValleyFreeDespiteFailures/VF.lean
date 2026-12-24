import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Valley-free paths from the rendering of AS paths

An interface says which AS paths a router may hold by a regex on their rendering. To read the
tiers of the path from it, the regex's language is included (`Cre.incl`, decided by
computation, about regexes only) in a union of *patterns*: sequences of tiers, each standing for
the decimal strings of the ASes of that tier, separated by spaces. A rendering in a pattern's
language is a path of single ASes of those tiers (`segs_of_seq`), so its tiers are the
pattern's (`valleyFree_of_lang`).
-/

namespace VF40

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt FatTree

/-! ## Strings without spaces -/

/-- A string without spaces. -/
def NoSp (s : List Char) : Prop := ∀ c ∈ s, c ≠ ' '

theorem digit_of_repr {a : Nat} {c : Char} (h : c ∈ (toString a).toList) : c.isDigit = true := by
  show c.isDigit = true
  have h' : c ∈ (Nat.repr a).toList := h
  rw [Nat.toList_repr] at h'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h'

theorem noSp_repr (a : Nat) : NoSp (toString a).toList := by
  intro c hc he
  have := digit_of_repr hc
  subst he
  simp [Char.isDigit] at this

theorem noSp_intercalate_comma :
    ∀ (l : List Nat), NoSp (",".intercalate (l.map toString)).toList
  | [] => by intro c hc; simp at hc
  | [a] => by simpa using noSp_repr a
  | a :: b :: l => by
    rw [List.map_cons, List.map_cons, String.intercalate_cons_cons]
    intro c hc
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact noSp_repr a c hc
    · simp at hc; subst hc; decide
    · exact noSp_intercalate_comma (b :: l) c (by simpa using hc)


theorem noSp_append {a b : List Char} (ha : NoSp a) (hb : NoSp b) : NoSp (a ++ b) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact ha c hc
  · exact hb c hc

theorem noSp_char {c : Char} (h : c ≠ ' ') : NoSp [c] := by
  intro d hd
  simp only [List.mem_singleton] at hd
  subst hd
  exact h

theorem noSp_asSet (s : AsSet) : NoSp s.toString.toList := by
  have hb := noSp_intercalate_comma s.asns.toList
  unfold AsSet.toString
  split
  · exact hb
  all_goals
    simp only [String.toList_append]
    exact noSp_append (noSp_append (noSp_char (by decide)) hb) (noSp_char (by decide))

/-- A segment whose rendering is an AS number's is that single AS. -/
theorem single_of_toString {s : AsSet} {a : Nat} (h : s.toString = toString a) :
    s = AsSet.single a := by
  have hd : ∀ c ∈ s.toString.toList, c.isDigit = true := by
    rw [h]; exact fun c hc => digit_of_repr hc
  obtain ⟨⟨l⟩, conf⟩ := s
  cases conf <;> rcases l with _ | ⟨b, _ | ⟨b2, l⟩⟩
  · exact absurd (hd '{' (by simp [AsSet.toString])) (by decide)
  · simp only [AsSet.toString, List.size_toArray, List.length_cons, List.length_nil,
      Nat.zero_add, List.map_cons, List.map_nil, String.intercalate_singleton] at h
    have : b = a := Nat.repr_inj.mp h
    subst this
    rfl
  · exact absurd (hd '{' (by simp [AsSet.toString])) (by decide)
  · exact absurd (hd '[' (by simp [AsSet.toString])) (by decide)
  · exact absurd (hd '(' (by simp [AsSet.toString])) (by decide)
  · exact absurd (hd '[' (by simp [AsSet.toString])) (by decide)

/-! ## Patterns -/

/-- Two lists related elementwise. -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b l m} : R a b → Forall2 R l m → Forall2 R (a :: l) (b :: m)

/-- The words `ws` (of codes, of length at most `n`) as a regex in the shape of a trie, so that
its derivatives stay small. -/
def trieCre : Nat → List (List Nat) → Cre
  | 0, ws => if [] ∈ ws then .word [] else .none
  | n + 1, ws =>
    Cre.unionOf ((if [] ∈ ws then [Cre.word []] else []) ++
      (ws.filterMap List.head?).eraseDups.map fun c =>
        .concat (.word [c]) (trieCre n (ws.filterMap fun w => match w with
          | d :: t => if d = c then some t else none
          | [] => none)))

theorem lang_trieCre : ∀ (n : Nat) (ws : List (List Nat)) (v : List Char),
    (trieCre n ws).lang v → v.map Char.toNat ∈ ws
  | 0, ws, v, h => by
    simp only [trieCre] at h
    split at h
    · have : v.map Char.toNat = [] := h
      rw [this]; assumption
    · exact h.elim
  | n + 1, ws, v, h => by
    simp only [trieCre] at h
    rw [Cre.lang_unionOf] at h
    obtain ⟨r, hr, hv⟩ := h
    rcases List.mem_append.mp hr with hr | hr
    · split at hr
      · simp only [List.mem_singleton] at hr
        subst hr
        have : v.map Char.toNat = [] := hv
        rw [this]; assumption
      · cases hr
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
      obtain ⟨u, w, rfl, hu, hw⟩ := hv
      have hu' : u.map Char.toNat = [c] := hu
      have := lang_trieCre n _ w hw
      obtain ⟨x, hx, hxw⟩ := List.mem_filterMap.mp this
      match x, hxw with
      | d :: t, hxw =>
        simp only at hxw
        split at hxw
        · rename_i hdc
          cases hxw
          rw [List.map_append, hu', ← hdc]
          exact hx
        · cases hxw

/-- The decimal strings of the ASes `as`. -/
def wordsCre (as : List Nat) : Cre :=
  trieCre 12 (as.map fun a => (toString a).toList.map Char.toNat)

/-- Words of the languages `ws`, separated by spaces. -/
def seqCre : List Cre → Cre
  | [] => .word []
  | [a] => a
  | a :: b :: l => .concat a (.concat (.word [32]) (seqCre (b :: l)))

theorem lang_wordsCre {as : List Nat} {w : List Char} (h : (wordsCre as).lang w) :
    ∃ a ∈ as, w = (toString a).toList := by
  obtain ⟨a, ha, hw⟩ := List.mem_map.mp (lang_trieCre _ _ _ h)
  exact ⟨a, ha, (Cre.map_toNat_inj.mp hw).symm⟩

theorem split_sp : ∀ {u x v y : List Char}, NoSp u → NoSp x →
    u ++ ' ' :: v = x ++ ' ' :: y → u = x ∧ v = y
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: x, _, _, _, hx, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (hx c (by simp))
  | c :: u, [], _, _, hu, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (hu c (by simp))
  | c :: u, d :: x, _, _, hu, hx, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := split_sp (fun c hc => hu c (by simp [hc]))
      (fun c hc => hx c (by simp [hc])) h.2
    exact ⟨by rw [h.1, h1], h2⟩

theorem render_toList_ne_nil (s : AsSet) : s.toString.toList ≠ [] := by
  intro h
  exact AsSet.toString_ne_empty s (String.toList_eq_nil_iff.mp h)

theorem intercalate_toList_eq_nil {segs : List AsSet}
    (h : (" ".intercalate (segs.map AsSet.toString)).toList = []) : segs = [] := by
  cases segs with
  | nil => rfl
  | cons s segs =>
    exfalso
    cases segs with
    | nil => exact absurd (by simpa using h) (render_toList_ne_nil s)
    | cons t segs =>
      rw [List.map_cons, List.map_cons, String.intercalate_cons_cons] at h
      simp at h

theorem intercalate_cons_toList (s : AsSet) {segs : List AsSet} (h : segs ≠ []) :
    (" ".intercalate ((s :: segs).map AsSet.toString)).toList =
      s.toString.toList ++ ' ' :: (" ".intercalate (segs.map AsSet.toString)).toList := by
  obtain ⟨t, segs, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [List.map_cons, List.map_cons, String.intercalate_cons_cons]
  simp

/-- **A rendering in a pattern's language** is a path of single ASes, each of its tier's. -/
theorem segs_of_seq (A : Nat → List Nat) :
    ∀ (ts : List Nat) (segs : List AsSet),
      (seqCre (ts.map fun t => wordsCre (A t))).lang
        (" ".intercalate (segs.map AsSet.toString)).toList →
      Forall2 (fun t s => ∃ a ∈ A t, s = AsSet.single a) ts segs
  | [], segs, h => by
    simp only [List.map_nil, seqCre, Cre.lang, List.map_eq_nil_iff] at h
    rw [intercalate_toList_eq_nil h]
    exact .nil
  | [t], segs, h => by
    simp only [List.map_cons, List.map_nil, seqCre] at h
    obtain ⟨a, ha, hw⟩ := lang_wordsCre h
    match segs, hw with
    | [], hw =>
      exfalso
      have : (toString a).toList ≠ [] := by
        intro he; exact Nat.repr_ne_empty (String.toList_eq_nil_iff.mp he)
      exact this (by simpa using hw.symm)
    | [s], hw =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at hw
      exact .cons ⟨a, ha, single_of_toString (String.toList_inj.mp hw)⟩ .nil
    | s :: s' :: segs, hw =>
      rw [intercalate_cons_toList s (by simp)] at hw
      exact absurd (hw ▸ List.mem_append_right _ (List.mem_cons_self ..) : ' ' ∈ (toString a).toList)
        (fun h => noSp_repr a ' ' h rfl)
  | t :: t' :: ts, segs, h => by
    simp only [List.map_cons, seqCre, Cre.lang, reConcat] at h
    obtain ⟨u, v, hw, hu, v1, v2, hv, hv1, hv2⟩ := h
    have hv1' : v1 = [' '] := by
      rcases v1 with _ | ⟨c, _ | ⟨d, v1⟩⟩
      · simp at hv1
      · have : c.toNat = 32 := by simpa using hv1
        rw [show c = ' ' from Char.toNat_inj.mp this]
      · simp at hv1
    subst hv1' hv
    obtain ⟨a, ha, rfl⟩ := lang_wordsCre hu
    match segs, hw with
    | [], hw =>
      simp at hw
    | [s], hw =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at hw
      exact absurd (hw ▸ List.mem_append_right _ (List.mem_cons_self ..) : ' ' ∈ s.toString.toList)
        (fun h => noSp_asSet s ' ' h rfl)
    | s :: s' :: segs, hw =>
      rw [intercalate_cons_toList s (by simp)] at hw
      obtain ⟨h1, h2⟩ := split_sp (u := s.toString.toList) (x := (toString a).toList)
        (v := (" ".intercalate ((s' :: segs).map AsSet.toString)).toList) (y := v2)
        (noSp_asSet s) (noSp_repr a) (by rw [hw]; simp only [List.singleton_append])
      refine .cons ⟨a, ha, single_of_toString (String.toList_inj.mp h1)⟩ ?_
      exact segs_of_seq A (t' :: ts) (s' :: segs) (h2 ▸ hv2)

/-! ## Tiers -/

/-- The ASes of the routers of tier `t`. -/
def asesOf (N : Network) (t : Nat) : List Nat :=
  (List.finRange N.size).filterMap fun i => if tier (hostOf N i) = some t then asOf N i else none

/-- The language of the patterns `pats`. -/
def patsCre (N : Network) (pats : List (List Nat)) : Cre :=
  Cre.unionOf (pats.map fun ts => seqCre (ts.map fun u => wordsCre (asesOf N u)))

theorem tier_range {N : Network} {u a : Nat} (h : a ∈ asesOf N u) : u ∈ [0, 1, 2] := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  split at hi
  · rename_i ht
    unfold tier at ht
    split at ht
    · cases ht; simp
    · split at ht
      · cases ht; simp
      · split at ht
        · cases ht; simp
        · cases ht
  · cases hi

/-- A list that climbs and then descends, by a split point. -/
def utd (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of_utd {l : List Nat} (h : utd l = true) : UpThenDown l := by
  simp only [utd, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem mapM_reverse_of_forall2 {R : Nat → AsSet → Prop} {f : AsSet → Option Nat}
    (hf : ∀ t s, R t s → f s = some t) :
    ∀ {ts : List Nat} {segs : List AsSet}, Forall2 R ts segs →
      segs.reverse.mapM f = some ts.reverse
  | _, _, .nil => rfl
  | _, _, .cons (a := t) (b := s) hr hrest => by
    rw [List.reverse_cons, List.reverse_cons, List.mapM_append,
      mapM_reverse_of_forall2 hf hrest]
    simp [hf t s hr]

/-- **Valley-free from the rendering**: a route whose rendered AS path is in a language included
in some patterns, each climbing and then descending to the router's tier, is valley-free. -/
theorem valleyFree_of_lang {N : Network} {i : Fin N.size} {r : Route} {L : Cre}
    {pats : List (List Nat)} {t : Nat}
    (hL : L.lang r.asPath.render.toList) (hincl : Cre.incl L (patsCre N pats) = true)
    (hti : tier (hostOf N i) = some t)
    (htier : ∀ u ∈ [0, 1, 2], ∀ a ∈ asesOf N u, tierOfAs N a = some u)
    (hok : ∀ ts ∈ pats, utd (ts.reverse ++ [t]) = true) : ValleyFree N i r := by
  have h := Cre.incl_sound hincl _ hL
  rw [patsCre, Cre.lang_unionOf] at h
  obtain ⟨c, hc, hlang⟩ := h
  obtain ⟨ts, hts, rfl⟩ := List.mem_map.mp hc
  have hseg := segs_of_seq (asesOf N) ts r.asPath.toList (by
    unfold AsPath.render at hlang; exact hlang)
  have hm := mapM_reverse_of_forall2 (R := fun t s => ∃ a ∈ asesOf N t, s = AsSet.single a)
    (f := fun s => match s.asns.toList, s.confederation with
      | [a], false => tierOfAs N a
      | _, _ => none)
    (by
      rintro u s ⟨a, ha, rfl⟩
      simp [AsSet.single, htier u (tier_range ha) a ha]) hseg
  refine ⟨ts.reverse ++ [t], ?_, upThenDown_of_utd (hok ts hts)⟩
  simp only [pathTiers, hti, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  rw [Option.bind_eq_some_iff]
  exact ⟨_, hm, rfl⟩

end VF40
