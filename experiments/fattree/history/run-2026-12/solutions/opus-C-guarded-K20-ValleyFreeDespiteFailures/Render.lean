import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# From a regex on the rendering of an AS path to the path's tiers

The interfaces describe AS paths by regexes on their rendering. `ValleyFree` is about the
AS numbers of the path. This file goes from one to the other, for a regex whose language is
finite (no repetition, no negated class): `Regex.find` is membership in the regex's language
on the marked string (`find_iff_inRe`), the words of the language are enumerated
(`Re.words`, sound by `mem_words`), and each word is checked by computation to be the
rendering of AS numbers whose tiers climb then descend (`wordOk`). A rendering determines
its path (`toList_of_render`).
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Smt

/-! ## The words of a finite language -/

/-- The characters from `a` to `b`. -/
def charsBetween (a b : Char) : List Char :=
  (List.range (b.toNat + 1 - a.toNat)).map fun k => Char.ofNat (a.toNat + k)

theorem mem_charsBetween {a b c : Char} (h1 : a ≤ c) (h2 : c ≤ b) : c ∈ charsBetween a b := by
  rw [FindBridge.char_le_iff] at h1 h2
  simp only [charsBetween, List.mem_map, List.mem_range]
  refine ⟨c.toNat - a.toNat, by omega, ?_⟩
  rw [show a.toNat + (c.toNat - a.toNat) = c.toNat by omega]
  exact Char.ofNat_toNat c

/-- The words of a regex's language, when it is finite and written without complements,
intersections or stars. -/
def Re.words : Re → Option (List (List Char))
  | .none => some []
  | .str s => some [s.toList]
  | .range lo hi => match lo.toList, hi.toList with
    | [a], [b] => some ((charsBetween a b).map fun c => [c])
    | _, _ => some []
  | .concat a b => do
    let wa ← Re.words a
    let wb ← Re.words b
    pure (wa.flatMap fun u => wb.map fun v => u ++ v)
  | .union a b => do
    let wa ← Re.words a
    let wb ← Re.words b
    pure (wa ++ wb)
  | _ => none

theorem mem_words : ∀ (r : Re) (W : List (List Char)), Re.words r = some W →
    ∀ w, r.lang w → w ∈ W
  | .none, _, _, _, h => h.elim
  | .str s, W, hW, w, h => by
    simp only [Re.words, Option.some.injEq] at hW
    subst hW
    simp only [Re.lang, reStr] at h
    simp [h]
  | .range lo hi, W, hW, w, h => by
    simp only [Re.lang, reRange] at h
    obtain ⟨a, b, c, ha, hb, rfl, h1, h2⟩ := h
    simp only [Re.words, ha, hb, Option.some.injEq] at hW
    subst hW
    exact List.mem_map.mpr ⟨c, mem_charsBetween h1 h2, rfl⟩
  | .concat a b, W, hW, w, h => by
    simp only [Re.words] at hW
    cases hwa : Re.words a with
    | none => simp [hwa] at hW
    | some wa =>
      cases hwb : Re.words b with
      | none => simp [hwa, hwb] at hW
      | some wb =>
        simp only [hwa, hwb, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at hW
        subst hW
        simp only [Re.lang, reConcat] at h
        obtain ⟨u, v, rfl, hu, hv⟩ := h
        exact List.mem_flatMap.mpr ⟨u, mem_words a wa hwa u hu,
          List.mem_map.mpr ⟨v, mem_words b wb hwb v hv, rfl⟩⟩
  | .union a b, W, hW, w, h => by
    simp only [Re.words] at hW
    cases hwa : Re.words a with
    | none => simp [hwa] at hW
    | some wa =>
      cases hwb : Re.words b with
      | none => simp [hwa, hwb] at hW
      | some wb =>
        simp only [hwa, hwb, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq] at hW
        subst hW
        simp only [Re.lang, reUnion] at h
        rcases h with h | h
        · exact List.mem_append_left _ (mem_words a wa hwa w h)
        · exact List.mem_append_right _ (mem_words b wb hwb w h)
  | .all, _, hW, _, _ => by simp [Re.words] at hW
  | .allchar, _, hW, _, _ => by simp [Re.words] at hW
  | .inter _ _, _, hW, _, _ => by simp [Re.words] at hW
  | .comp _, _, hW, _, _ => by simp [Re.words] at hW
  | .star _, _, hW, _, _ => by simp [Re.words] at hW

/-! ## Between the markers -/

theorem strip_end {m : Char} : ∀ {cs body v : List Char}, m ∉ cs → m ∉ body →
    cs ++ [m] = body ++ m :: v → cs = body ∧ v = []
  | [], [], v, _, _, h => by simpa using h.symm
  | [], b :: bs, v, _, hb, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hb
  | c :: cs, [], v, hc, _, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hc
  | c :: cs, b :: bs, v, hc, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := strip_end (fun h' => hc (List.mem_cons_of_mem _ h'))
      (fun h' => hb (List.mem_cons_of_mem _ h')) h
    exact ⟨by rw [h1], h2⟩

/-- A word of the form `\x02 body \x03` found in the marked string of a plain `cs` is all of
it. -/
theorem marked_eq {cs body u v : List Char} (hcs : ∀ c ∈ cs, plainChar c = true)
    (hbody : '\x02' ∉ body ∧ '\x03' ∉ body)
    (h : FindBridge.markL cs = u ++ ('\x02' :: (body ++ ['\x03'])) ++ v) : cs = body := by
  have h2 : '\x02' ∉ cs := fun hm => by have := hcs _ hm; simp [plainChar] at this
  have h3 : '\x03' ∉ cs := fun hm => by have := hcs _ hm; simp [plainChar] at this
  simp only [FindBridge.markL] at h
  cases u with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and,
      List.append_assoc, List.singleton_append] at h
    exact (strip_end h3 hbody.2 h).1
  | cons x u =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : '\x02' ∈ cs ++ ['\x03'] := by rw [h]; simp
    simp only [List.mem_append, List.mem_singleton] at this
    rcases this with h' | h'
    · exact absurd h' h2
    · cases h'

/-! ## Renderings determine paths -/

/-- No space in a string. -/
def NoSp (s : String) : Prop := ' ' ∉ s.toList

theorem noSp_append {a b : String} (ha : NoSp a) (hb : NoSp b) : NoSp (a ++ b) := by
  unfold NoSp at *; rw [String.toList_append, List.mem_append]; exact fun h => h.elim ha hb

theorem digit_of_repr {n : Nat} {c : Char} (hc : c ∈ (toString n).toList) : c.isDigit = true := by
  have hc' : c ∈ (Nat.repr n).toList := hc
  rw [Nat.toList_repr] at hc'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc'

theorem noSp_repr (n : Nat) : NoSp (toString n) := by
  intro hc
  have hd := digit_of_repr hc
  simp [Char.isDigit] at hd

theorem noSp_intercalate_comma : ∀ {l : List String}, (∀ x ∈ l, NoSp x) → NoSp (",".intercalate l)
  | [], _ => by simp [NoSp]
  | [x], h => by simpa using h x (by simp)
  | x :: y :: l, h => by
    rw [String.intercalate_cons_cons]
    exact noSp_append (noSp_append (h x (by simp)) (by simp [NoSp]))
      (noSp_intercalate_comma (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem noSp_asSet (s : AsSet) : NoSp s.toString := by
  have hbody : NoSp (",".intercalate (s.asns.toList.map toString)) :=
    noSp_intercalate_comma (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨n, _, rfl⟩ := hy; exact noSp_repr n)
  unfold AsSet.toString
  split
  · exact hbody
  all_goals exact noSp_append (noSp_append (by simp [NoSp]) hbody) (by simp [NoSp])

theorem intercalate_inj {l1 l2 : List String} (h1 : ∀ s ∈ l1, NoSp s) (h2 : ∀ s ∈ l2, NoSp s)
    (hn1 : l1 ≠ []) (hn2 : l2 ≠ []) (h : " ".intercalate l1 = " ".intercalate l2) : l1 = l2 := by
  have e1 := String.toList_split_intercalate (c := ' ') h1
  have e2 := String.toList_split_intercalate (c := ' ') h2
  have hs : String.singleton ' ' = " " := rfl
  rw [hs] at e1 e2
  rw [h] at e1
  simp only [hn1, hn2, if_false] at e1 e2
  exact e1.symm.trans e2

theorem repr_ne_empty (n : Nat) : toString n ≠ "" := Nat.repr_ne_empty

/-- The first character of a number's decimal string is a digit. -/
theorem repr_head (n : Nat) : ∃ c t, (toString n).toList = c :: t ∧ c.isDigit = true := by
  cases h : (toString n).toList with
  | nil => exact absurd (String.toList_eq_nil_iff.mp h) (repr_ne_empty n)
  | cons c t =>
    refine ⟨c, t, rfl, ?_⟩
    exact digit_of_repr (by rw [h]; simp)

theorem asSet_of_toString {s : AsSet} {n : Nat} (h : s.toString = toString n) : s = AsSet.single n := by
  obtain ⟨c, t, hct, hd⟩ := repr_head n
  obtain ⟨asns, conf⟩ := s
  have hbr : ∀ (o cl : String) (b : String), o.toList = [o.toList.head!] →
      o.toList.head!.isDigit = false → o ++ b ++ cl = toString n → False := by
    intro o cl b ho hnd heq
    have := congrArg String.toList heq
    rw [hct, String.toList_append, String.toList_append, ho] at this
    simp only [List.cons_append, List.cons.injEq] at this
    rw [← this.1] at hd
    rw [hd] at hnd
    cases hnd
  unfold AsSet.toString at h
  cases conf <;> by_cases hsz : asns.size = 1 <;> simp only [hsz] at h
  · obtain ⟨l⟩ := asns
    match l, hsz with
    | [a], _ =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
      have : a = n := Nat.repr_inj.mp h
      subst this; rfl
  · exact (hbr _ _ _ (by decide) (by decide) h).elim
  · exact (hbr _ _ _ (by decide) (by decide) h).elim
  · exact (hbr _ _ _ (by decide) (by decide) h).elim

theorem list_of_toString : ∀ (ss : List AsSet) (ns : List Nat),
    ss.map AsSet.toString = ns.map toString → ss = ns.map AsSet.single
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, n :: ns, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [asSet_of_toString h.1, list_of_toString ss ns h.2]
    rfl

/-- **A rendering made of numbers is the path of those numbers.** -/
theorem toList_of_render {p : AsPath} {ns : List Nat} (hns : ns ≠ [])
    (h : p.render = " ".intercalate (ns.map toString)) : p.toList = ns.map AsSet.single := by
  have hp : p.toList ≠ [] := by
    intro hp
    have : p.render = "" := by simp [AsPath.render, hp]
    rw [this] at h
    obtain ⟨n, ns', rfl⟩ := List.exists_cons_of_ne_nil hns
    cases ns' with
    | nil =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
      exact repr_ne_empty n h.symm
    | cons m ms =>
      rw [List.map_cons, List.map_cons, String.intercalate_cons_cons] at h
      have h' := congrArg String.toList h
      simp only [String.toList_append] at h'
      obtain ⟨c, t, hct, _⟩ := repr_head n
      rw [hct] at h'
      simp at h'
  have e := intercalate_inj (l1 := p.toList.map toString) (l2 := ns.map toString)
    (by intro s hs; simp only [List.mem_map] at hs; obtain ⟨a, _, rfl⟩ := hs; exact noSp_asSet a)
    (by intro s hs; simp only [List.mem_map] at hs; obtain ⟨a, _, rfl⟩ := hs; exact noSp_repr a)
    (by simpa using hp) (by simpa using hns) h
  exact list_of_toString _ _ e

/-! ## The check on the words -/

/-- A list of tiers that climbs then descends, decided. -/
def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upDown_of_B {l : List Nat} (h : upDownB l = true) : FatTree.UpThenDown l := by
  simp only [upDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, -, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

/-- The AS numbers of the fat tree's routers that paths to the destination may hold, with their
tiers: the aggregation routers, the cores, and `edge0_0`. -/
def tierMap : List (Nat × Nat) :=
  (List.range 20).flatMap (fun p => (List.range 10).map fun i => (4200000100 + 1000 * p + i, 1)) ++
    (List.range 100).map (fun c => (4200100000 + c, 2)) ++ [(4200000200, 0)]

/-- The numbers of a rendering (not trusted: the check renders them again). -/
def parseNums (body : List Char) : List Nat :=
  ((String.ofList body).splitOn " ").map String.toNat!

/-- A word of a path regex: between the markers, the rendering of AS numbers of `tierMap`
whose tiers, followed by `tHost`, climb then descend. -/
def wordOk (tHost : Nat) (w : List Char) : Bool :=
  w.head? == some '\x02' && w.getLast? == some '\x03' &&
    (let body := (w.drop 1).dropLast
     !body.contains '\x02' && !body.contains '\x03' &&
      (let ns := parseNums body
       !ns.isEmpty && (" ".intercalate (ns.map toString)).toList == body &&
        match ns.reverse.mapM (fun n => tierMap.lookup n) with
        | some ts => upDownB (ts ++ [tHost])
        | none => false))

/-- The check of a path regex. -/
def reOk (re : Regex) (tHost : Nat) : Bool :=
  re.dropEmpty.repFree && re.dropEmpty.anchorsSafe &&
    match Re.words re.dropEmpty.toRe with
    | some W => W.all (wordOk tHost)
    | none => false

theorem mapM_of_lookup {f : Nat → Option Nat} (hf : ∀ n t, tierMap.lookup n = some t → f n = some t) :
    ∀ (ns : List Nat) (ts : List Nat), ns.mapM (fun n => tierMap.lookup n) = some ts →
      ns.mapM f = some ts
  | [], ts, h => by simpa using h
  | n :: ns, ts, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h ⊢
    cases hn : tierMap.lookup n with
    | none => simp [hn] at h
    | some t =>
      cases hns : ns.mapM (fun n => tierMap.lookup n) with
      | none => simp [hn, hns] at h
      | some ts' =>
        simp only [hn, hns, Option.bind_some, Option.some.injEq] at h
        rw [hf n t hn, mapM_of_lookup hf ns ts' hns]
        simp [h]

theorem mapM_single {f : AsSet → Option Nat} {g : Nat → Option Nat}
    (hf : ∀ a, f (AsSet.single a) = g a) (ns : List Nat) :
    (ns.map AsSet.single).reverse.mapM f = ns.reverse.mapM g := by
  rw [← List.map_reverse]
  induction ns.reverse with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.mapM_cons, hf, ih]

theorem word_shape {w : List Char} {a b : Char} (hab : a ≠ b) (ha : w.head? = some a)
    (hb : w.getLast? = some b) : w = a :: ((w.drop 1).dropLast ++ [b]) := by
  cases w with
  | nil => simp at ha
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    cases xs with
    | nil => simp at hb; exact absurd hb hab
    | cons y ys =>
      simp only [List.drop_one, List.tail_cons]
      rw [List.getLast?_cons_cons] at hb
      obtain ⟨zs, hzs⟩ := List.getLast?_eq_some_iff.mp hb
      rw [hzs, List.dropLast_concat]

/-- **Valley-freeness from a path regex.** -/
theorem vf_of_find {N : Model.Network} (i : Fin N.size) {tHost : Nat}
    (hhost : FatTree.tier (FatTree.hostOf N i) = some tHost)
    (hmap : ∀ p ∈ tierMap, FatTree.tierOfAs N p.1 = some p.2) {re : Regex}
    (hok : reOk re tHost = true) {r : Route} (hfind : Regex.find re r.asPath.render = true) :
    FatTree.ValleyFree N i r := by
  simp only [reOk, Bool.and_eq_true] at hok
  obtain ⟨⟨hrep, hsafe⟩, hW⟩ := hok
  rw [find_iff_inRe re _ (AsPath.plain_render _) hrep hsafe] at hfind
  unfold InRe at hfind
  rw [FindBridge.toList_mark] at hfind
  simp only [findRe, Re.lang, reConcat, reAll, true_and, and_true] at hfind
  obtain ⟨u, rest, hu, w, v, rfl, hw⟩ := hfind
  split at hW
  · rename_i W hWs
    have hwW := mem_words _ W hWs w hw
    have hok := List.all_eq_true.mp hW w hwW
    simp only [wordOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_iff_mem] at hok
    obtain ⟨⟨hh, hl⟩, ⟨h2, h3⟩, ⟨hne, hren⟩, hm⟩ := hok
    generalize hbody : (List.drop 1 w).dropLast = body at h2 h3 hne hren hm
    generalize hns : parseNums body = ns at hne hren hm
    have hwshape := word_shape (by decide) hh hl
    rw [hbody] at hwshape
    have h2' : '\x02' ∉ body := by simpa [List.contains_iff_mem] using h2
    have h3' : '\x03' ∉ body := by simpa [List.contains_iff_mem] using h3
    rw [hwshape] at hu
    rw [← List.append_assoc] at hu
    have hcs := marked_eq (AsPath.plain_render r.asPath) ⟨h2', h3'⟩ hu
    rw [← hren] at hcs
    have hrender : r.asPath.render = " ".intercalate (ns.map toString) := String.toList_inj.mp hcs
    have hns0 : ns ≠ [] := by simpa using hne
    have hp := toList_of_render hns0 hrender
    split at hm
    · rename_i ts hts
      refine ⟨ts ++ [tHost], ?_, upDown_of_B hm⟩
      unfold FatTree.pathTiers
      rw [hp, mapM_single (g := FatTree.tierOfAs N) (fun a => rfl), mapM_of_lookup (fun n t h => hmap (n, t) (by obtain ⟨l1, l2, hl, -⟩ := List.lookup_eq_some_iff.mp h; rw [hl]; simp)) _ ts hts, hhost]
      rfl
    · cases hm
  · simp at hW

end FatTree.Guarded.K20.Trial
