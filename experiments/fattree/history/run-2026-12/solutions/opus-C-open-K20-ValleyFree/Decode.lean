import experiments.fattree.runs.trial.Defs

/-!
# From the regex of an interface to valley-free paths

A route of an interface has an AS path whose rendering a regex finds. This file reads the AS
path back from the rendering: every segment is a single AS (the rendering has no bracket), and
the AS numbers, written in decimal and separated by spaces, are each the AS of a router of a
given tier. Each step is an inclusion of regular languages (`Cre.incl`), checked by
evaluation; it mentions no route.
-/

namespace FatTree.Open.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-! ## Languages of tokens -/

def digitCre : Cre := .range 48 57
/-- One or more decimal digits. -/
def digitsCre : Cre := .concat digitCre (.star digitCre)
/-- Digits and spaces. -/
def dsCre : Cre := .star (.union digitCre (.word [32]))

theorem isDigit_toNat {c : Char} (h : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩

theorem star_digits : ∀ l : List Char, (∀ c ∈ l, c.isDigit = true) → Star digitCre.lang l
  | [], _ => Star.nil
  | c :: l, h => by
    have := Star.cons (p := digitCre.lang) (u := [c]) (v := l)
      ⟨c, rfl, isDigit_toNat (h c (by simp))⟩ (star_digits l fun x hx => h x (by simp [hx]))
    simpa using this

theorem lang_digits_repr (a : Nat) : digitsCre.lang (toString a).toList := by
  have hd : ∀ c ∈ (toString a).toList, c.isDigit = true := by
    intro c hc
    have hc' : c ∈ Nat.toDigits 10 a := by
      simpa [Nat.toList_repr] using hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc'
  cases hl : (toString a).toList with
  | nil =>
    exfalso
    have : toString a = "" := String.toList_inj.mp (by rw [hl]; rfl)
    exact Nat.repr_ne_empty this
  | cons c l =>
    rw [hl] at hd
    exact ⟨[c], l, rfl, ⟨c, rfl, isDigit_toNat (hd c (by simp))⟩,
      star_digits l fun x hx => hd x (by simp [hx])⟩

/-! ## Sets of AS numbers -/

/-- The decimal strings of the numbers `ks`. -/
def wordsCre : List Nat → Cre
  | [] => .none
  | k :: ks => .union (.word ((toString k).toList.map Char.toNat)) (wordsCre ks)

theorem mem_of_wordsCre : ∀ {ks : List Nat} {w : List Char}, (wordsCre ks).lang w →
    ∃ k ∈ ks, w = (toString k).toList
  | [], _, h => h.elim
  | k :: ks, w, h => by
    rcases h with h | h
    · exact ⟨k, by simp, Cre.map_toNat_inj.mp h⟩
    · obtain ⟨k', hk', rfl⟩ := mem_of_wordsCre h
      exact ⟨k', by simp [hk'], rfl⟩

set_option maxRecDepth 100000 in
/-- The AS numbers of the routers of tier `t`. -/
@[irreducible] def tierAses (t : Nat) : List Nat :=
  (List.finRange network.size).filterMap fun i =>
    if FatTree.tier (FatTree.hostOf network i) = some t then FatTree.asOf network i else none

@[irreducible] def tierCre (t : Nat) : Cre := wordsCre (tierAses t)

theorem tierCre_eq (t : Nat) : tierCre t = wordsCre (tierAses t) := by unfold tierCre; rfl

/-- Every AS of `tierAses t` is of tier `t`. -/
def tierAsesOk (t : Nat) : Bool := (tierAses t).all fun k => FatTree.tierOfAs network k == some t

theorem tierOfAs_of_lang {t a : Nat} (hok : tierAsesOk t = true)
    (h : (tierCre t).lang (toString a).toList) : FatTree.tierOfAs network a = some t := by
  rw [tierCre_eq] at h
  obtain ⟨k, hk, he⟩ := @mem_of_wordsCre (tierAses t) (toString a).toList h
  have hka : a = k := Nat.repr_inj.mp (String.toList_inj.mp he)
  subst hka
  have := List.all_eq_true.mp hok a hk
  simpa using this

/-! ## Renderings of lists of AS numbers -/

inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall2 R [] []
  | cons {a b l m} : R a b → Forall2 R l m → Forall2 R (a :: l) (b :: m)

/-- The words of `cs`, separated by spaces. -/
def seqCre : List Cre → Cre
  | [] => .word []
  | [c] => c
  | c :: cs => .concat c (.concat (.word [32]) (seqCre cs))

/-- The words of `cs`, separated by spaces, then anything. -/
def prefixCre : List Cre → Cre
  | [] => .all
  | [c] => .concat c .all
  | c :: cs => .concat c (.concat (.word [32]) (prefixCre cs))

/-- The rendering of a path of single ASes. -/
def renderAs (as : List Nat) : String := " ".intercalate (as.map toString)

theorem renderAs_cons_cons (a b : Nat) (l : List Nat) :
    renderAs (a :: b :: l) = toString a ++ " " ++ renderAs (b :: l) := by
  simp [renderAs, String.intercalate_cons_cons]

theorem lang_seq : ∀ {as : List Nat} {cs : List Cre},
    Forall2 (fun a c => c.lang (toString a).toList) as cs →
    (seqCre cs).lang (renderAs as).toList
  | [], [], _ => by simp [seqCre, renderAs, Cre.lang]
  | [a], [c], h => by
    cases h with
    | cons h _ => simpa [seqCre, renderAs] using h
  | a :: b :: as, c :: d :: cs, h => by
    cases h with
    | cons h1 h2 =>
      rw [renderAs_cons_cons]
      refine ⟨(toString a).toList, (" " ++ renderAs (b :: as)).toList, by simp, h1,
        [' '], (renderAs (b :: as)).toList, by simp, rfl, lang_seq h2⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | [_], _ :: _ :: _, h => by cases h with | cons _ h => cases h
  | _ :: _ :: _, [_], h => by cases h with | cons _ h => cases h

theorem lang_prefix : ∀ {as : List Nat} {cs : List Cre} {rest : List Nat},
    Forall2 (fun a c => c.lang (toString a).toList) as cs → cs ≠ [] →
    (prefixCre cs).lang (renderAs (as ++ rest)).toList
  | [], [], _, _, h => absurd rfl h
  | [a], [c], rest, h, _ => by
    cases h with
    | cons h _ =>
      cases rest with
      | nil => exact ⟨(toString a).toList, [], by simp [renderAs], h, trivial⟩
      | cons b rest =>
        refine ⟨(toString a).toList, (" " ++ renderAs (b :: rest)).toList, ?_, h, trivial⟩
        rw [List.singleton_append, renderAs_cons_cons]; simp
  | a :: b :: as, c :: d :: cs, rest, h, _ => by
    cases h with
    | cons h1 h2 =>
      show (prefixCre (c :: d :: cs)).lang (renderAs (a :: b :: (as ++ rest))).toList
      rw [renderAs_cons_cons]
      refine ⟨(toString a).toList, (" " ++ renderAs (b :: (as ++ rest))).toList, by simp, h1,
        [' '], (renderAs (b :: (as ++ rest))).toList, by simp, rfl, ?_⟩
      exact lang_prefix (rest := rest) h2 (by simp)
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | [_], _ :: _ :: _, _, h, _ => by cases h with | cons _ h => cases h
  | _ :: _ :: _, [_], _, h, _ => by cases h with | cons _ h => cases h

/-! ## Paths of single ASes -/

/-- A character of a rendering of single ASes: a digit or a space. -/
def DsChar (c : Char) : Prop := (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ c.toNat = 32

theorem ds_word {u : List Char} (hu : (Cre.union digitCre (.word [32])).lang u) :
    ∃ d, u = [d] ∧ DsChar d := by
  rcases hu with ⟨c', h1, h2, h3⟩ | hu
  · exact ⟨c', h1, Or.inl ⟨h2, h3⟩⟩
  · cases u with
    | nil => simp [Cre.lang] at hu
    | cons d u =>
      cases u with
      | nil => exact ⟨d, rfl, Or.inr (by simpa [Cre.lang] using hu)⟩
      | cons _ _ => simp [Cre.lang] at hu

theorem dsChars_of_star : ∀ {w : List Char}, Star (Cre.union digitCre (.word [32])).lang w →
    ∀ c ∈ w, DsChar c := by
  intro w h
  induction h with
  | nil => intro c hc; cases hc
  | cons hu _ ih =>
    intro c hc
    obtain ⟨d, hud, hd⟩ := ds_word hu
    rw [hud] at hc
    rcases List.mem_append.mp hc with hc | hc
    · simp only [List.mem_singleton] at hc; subst hc; exact hd
    · exact ih c hc

theorem single_of_dsChars (s : AsSet) (h : ∀ c ∈ s.toString.toList, DsChar c) :
    s = AsSet.single (s.asns[0]!) := by
  obtain ⟨asns, conf⟩ := s
  unfold AsSet.toString at h
  split at h
  · rename_i hc hs
    simp only at hc hs
    subst hc
    obtain ⟨l⟩ := asns
    match l, hs with
    | [a], _ => rfl
  · exact absurd (h '{' (by simp)) (by simp [DsChar])
  · exact absurd (h '(' (by simp)) (by simp [DsChar])
  · exact absurd (h '[' (by simp)) (by simp [DsChar])

theorem dsChars_of_mem {p : AsPath} (h : ∀ c ∈ p.render.toList, DsChar c) :
    ∀ s ∈ p.toList, ∀ c ∈ s.toString.toList, DsChar c := by
  intro s hs c hc
  obtain ⟨pre, post, he, -, -⟩ := String.intercalate_split (sep := " ")
    (List.mem_map_of_mem (f := toString) hs)
  apply h
  simp only [AsPath.render, he, String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by simpa using hc))

theorem eq_map_single : ∀ l : List AsSet, (∀ s ∈ l, s = AsSet.single (s.asns[0]!)) →
    ∃ as : List Nat, l = as.map AsSet.single
  | [], _ => ⟨[], rfl⟩
  | s :: l, h => by
    obtain ⟨as, has⟩ := eq_map_single l fun x hx => h x (by simp [hx])
    exact ⟨s.asns[0]! :: as, by rw [List.map_cons, ← has, ← h s (by simp)]⟩

/-- A path whose rendering has only digits and spaces is made of single ASes. -/
theorem singles_of_ds {p : AsPath} (h : ∀ c ∈ p.render.toList, DsChar c) :
    ∃ as : List Nat, p.toList = as.map AsSet.single ∧ p.render = renderAs as := by
  obtain ⟨as, has⟩ := eq_map_single p.toList fun s hs => single_of_dsChars s (dsChars_of_mem h s hs)
  refine ⟨as, has, ?_⟩
  simp [AsPath.render, renderAs, has, List.map_map, Function.comp_def, AsSet.toString_single]
  rfl

/-- The rendering of a path that the regex `R` finds is in `findCre R`'s language. -/
theorem lang_of_find_render {R : Regex} {p : AsPath} (hrep : R.dropEmpty.repFree = true)
    (hsafe : R.dropEmpty.anchorsSafe = true) (h : Regex.find R p.render = true) :
    (findCre R).lang p.render.toList :=
  (find_iff_findCre R p.render (AsPath.plain_render p) hrep hsafe).mp h

/-- A path that `R` finds, when `R` finds only digits and spaces, is made of single ASes. -/
theorem singles_of_find {R : Regex} {p : AsPath} (hrep : R.dropEmpty.repFree = true)
    (hsafe : R.dropEmpty.anchorsSafe = true) (hds : Cre.incl (findCre R) dsCre = true)
    (h : Regex.find R p.render = true) :
    ∃ as : List Nat, p.toList = as.map AsSet.single ∧
      (findCre R).lang (renderAs as).toList := by
  have hl := lang_of_find_render hrep hsafe h
  obtain ⟨as, hp, hr⟩ := singles_of_ds (dsChars_of_star (Cre.incl_sound hds _ hl))
  exact ⟨as, hp, hr ▸ hl⟩

/-! ## The tiers of the ASes -/

theorem forall2_digits : ∀ l : List Nat,
    Forall2 (fun a c => c.lang (toString a).toList) l (List.replicate l.length digitsCre)
  | [] => .nil
  | a :: l => .cons (lang_digits_repr a) (forall2_digits l)

theorem forall2_append {R : Nat → Cre → Prop} : ∀ {l₁ l₂ : List Nat} {m₁ m₂ : List Cre},
    Forall2 R l₁ m₁ → Forall2 R l₂ m₂ → Forall2 R (l₁ ++ l₂) (m₁ ++ m₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2, h => .cons h1 (forall2_append h2 h)

/-- No rendering of `n` ASes is found. -/
def checkLen (R : Regex) (n : Nat) : Bool :=
  Cre.incl (seqCre (List.replicate n digitsCre)) (.comp (findCre R))

/-- No rendering of `n` ASes or more is found. -/
def checkLong (R : Regex) (n : Nat) : Bool :=
  Cre.incl (prefixCre (List.replicate n digitsCre)) (.comp (findCre R))

/-- In a rendering of `n + 1 + m` ASes that is found, the AS after the first `n` is of tier `t`. -/
def checkPos (R : Regex) (n m t : Nat) : Bool :=
  Cre.incl (seqCre (List.replicate n digitsCre ++ .inter digitsCre (.comp (tierCre t)) ::
    List.replicate m digitsCre)) (.comp (findCre R))

theorem false_of_checkLen {R : Regex} {as : List Nat} (hc : checkLen R as.length = true)
    (h : (findCre R).lang (renderAs as).toList) : False :=
  Cre.incl_sound hc _ (lang_seq (forall2_digits as)) h

theorem false_of_checkLong {R : Regex} {as rest : List Nat} (hne : as ≠ [])
    (hc : checkLong R as.length = true) (h : (findCre R).lang (renderAs (as ++ rest)).toList) :
    False :=
  Cre.incl_sound hc _ (lang_prefix (forall2_digits as) (by cases as <;> simp_all)) h

theorem tier_of_checkPos {R : Regex} {pre post : List Nat} {a t : Nat}
    (hc : checkPos R pre.length post.length t = true) (hok : tierAsesOk t = true)
    (h : (findCre R).lang (renderAs (pre ++ a :: post)).toList) :
    FatTree.tierOfAs network a = some t := by
  apply Classical.byContradiction
  intro hn
  have ha : (Cre.inter digitsCre (.comp (tierCre t))).lang (toString a).toList :=
    ⟨lang_digits_repr a, fun hw => hn (tierOfAs_of_lang hok hw)⟩
  have hf := forall2_append (forall2_digits pre) (.cons ha (forall2_digits post))
  exact Cre.incl_sound hc _ (lang_seq hf) h

/-! ## The whole check -/

/-- A list of tiers that climbs and then descends, by computation. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : FatTree.UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, -, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

/-- What a regex `R` finds, for the router of tier `self`: no path of more than `K` ASes; a
path of `n ≤ K` ASes only if `allowed n` gives the tiers of its ASes, which then make a
valley-free path to the router. -/
def checkAll (R : Regex) (self K : Nat) (allowed : Nat → Option (List Nat)) : Bool :=
  checkLong R (K + 1) &&
  (List.range (K + 1)).all fun n =>
    match allowed n with
    | none => checkLen R n
    | some ts => ts.length == n && upThenDownB (ts.reverse ++ [self]) &&
        (List.range n).all fun j => checkPos R j (n - 1 - j) ts[j]! && tierAsesOk ts[j]!

theorem forall2_of_get {R : Nat → Nat → Prop} : ∀ {l m : List Nat}, l.length = m.length →
    (∀ j (h1 : j < l.length) (h2 : j < m.length), R l[j] m[j]) → Forall2 R l m
  | [], [], _, _ => .nil
  | a :: l, b :: m, hl, h => .cons (h 0 (by simp) (by simp))
      (forall2_of_get (by simpa using hl) fun j h1 h2 => h (j + 1) (by simpa using h1) (by simpa using h2))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem forall2_append' {α β : Type} {R : α → β → Prop} : ∀ {l₁ l₂ : List α} {m₁ m₂ : List β},
    Forall2 R l₁ m₁ → Forall2 R l₂ m₂ → Forall2 R (l₁ ++ l₂) (m₁ ++ m₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2, h => .cons h1 (forall2_append' h2 h)

theorem forall2_reverse {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β},
    Forall2 R l m → Forall2 R l.reverse m.reverse
  | _, _, .nil => .nil
  | _, _, .cons h hs => by
    simp only [List.reverse_cons]
    exact forall2_append' (forall2_reverse hs) (.cons h .nil)

theorem mapM_of_forall2 {α β : Type} {f : α → Option β} : ∀ {l : List α} {m : List β},
    Forall2 (fun a b => f a = some b) l m → l.mapM f = some m
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp [List.mapM_cons, h, mapM_of_forall2 hs]

theorem forall2_map {α β γ : Type} {R : α → β → Prop} {R' : γ → β → Prop} {f : α → γ} :
    ∀ {l : List α} {m : List β}, Forall2 R l m → (∀ a b, R a b → R' (f a) b) →
      Forall2 R' (l.map f) m
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hf => .cons (hf _ _ h) (forall2_map hs hf)

theorem decode {R : Regex} {self K : Nat} {allowed : Nat → Option (List Nat)}
    (hc : checkAll R self K allowed = true) {as : List Nat}
    (h : (findCre R).lang (renderAs as).toList) :
    ∃ ts, Forall2 (fun a t => FatTree.tierOfAs network a = some t) as ts ∧
      FatTree.UpThenDown (ts.reverse ++ [self]) := by
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hlong, hc⟩ := hc
  by_cases hK : as.length ≤ K
  · have hn := hc as.length (by omega)
    split at hn
    · exact (false_of_checkLen hn h).elim
    · rename_i ts hts
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hn
      obtain ⟨⟨hlen, hud⟩, hpos⟩ := hn
      refine ⟨ts, forall2_of_get hlen.symm fun j h1 h2 => ?_, upThenDown_of hud⟩
      obtain ⟨hp, hok⟩ := hpos j h1
      have hsplit : as = as.take j ++ as[j] :: as.drop (j + 1) := by
        rw [← List.drop_eq_getElem_cons h1, List.take_append_drop]
      have hl1 : (as.take j).length = j := by simp; omega
      have hl2 : (as.drop (j + 1)).length = as.length - 1 - j := by simp; omega
      rw [hsplit] at h
      have hp' : checkPos R (as.take j).length (as.drop (j + 1)).length ts[j]! = true := by
        rw [hl1, hl2]; exact hp
      have := tier_of_checkPos hp' hok h
      simpa [List.getElem!_eq_getElem?_getD, h2] using this
  · exfalso
    have hsplit : as = as.take (K + 1) ++ as.drop (K + 1) := (List.take_append_drop _ _).symm
    have hl : (as.take (K + 1)).length = K + 1 := by simp; omega
    rw [hsplit] at h
    rw [← hl] at hlong
    exact false_of_checkLong (by intro he; rw [he] at hl; simp at hl) hlong h

/-- **Valley-free routes from the regex of an interface.** -/
theorem valleyFree_of_find {R : Regex} {self K : Nat} {allowed : Nat → Option (List Nat)}
    (hrep : R.dropEmpty.repFree = true) (hsafe : R.dropEmpty.anchorsSafe = true)
    (hds : Cre.incl (findCre R) dsCre = true) (hc : checkAll R self K allowed = true)
    {i : Fin network.size} (hself : FatTree.tier (FatTree.hostOf network i) = some self)
    {r : Route} (h : Regex.find R r.asPath.render = true) : FatTree.ValleyFree network i r := by
  obtain ⟨as, hp, hl⟩ := singles_of_find hrep hsafe hds h
  obtain ⟨ts, hts, hud⟩ := decode hc hl
  refine ⟨ts.reverse ++ [self], ?_, hud⟩
  have hm : ∀ f : AsSet → Option Nat, (∀ a, f (AsSet.single a) = FatTree.tierOfAs network a) →
      r.asPath.toList.reverse.mapM f = some ts.reverse := by
    intro f hf
    rw [hp, ← List.map_reverse]
    exact mapM_of_forall2 (forall2_map (forall2_reverse hts) fun a b h => by rw [hf]; exact h)
  unfold FatTree.pathTiers
  rw [hm]
  rotate_left
  · intro a; rfl
  simp [hself]

end FatTree.Open.K20.Proof
