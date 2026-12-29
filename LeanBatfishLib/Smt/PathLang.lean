import LeanBatfishLib.Smt.AsPaths
import LeanBatfishLib.Smt.FindBridge

/-!
# Languages of rendered AS paths, from facts about their AS numbers

A property says of an AS path what its AS numbers are: "all below 4200000000", "the first is
64500". The solver reads the path's rendering, a string. This file goes from one to the other, with
languages written as `Re` (`InRe (AsPath.render p) r.lang` is a condition the solver reads; `r` may be
any closed term, which the lowering evaluates):

* `Re.lessThan n`: the decimal strings of the positive numbers below `n` (`inRe_lessThan`);
* `Re.path first rest`: the renderings of paths of single ASes, the first in `first` and the others
  in `rest` (`inRe_path`);
* `Re.avoids L`: the renderings, also with AS sets, in which no AS number is in `L`
  (`inRe_avoids`), for a language `L` of digits, such as the AS numbers of a network.
-/

namespace LeanBatfish.Smt

open LeanBatfish

/-! ## Decimal strings of numbers below a bound -/

/-- One of the digits `lo` to `hi`. -/
def Re.digits (lo hi : Nat) : Re :=
  .range (String.singleton (Nat.digitChar lo)) (String.singleton (Nat.digitChar hi))

/-- `n` digits. -/
def Re.anyDigits : Nat → Re
  | 0 => .str ""
  | n + 1 => .concat (.digits 0 9) (anyDigits n)

/-- The strings of as many digits as `ds` whose value is less than that of the digits `ds`. -/
def Re.lessDigits : List Nat → Re
  | [] => .none
  | d :: ds =>
    let same := .concat (.digits d d) (lessDigits ds)
    if d = 0 then same else .union (.concat (.digits 0 (d - 1)) (anyDigits ds.length)) same

/-- The strings of 1 to `n` digits. -/
def Re.upToDigits : Nat → Re
  | 0 => .none
  | n + 1 => .concat (.digits 0 9) (.union (.str "") (upToDigits n))

/-- The decimal strings of the positive numbers below `n`. -/
def Re.lessThan (n : Nat) : Re :=
  let ds := (Nat.toDigits 10 n).map fun c => c.toNat - 48
  .inter (.concat (.digits 1 9) (.star (.digits 0 9))) (.union (upToDigits (ds.length - 1)) (lessDigits ds))

/-- The renderings of AS paths of single ASes: the first AS in `first`, the others in `rest`. -/
def Re.path (first rest : Re) : Re := .concat first (.star (.concat (.str " ") rest))

/-- The characters around AS numbers in a rendering. -/
def Re.delim : Re :=
  .union (.str " ") (.union (.str ",") (.union (.str "{") (.union (.str "}")
    (.union (.str "(") (.union (.str ")") (.union (.str "[") (.str "]")))))))

/-- The renderings that hold a string of `L` between delimiters. -/
def Re.holds (L : Re) : Re :=
  .concat (.union (.str "") (.concat .all .delim)) (.concat L (.union (.str "") (.concat .delim .all)))

/-- The renderings in which no AS number is in `L`. -/
def Re.avoids (L : Re) : Re := .comp (.holds L)

theorem digitChar_toNat : ∀ {d : Nat}, d < 10 → (Nat.digitChar d).toNat = 48 + d := by
  intro d hd
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;> first | rfl | omega

theorem inRe_digits {lo hi : Nat} {c : Char} (h1 : 48 + lo ≤ c.toNat) (h2 : c.toNat ≤ 48 + hi)
    (h : hi < 10) : (Re.digits lo hi).lang [c] := by
  have hle : lo < 10 := by omega
  refine ⟨Nat.digitChar lo, Nat.digitChar hi, c, by simp, by simp,
    rfl, ?_, ?_⟩ <;>
    rw [Char.le_def, UInt32.le_iff_toNat_le] <;> simp only [Char.toNat_val]
  · rw [digitChar_toNat hle]; exact h1
  · rw [digitChar_toNat h]; exact h2

theorem digit_bounds {c : Char} (h : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
  Char.isDigit_iff_toNat.mp h

theorem inRe_anyDigits : ∀ {w : List Char}, (∀ c ∈ w, c.isDigit = true) →
    (Re.anyDigits w.length).lang w
  | [], _ => rfl
  | c :: w, h => by
    have hc := digit_bounds (h c (by simp))
    exact ⟨[c], w, rfl, inRe_digits (by omega) (by omega) (by omega),
      inRe_anyDigits fun d hd => h d (by simp [hd])⟩

theorem inRe_upToDigits : ∀ {w : List Char} {n : Nat}, (∀ c ∈ w, c.isDigit = true) → 0 < w.length →
    w.length ≤ n → (Re.upToDigits n).lang w
  | [], _, _, h0, _ => by simp at h0
  | _ :: _, 0, _, _, hn => by simp at hn
  | c :: w, n + 1, h, _, hn => by
    have hc := digit_bounds (h c (by simp))
    refine ⟨[c], w, rfl, inRe_digits (by omega) (by omega) (by omega), ?_⟩
    cases w with
    | nil => exact .inl rfl
    | cons d w =>
      exact .inr (inRe_upToDigits (fun x hx => h x (List.mem_cons_of_mem c hx)) (by simp)
        (by simpa using hn))

/-- The value of a string of decimal digits. -/
def digitsVal : List Char → Nat
  | [] => 0
  | c :: w => (c.toNat - 48) * 10 ^ w.length + digitsVal w

theorem digitsVal_lt : ∀ {w : List Char}, (∀ c ∈ w, c.isDigit = true) → digitsVal w < 10 ^ w.length
  | [], _ => by simp [digitsVal]
  | c :: w, h => by
    have hc := digit_bounds (h c (by simp))
    have ih := digitsVal_lt fun d hd => h d (List.mem_cons_of_mem c hd)
    have : (c.toNat - 48) * 10 ^ w.length ≤ 9 * 10 ^ w.length := Nat.mul_le_mul_right _ (by omega)
    simp only [digitsVal, List.length_cons, Nat.pow_succ]
    omega

theorem ofDigitChars_eq : ∀ {w : List Char}, (∀ c ∈ w, c.isDigit = true) →
    Nat.ofDigitChars 10 w 0 = digitsVal w
  | [], _ => rfl
  | c :: w, h => by
    have ih := ofDigitChars_eq fun d hd => h d (List.mem_cons_of_mem c hd)
    rw [Nat.ofDigitChars_cons, Nat.ofDigitChars_eq_ofDigitChars_zero, ih, digitsVal]
    simp [Nat.mul_comm]

/-- Strings as long as each other compare as their values. -/
theorem inRe_lessDigits : ∀ {w v : List Char}, w.length = v.length →
    (∀ c ∈ w, c.isDigit = true) → (∀ c ∈ v, c.isDigit = true) → digitsVal w < digitsVal v →
    (Re.lessDigits (v.map fun c => c.toNat - 48)).lang w
  | [], [], _, _, _, h => by simp [digitsVal] at h
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | c :: w, d :: v, hl, hw, hv, h => by
    have hl' : w.length = v.length := by simpa using hl
    have hc := digit_bounds (hw c (by simp))
    have hd := digit_bounds (hv d (by simp))
    have hw' : ∀ x ∈ w, x.isDigit = true := fun x hx => hw x (List.mem_cons_of_mem c hx)
    have hv' : ∀ x ∈ v, x.isDigit = true := fun x hx => hv x (List.mem_cons_of_mem d hx)
    have bw := digitsVal_lt hw'
    have bv := digitsVal_lt hv'
    simp only [digitsVal, hl'] at h
    rw [hl'] at bw
    have hsame : c.toNat = d.toNat → (Re.concat (.digits (d.toNat - 48) (d.toNat - 48))
        (.lessDigits (v.map fun c => c.toNat - 48))).lang (c :: w) := fun he =>
      ⟨[c], w, rfl, inRe_digits (by omega) (by omega) (by omega),
        inRe_lessDigits hl' hw' hv' (by rw [he] at h; omega)⟩
    have hle : c.toNat ≤ d.toNat := by
      apply Nat.le_of_not_lt
      intro hlt
      have : (d.toNat - 48 + 1) * 10 ^ v.length ≤ (c.toNat - 48) * 10 ^ v.length :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this
      omega
    simp only [List.map_cons, Re.lessDigits, List.length_map]
    split
    · exact hsame (by omega)
    · rcases Nat.lt_or_eq_of_le hle with hlt | he
      · refine .inl ⟨[c], w, rfl, inRe_digits (by omega) (by omega) (by omega), ?_⟩
        rw [← hl']; exact inRe_anyDigits hw'
      · exact .inr (hsame he)

theorem star_digits : ∀ {w : List Char}, (∀ c ∈ w, c.isDigit = true) →
    Star (Re.digits 0 9).lang w
  | [], _ => .nil
  | c :: w, h => by
    have hc := digit_bounds (h c (by simp))
    exact .cons (u := [c]) (inRe_digits (by omega) (by omega) (by omega))
      (star_digits fun d hd => h d (List.mem_cons_of_mem c hd))

theorem toString_toList (a : Nat) : (toString a).toList = Nat.toDigits 10 a := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]

theorem isDigit_toDigits (a : Nat) : ∀ c ∈ Nat.toDigits 10 a, c.isDigit = true :=
  fun _ hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem digitsVal_toDigits (a : Nat) : digitsVal (Nat.toDigits 10 a) = a := by
  rw [← ofDigitChars_eq (isDigit_toDigits a), Nat.ofDigitChars_ten_toDigits]

/-- The decimal string of a positive number does not start with 0. -/
theorem toDigits_head : ∀ (a : Nat), 0 < a →
    ∃ c w, Nat.toDigits 10 a = c :: w ∧ 49 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro h
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i hlt
      exact ⟨_, [], rfl, by rw [digitChar_toNat hlt]; omega, by rw [digitChar_toNat hlt]; omega⟩
    · obtain ⟨c, w, hw, h1, h2⟩ := ih (a / 10) (by omega) (by omega)
      exact ⟨c, w ++ [Nat.digitChar (a % 10)], by rw [hw]; rfl, h1, h2⟩

/-- **The decimal string of a positive number below `n`.** -/
theorem inRe_lessThan {a n : Nat} (h0 : 0 < a) (h : a < n) :
    InRe (toString a) (Re.lessThan n).lang := by
  unfold InRe
  rw [toString_toList]
  have ha := isDigit_toDigits a
  have hn := isDigit_toDigits n
  refine ⟨?_, ?_⟩
  · obtain ⟨c, w, hw, h1, h2⟩ := toDigits_head a h0
    rw [hw] at ha ⊢
    exact ⟨[c], w, rfl, inRe_digits (by omega) (by omega) (by omega),
      star_digits fun d hd => ha d (List.mem_cons_of_mem c hd)⟩
  · have hpos : 0 < (Nat.toDigits 10 a).length := Nat.length_toDigits_pos
    have hlen : (Nat.toDigits 10 a).length ≤ (Nat.toDigits 10 n).length := by
      have hnpos : 0 < (Nat.toDigits 10 n).length := Nat.length_toDigits_pos
      rw [Nat.length_toDigits_le_iff (by decide) hnpos]
      have := digitsVal_lt hn
      rw [digitsVal_toDigits] at this
      omega
    rcases Nat.lt_or_eq_of_le hlen with hlt | he
    · exact .inl (inRe_upToDigits ha hpos (by simp only [List.length_map]; omega))
    · exact .inr (inRe_lessDigits he ha hn (by rw [digitsVal_toDigits, digitsVal_toDigits]; exact h))

/-! ## Paths of single ASes -/

/-- **The rendering of a path of single ASes**, from its AS numbers. -/
theorem inRe_path {a : Nat} {as : List Nat} {first rest : Re} (ha : InRe (toString a) first.lang)
    (has : ∀ b ∈ as, InRe (toString b) rest.lang) :
    InRe (AsPath.render ((a :: as).map AsSet.single).toArray) (Re.path first rest).lang := by
  have key : ∀ (as : List Nat), (∀ b ∈ as, InRe (toString b) rest.lang) → ∀ a : Nat,
      ∃ w, (AsPath.render ((a :: as).map AsSet.single).toArray).toList = (toString a).toList ++ w ∧
        Star (reConcat (reStr " ") rest.lang) w := by
    intro as
    induction as with
    | nil =>
      intro _ a
      exact ⟨[], by simp [AsPath.render, AsSet.toString_single], .nil⟩
    | cons b bs ih =>
      intro h a
      obtain ⟨w, hw, hs⟩ := ih (fun c hc => h c (List.mem_cons_of_mem b hc)) b
      refine ⟨(" ".toList ++ (toString b).toList) ++ w, ?_, .cons ⟨_, _, rfl, rfl, h b (by simp)⟩ hs⟩
      have : AsPath.render ((a :: b :: bs).map AsSet.single).toArray =
          toString a ++ " " ++ AsPath.render ((b :: bs).map AsSet.single).toArray := by
        simp [AsPath.render, AsSet.toString_single, String.intercalate_cons_cons]
      rw [this, String.toList_append, String.toList_append, hw]
      simp [List.append_assoc]
  obtain ⟨w, hw, hs⟩ := key as has a
  unfold InRe
  rw [hw]
  exact ⟨_, _, rfl, ha, hs⟩

/-! ## The runs of digits of a rendering -/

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


theorem delim_char {w : List Char} (h : Re.delim.lang w) : ∃ c, w = [c] ∧ c.isDigit = false := by
  simp only [Re.delim, Re.lang, reUnion, reStr] at h
  rcases h with h | h | h | h | h | h | h | h <;> exact ⟨_, h, by decide⟩

/-- **The rendering of a path in which no AS number is in `L`**, a language of digits. -/
theorem inRe_avoids {p : AsPath} {L : Re} (hL : ∀ w, L.lang w → w ≠ [] ∧ ∀ c ∈ w, c.isDigit = true)
    (h : ∀ s ∈ p, ∀ a ∈ s.asns, ¬ InRe (toString a) L.lang) :
    InRe (AsPath.render p) (Re.avoids L).lang := by
  rintro ⟨pre, _, hw, hpre, f, post, rfl, hf, hpost⟩
  obtain ⟨hne, hdig⟩ := hL f hf
  obtain ⟨seg, hseg, a, ha, hstr⟩ := runs_render p pre f post (by rw [hw, List.append_assoc]) hne hdig
    (by
      intro x hx
      rcases hpre with hpre | ⟨y, z, rfl, _, hz⟩
      · simp only [Re.lang, reStr] at hpre; subst hpre; simp at hx
      · obtain ⟨c, rfl, hc⟩ := delim_char hz
        simp at hx; rw [← hx]; exact hc)
    (by
      intro x hx
      rcases hpost with hpost | ⟨y, z, rfl, hy, _⟩
      · simp only [Re.lang, reStr] at hpost; subst hpost; simp at hx
      · obtain ⟨c, rfl, hc⟩ := delim_char hy
        simp at hx; rw [← hx]; exact hc)
  exact h seg hseg a ha (by unfold InRe; rw [hstr]; exact hf)

/-! ## Loop checks

A loop check that holds (`Bgp.AsPath.containsAs`) puts the AS between delimiters in the rendering.
`render_of_containsAs` says so with a word equation, about which string solvers decide little;
`inRe_of_containsAs` says it as a regular membership, when the AS is a literal or a number whose decimal
string is one of a set. -/

/-- **A path that contains an AS**, whose decimal string is in `S`, holds a string of `S`. -/
theorem inRe_of_containsAs {p : AsPath} {a : Nat} {S : Re} (hS : InRe (toString a) S.lang)
    (h : Bgp.AsPath.containsAs p a = true) : InRe (AsPath.render p) (Re.holds S).lang := by
  obtain ⟨pre, post, he, hpre, hpost⟩ := AsPath.render_of_containsAs h
  unfold InRe
  rw [he, String.append_assoc, String.toList_append, String.toList_append]
  refine ⟨_, _, rfl, ?_, _, _, rfl, hS, ?_⟩
  · rcases hpre with rfl | ⟨q, hq⟩
    · exact .inl rfl
    · refine .inr ?_
      rcases hq with h | h | h | h | h <;> subst h <;> rw [String.toList_append] <;>
        refine ⟨_, _, rfl, trivial, ?_⟩ <;> simp [Re.delim, Re.lang, reUnion, reStr]
  · rcases hpost with rfl | ⟨q, hq⟩
    · exact .inl rfl
    · refine .inr ?_
      rcases hq with h | h | h | h | h <;> subst h <;> rw [String.toList_append] <;>
        refine ⟨_, _, rfl, ?_, trivial⟩ <;> simp [Re.delim, Re.lang, reUnion, reStr]

/-- The regex between the anchors of `^(...)$`, such as `link_classes` writes for the values of a
number; everything, for other regexes. -/
def setRe (r : Regex) : Re :=
  match r.dropEmpty with
  | .seq .start (.seq m .finish) => m.toRe
  | _ => .all

/-- The bridge from `Regex.find` applies to `r`. -/
def setOk (r : Regex) : Bool := r.dropEmpty.repFree && r.dropEmpty.anchorsSafe

/-- What `^(...)$` finds is in the language between the anchors. -/
theorem inRe_setRe {r : Regex} (hr : setOk r = true) {s : String} (hs : Plain s)
    (h : Regex.find r s = true) : InRe s (setRe r).lang := by
  simp only [setOk, Bool.and_eq_true] at hr
  have h := (find_iff_inRe r s hs hr.1 hr.2).mp h
  unfold setRe
  split
  · rename_i m hm
    rw [hm] at h
    obtain ⟨u, _, he, _, _, v, rfl, ⟨x, _, rfl, hx, w, y, rfl, hw, hy⟩, _⟩ := h
    simp only [Regex.toRe, Re.lang, reStr] at hx hy
    subst hx; subst hy
    have hmark : (mark s).toList = '\x02' :: (s.toList ++ ['\x03']) := by
      simp [mark, startMarkStr, finishMarkStr]
    rw [hmark] at he
    simp only [startMarkStr, finishMarkStr] at he
    have h2 : '\x02' ∉ s.toList := fun hc => by have := hs _ hc; revert this; decide
    have h3 : '\x03' ∉ s.toList := fun hc => by have := hs _ hc; revert this; decide
    unfold InRe
    cases u with
    | cons c u =>
      simp at he
      have : '\x02' ∈ s.toList ++ ['\x03'] := by rw [he.2]; simp
      simp at this; exact absurd this h2
    | nil =>
      simp at he
      rcases List.eq_nil_or_concat v with rfl | ⟨v', c, rfl⟩
      · have := List.append_inj_left' he (by simp)
        rw [this]; exact hw
      · have h' : s.toList ++ ['\x03'] = (w ++ '\x03' :: v') ++ [c] := by simpa using he
        have := List.append_inj_left' h' rfl
        exact absurd (by rw [this]; simp) h3
  · trivial

/-- The decimal string of a literal number. -/
theorem inRe_literal {a : Nat} {s : String} (h : (toString a == s) = true) :
    InRe (toString a) (Re.str s).lang := by
  have : toString a = s := by simpa using h
  unfold InRe
  rw [this]
  rfl

end LeanBatfish.Smt
