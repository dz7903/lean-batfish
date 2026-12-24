import experiments.fattree.runs.trial.Defs
import LeanBatfishLib.Smt.Regular

/-!
# The shortest routes of edge routers are valley-free

A shortest route's AS path renders in a shape (`reS2`, `reS4`). The solver splits the rendering
into the strings of the ASes; each AS is then a router of a given tier, by the language of its
regex: a finite set of strings, checked by computation (`Cre.incl`, no route involved).
-/

namespace FatTree.PlainVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

def reSpace : Regex := re% " "
def reAp : Regex := re% "^42000(0[1-9]|[1-3][0-9])1[01][0-9]$"
def reC : Regex := re% "^4200100[0-3][0-9][0-9]$"

/-! ## The strings of numbers -/

def digitCre : Cre := .range 48 57
def digitsCre : Cre := .concat digitCre (.star digitCre)

theorem star_digits : ∀ cs : List Char, (∀ c ∈ cs, c.isDigit = true) → Star digitCre.lang cs
  | [], _ => Star.nil
  | c :: cs, h => by
    have hd := h c (by simp)
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨h1, h2⟩ := hd
    have h1' : 48 ≤ c.toNat := h1
    have h2' : c.toNat ≤ 57 := h2
    have := Star.cons (p := digitCre.lang) (u := [c]) (v := cs) ⟨c, rfl, h1', h2'⟩
      (star_digits cs fun x hx => h x (by simp [hx]))
    simpa using this

theorem digitsCre_repr (a : Nat) : digitsCre.lang (toString a).toList := by
  show reConcat digitCre.lang (reStar digitCre.lang) (Nat.repr a).toList
  rw [Nat.toList_repr]
  have hd : ∀ c ∈ Nat.toDigits 10 a, c.isDigit = true := fun c hc =>
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  cases h : Nat.toDigits 10 a with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons c cs =>
    rw [h] at hd
    refine ⟨[c], cs, rfl, ?_, star_digits cs fun x hx => hd x (by simp [hx])⟩
    have hc := hd c (by simp)
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨c, rfl, hc.1, hc.2⟩

theorem find_space (a : Nat) : Regex.find reSpace (toString a) = false := by
  have hincl : Cre.incl digitsCre (Cre.mkComp (findCre reSpace)) = true := by native_decide
  have h := (Cre.lang_mkComp_iff _ _).mp (Cre.incl_sound hincl _ (digitsCre_repr a))
  cases hf : Regex.find reSpace (toString a) with
  | false => rfl
  | true =>
    exact absurd ((find_iff_findCre reSpace _ (plain_repr a) (by native_decide) (by native_decide)).mp hf) h

/-- The regex of a finite set of numbers, written in decimal. -/
def wordsCre : List Nat → Cre
  | [] => .none
  | n :: ns => .union (.word ((toString n).toList.map Char.toNat)) (wordsCre ns)

theorem wordsCre_lang : ∀ (ns : List Nat) (a : Nat), (wordsCre ns).lang (toString a).toList →
    a ∈ ns
  | [], _, h => h.elim
  | n :: ns, a, h => by
    rcases h with h | h
    · have : (toString a).toList = (toString n).toList := Cre.map_toNat_inj.mp h
      have : toString a = toString n := String.toList_inj.mp this
      have : a = n := Nat.repr_inj.mp this
      simp [this]
    · exact List.mem_cons_of_mem _ (wordsCre_lang ns a h)

/-- A number whose decimal string a regex finds is one of `ns`, when the regex's language is
among their strings. -/
theorem mem_of_find {r : Regex} {ns : List Nat} (hrep : r.dropEmpty.repFree = true)
    (hsafe : r.dropEmpty.anchorsSafe = true) (hincl : Cre.incl (findCre r) (wordsCre ns) = true)
    {a : Nat} (h : Regex.find r (toString a) = true) : a ∈ ns :=
  wordsCre_lang ns a (Cre.incl_sound hincl _
    ((find_iff_findCre r _ (plain_repr a) hrep hsafe).mp h))

/-! ## The ASes of the tiers -/

def asA0 : List Nat := (List.range 20).map (4200000100 + ·)
def asAp : List Nat := (List.range 39).flatMap fun p =>
  (List.range 20).map fun i => 4200000000 + 1000 * (p + 1) + 100 + i
def asC : List Nat := (List.range 400).map (4200100000 + ·)

theorem mem_asA0 {a : Nat} (h : Regex.find reA0 (toString a) = true) : a ∈ asA0 :=
  mem_of_find (by native_decide) (by native_decide) (by native_decide) h
theorem mem_asAp {a : Nat} (h : Regex.find reAp (toString a) = true) : a ∈ asAp :=
  mem_of_find (by native_decide) (by native_decide) (by native_decide) h
theorem mem_asC {a : Nat} (h : Regex.find reC (toString a) = true) : a ∈ asC :=
  mem_of_find (by native_decide) (by native_decide) (by native_decide) h

/-! ## Splitting the rendering, by the solver -/

theorem split2 (s1 s2 : String) (p1 : Plain s1) (p2 : Plain s2)
    (d1 : Regex.find reSpace s1 = false) (d2 : Regex.find reSpace s2 = false)
    (h : Regex.find reS2 (s1 ++ " " ++ s2) = true) :
    Regex.find reA0 s1 = true ∧ s2 = "4200000200" := by
  crush

set_option crush.timeout 120 in
theorem split4 (s1 s2 s3 s4 : String) (p1 : Plain s1) (p2 : Plain s2) (p3 : Plain s3)
    (p4 : Plain s4) (d1 : Regex.find reSpace s1 = false) (d2 : Regex.find reSpace s2 = false)
    (d3 : Regex.find reSpace s3 = false) (d4 : Regex.find reSpace s4 = false)
    (h : Regex.find reS4 (s1 ++ " " ++ s2 ++ " " ++ s3 ++ " " ++ s4) = true) :
    Regex.find reAp s1 = true ∧ Regex.find reC s2 = true ∧ Regex.find reA0 s3 = true ∧
      s4 = "4200000200" := by
  crush

theorem noBracket2 (x y : String) (c : String) (hc : c = "{" ∨ c = "(" ∨ c = "[")
    (hp : Plain (x ++ c ++ y)) (h : Regex.find reS2 (x ++ c ++ y) = true) : False := by
  rcases hc with rfl | rfl | rfl <;> crush

theorem noBracket4 (x y : String) (c : String) (hc : c = "{" ∨ c = "(" ∨ c = "[")
    (hp : Plain (x ++ c ++ y)) (h : Regex.find reS4 (x ++ c ++ y) = true) : False := by
  rcases hc with rfl | rfl | rfl <;> crush

/-! ## From the rendering to the ASes -/

theorem segs_single {R : Regex}
    (hnb : ∀ x y c, (c = "{" ∨ c = "(" ∨ c = "[") → Plain (x ++ c ++ y) →
      Regex.find R (x ++ c ++ y) = true → False)
    {p : AsPath} (h : Regex.find R p.render = true) : ∀ s ∈ p.toList, ∃ a, s = AsSet.single a := by
  intro s hs
  obtain ⟨pre, post, he, -, -⟩ := String.intercalate_split (sep := " ")
    (List.mem_map_of_mem (f := toString) hs)
  have hr : p.render = pre ++ toString s ++ post := he
  have hp := AsPath.plain_render p
  obtain ⟨asns, conf⟩ := s
  have hbr : ∀ c body, (c = "{" ∨ c = "(" ∨ c = "[") →
      toString (⟨asns, conf⟩ : AsSet) = c ++ body → False := by
    intro c body hc hs'
    rw [hs'] at hr
    have h' : p.render = pre ++ c ++ (body ++ post) := by rw [hr]; simp [String.append_assoc]
    rw [h'] at h hp
    exact hnb _ _ c hc hp h
  cases conf with
  | false =>
    by_cases h1 : asns.size = 1
    · obtain ⟨a, rfl⟩ := Array.size_eq_one_iff.mp h1
      exact ⟨a, rfl⟩
    · exact (hbr "{" (",".intercalate (asns.toList.map toString) ++ "}") (Or.inl rfl) (by
        simp [AsSet.toString, h1, String.append_assoc])).elim
  | true =>
    by_cases h1 : asns.size = 1
    · exact (hbr "(" (",".intercalate (asns.toList.map toString) ++ ")") (Or.inr (Or.inl rfl)) (by
        simp [AsSet.toString, h1, String.append_assoc])).elim
    · exact (hbr "[" (",".intercalate (asns.toList.map toString) ++ "]") (Or.inr (Or.inr rfl)) (by
        simp [AsSet.toString, h1, String.append_assoc])).elim

theorem length_singles {p : AsPath} (h : ∀ s ∈ p.toList, ∃ a, s = AsSet.single a) :
    p.length = p.size := by
  unfold AsPath.length
  congr 1
  apply Array.filter_eq_self.mpr
  intro s hs
  obtain ⟨a, rfl⟩ := h s (Array.mem_toList_iff.mpr hs)
  rfl

/-- The tiers of the ASes of the fat tree. -/
structure TierFacts (N : Network) : Prop where
  a0 : ∀ a ∈ asA0, tierOfAs N a = some 1
  ap : ∀ a ∈ asAp, tierOfAs N a = some 1
  c : ∀ a ∈ asC, tierOfAs N a = some 2
  e0 : tierOfAs N 4200000200 = some 0

theorem tierOfAs_e0 {N : Network} (T : TierFacts N) {a : Nat} (h : toString a = "4200000200") :
    tierOfAs N a = some 0 := by
  have : a = 4200000200 := Nat.repr_inj.mp (h.trans rfl)
  rw [this]; exact T.e0

theorem vf_e0 {N : Network} {i : Fin N.size} (hi : tier (hostOf N i) = some 0) {r : Route}
    (h : Short .e0 r) : ValleyFree N i r := by
  have hp : r.asPath = #[] := by
    obtain ⟨_, hb | ⟨a, ha, hr, _⟩⟩ := h
    · simp [Route.asPath, hb]
    · simp only [Route.asPath, ha, Option.map_some, Option.getD_some]
      exact (AsPath.render_eq_empty_iff _).mp hr
  refine ⟨[0], ?_, [0], [], by simp, by simp, by simp⟩
  simp [pathTiers, hp, hi]

theorem vf_ex {N : Network} (T : TierFacts N) {i : Fin N.size} (hi : tier (hostOf N i) = some 0)
    {r : Route} (h : Short .ex r) : ValleyFree N i r := by
  obtain ⟨_, hre, hlen⟩ := h
  have hs := segs_single noBracket2 hre
  have hsize : r.asPath.size = 2 := by rw [← length_singles hs]; exact hlen
  rcases hp : r.asPath with ⟨l⟩
  rw [hp] at hs hsize hre
  simp only [List.size_toArray] at hsize
  match l, hsize with
  | [s1, s2], _ =>
    obtain ⟨a1, rfl⟩ := hs s1 (by simp)
    obtain ⟨a2, rfl⟩ := hs s2 (by simp)
    have hr : AsPath.render ⟨[AsSet.single a1, AsSet.single a2]⟩ =
        toString a1 ++ " " ++ toString a2 := by
      simp [AsPath.render, AsSet.toString_single, String.intercalate_cons_cons]
    rw [hr] at hre
    obtain ⟨h1, h2⟩ := split2 _ _ (plain_repr a1) (plain_repr a2) (find_space a1) (find_space a2) hre
    refine ⟨[0, 1, 0], ?_, [0, 1], [0], rfl, by decide, by decide⟩
    simp [pathTiers, hp, hi, AsSet.single, T.a0 a1 (mem_asA0 h1), tierOfAs_e0 T h2]

theorem vf_ep {N : Network} (T : TierFacts N) {i : Fin N.size} (hi : tier (hostOf N i) = some 0)
    {r : Route} (h : Short .ep r) : ValleyFree N i r := by
  obtain ⟨_, hre, hlen⟩ := h
  have hs := segs_single noBracket4 hre
  have hsize : r.asPath.size = 4 := by rw [← length_singles hs]; exact hlen
  rcases hp : r.asPath with ⟨l⟩
  rw [hp] at hs hsize hre
  simp only [List.size_toArray] at hsize
  match l, hsize with
  | [s1, s2, s3, s4], _ =>
    obtain ⟨a1, rfl⟩ := hs s1 (by simp)
    obtain ⟨a2, rfl⟩ := hs s2 (by simp)
    obtain ⟨a3, rfl⟩ := hs s3 (by simp)
    obtain ⟨a4, rfl⟩ := hs s4 (by simp)
    have hr : AsPath.render ⟨[AsSet.single a1, AsSet.single a2, AsSet.single a3, AsSet.single a4]⟩ =
        toString a1 ++ " " ++ toString a2 ++ " " ++ toString a3 ++ " " ++ toString a4 := by
      simp [AsPath.render, AsSet.toString_single, String.intercalate_cons_cons,
        String.append_assoc]
    rw [hr] at hre
    obtain ⟨h1, h2, h3, h4⟩ := split4 _ _ _ _ (plain_repr a1) (plain_repr a2) (plain_repr a3)
      (plain_repr a4) (find_space a1) (find_space a2) (find_space a3) (find_space a4) hre
    refine ⟨[0, 1, 2, 1, 0], ?_, [0, 1, 2], [1, 0], rfl, by decide, by decide⟩
    simp [pathTiers, hp, hi, AsSet.single, T.ap a1 (mem_asAp h1), T.c a2 (mem_asC h2),
      T.a0 a3 (mem_asA0 h3), tierOfAs_e0 T h4]

end FatTree.PlainVF
