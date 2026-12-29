import experiments.fattree.runs.trial.Interfaces
import LeanBatfishLib.Smt.Prefixes

/-!
# From the setting to the interfaces, and back to the requirement

`ClassOk` is `OfClass` with the class regexes parsed; the WAN's announcements satisfy `Ann`.
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

theorem parses : parsesTo (classRegex 1) re1 = true ∧ parsesTo (classRegex 2) re2 = true ∧
    parsesTo (classRegex 3) re3 = true ∧ parsesTo (classRegex 4) re4 = true ∧
    parsesTo (classRegex 5) re5 = true ∧ parsesTo (classRegex 6) re6 = true ∧
    parsesTo (classRegex 7) re7 = true ∧ parsesTo (classRegex 8) re8 = true := by
  native_decide

theorem inClass_iff {u : Nat} {re : Regex} (h : parsesTo (classRegex u) re = true) (r : Route) :
    InClass u r ↔ re.find r.asPath.render = true := by
  unfold InClass
  rw [regexFind_of_parsesTo h]
  simp [pure, Except.pure]

theorem bool_of_iff {b : Bool} {u t : Nat} (h : b = true ↔ u = t) : b = (t == u) := by
  cases b
  · have : u ≠ t := fun e => absurd (h.mpr e) (by simp)
    simp only [Bool.false_eq, beq_eq_false_iff_ne, ne_eq]
    exact fun e => this e.symm
  · have := h.mp rfl
    subst this
    simp

theorem classOk_iff (t : Nat) (r : Route) : ClassOk t r.asPath.render ↔ OfClass t r := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := parses
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ u hu1 hu8
    have hu : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 := by omega
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [inClass_iff p1, h1]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
    · rw [inClass_iff p2, h2]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
    · rw [inClass_iff p3, h3]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
    · rw [inClass_iff p4, h4]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
    · rw [inClass_iff p5, h5]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
    · rw [inClass_iff p6, h6]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
    · rw [inClass_iff p7, h7]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
    · rw [inClass_iff p8, h8]; simp only [beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩
  · intro h
    exact ⟨bool_of_iff ((inClass_iff p1 r).symm.trans (h 1 (by omega) (by omega))),
      bool_of_iff ((inClass_iff p2 r).symm.trans (h 2 (by omega) (by omega))),
      bool_of_iff ((inClass_iff p3 r).symm.trans (h 3 (by omega) (by omega))),
      bool_of_iff ((inClass_iff p4 r).symm.trans (h 4 (by omega) (by omega))),
      bool_of_iff ((inClass_iff p5 r).symm.trans (h 5 (by omega) (by omega))),
      bool_of_iff ((inClass_iff p6 r).symm.trans (h 6 (by omega) (by omega))),
      bool_of_iff ((inClass_iff p7 r).symm.trans (h 7 (by omega) (by omega))),
      bool_of_iff ((inClass_iff p8 r).symm.trans (h 8 (by omega) (by omega)))⟩

theorem downTag_eq : downTag = downC := by decide
theorem externalTag_eq : externalTag = extC := by decide

theorem fabricList_linesIn : fabricList.linesIn fabricBlocks = true := by native_decide

/-- What the WAN announces: 64500, then ASes outside the fabric. -/
def wanPath : Re := Re.path (.str "64500") (Re.lessThan 4200000000)

/-- The WAN's path, from its AS numbers. -/
theorem wanPath_of {asns : List Nat} (h : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) :
    InRe (AsPath.render ((64500 :: asns).map AsSet.single).toArray) wanPath.lang :=
  inRe_path (first := .str "64500") (show (toString 64500).toList = "64500".toList from rfl)
    fun b hb => inRe_lessThan (h b hb).1 (h b hb).2

set_option maxHeartbeats 0 in
/-- By the solver: no AS of the WAN's path looks like one of the fabric's. -/
theorem fabricAs_wan (s : String) (hp : Plain s) (h : InRe s wanPath.lang) : fabricAs.find s = false := by
  crush

set_option maxHeartbeats 0 in
/-- By the solver: the WAN's path starts with 64500. -/
theorem firstTok_wan (s : String) (hp : Plain s) (h : InRe s wanPath.lang) : firstTok.find s = true := by
  crush

set_option maxHeartbeats 0 in
/-- By the solver: the WAN's path has no AS sets. -/
theorem setMark_wan (s : String) (hp : Plain s) (h : InRe s wanPath.lang) : setMark.find s = false := by
  crush

set_option maxHeartbeats 0 in
/-- By the solver: the WAN's path is well formed. -/
theorem wellFormed_wan (s : String) (hp : Plain s) (h : InRe s wanPath.lang) : wellFormed.find s = true := by
  crush

theorem containsAs_wan {asns : List Nat} (h : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) {x : Nat}
    (hx : 4200000000 ≤ x) :
    Bgp.AsPath.containsAs (((64500 :: asns).map AsSet.single).toArray) x = false := by
  simp [Bgp.AsPath.containsAs, Bgp.AsSet.contains, AsSet.single]
  exact ⟨fun e => by rw [e] at hx; exact absurd hx (by decide), fun y hy e => by have := h y hy; rw [e] at hx; omega⟩

theorem noneOf_of {p : AsPath} : ∀ {l : List Nat}, (∀ x ∈ l, Bgp.AsPath.containsAs p x = false) →
    NoneOf p l
  | [], _ => trivial
  | a :: l, h => ⟨h a (by simp), noneOf_of fun x hx => h x (by simp [hx])⟩

/-- An announcement of the prefix in good order satisfies `Ann`. -/
theorem ann_of {t : Nat} {p : Prefix} (hp : External p) {peer : Ip} {asPath : AsPath}
    {communities : CommunitySet} {med : Nat} {origin : OriginType}
    (h : InOrder t (announcement peer p asPath communities med origin)) :
    Ann t (announcement peer p asPath communities med origin) := by
  obtain ⟨hc, ⟨asns, hpath, hasns⟩, hd, he, hne, hna⟩ := h
  have hpl : Plain (Route.asPath (announcement peer p asPath communities med origin)).render :=
    AsPath.plain_render _
  have hw := wanPath_of hasns
  rw [← hpath] at hw
  have hno : ∀ x, 4200000000 ≤ x →
      Bgp.AsPath.containsAs (Route.asPath (announcement peer p asPath communities med origin)) x = false :=
    fun x hx => by rw [hpath]; exact containsAs_wan hasns hx
  refine ⟨rfl, rfl, rfl, RouteFilterList.permits_eq_false fabricList_linesIn hp, ?_, ?_, hne, hna,
    (classOk_iff t _).mpr hc, firstTok_wan _ hpl hw, setMark_wan _ hpl hw, wellFormed_wan _ hpl hw, fabricAs_wan _ hpl hw,
    noneOf_of fun x hx => hno x ?_, noneOf_of fun x hx => hno x ?_, noneOf_of fun x hx => hno x ?_⟩
  · rw [← downTag_eq]; exact hd
  · rw [← externalTag_eq]; exact he
  · simp only [coreAses, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  · simp only [aggrAses, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  · simp only [edgeAses, List.mem_cons, List.not_mem_nil, or_false] at hx; omega

/-- The facets of class `t` give the class. -/
theorem classOk_of_facets {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) {s : String}
    (h : ∀ q ∈ classFacets t, ClassFacet q s) : ClassOk t s := by
  have hu : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [classFacets, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, ClassFacet] at h
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceBEq, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte,
      Nat.reduceEqDiff] at h
    simp only [ClassOk, Nat.reduceBEq]
    exact h

end FatTree.Paths.K4.Trial
