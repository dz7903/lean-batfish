import experiments.fattree.runs.trial.Spec
import LeanBatfishLib.Smt.Prefixes

/-!
# From the setting to the interfaces, and from the interfaces to the requirement

Facts about the announcements (`hadm`), the gateways (`hroot`) and the classes of AS paths that
`ReachSpec.eventuallyStable` leaves to prove by hand.
-/

namespace Company.Regions.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The class regexes, by number. -/
def Rof : Nat → Regex
  | 1 => R1
  | 2 => R2
  | 3 => R3
  | 4 => R4
  | 5 => R5
  | _ => R6

theorem inClass_iff {u : Nat} (h1 : 1 ≤ u) (h6 : u ≤ 6) (r : Route) :
    InClass u r ↔ (Rof u).find r.asPath.render = true := by
  have key : ∀ (lit : String) (R : Regex), parsesTo lit R = true →
      (regexFind lit r.asPath.render = .ok true ↔ R.find r.asPath.render = true) := by
    intro lit R h
    rw [regexFind_of_parsesTo h]
    simp [pure, Except.pure]
  rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact key _ _ (by native_decide)
  · exact key _ _ (by native_decide)
  · exact key _ _ (by native_decide)
  · exact key _ _ (by native_decide)
  · exact key _ _ (by native_decide)
  · exact key _ _ (by native_decide)

/-- An AS number outside the network is written in `extRe`. -/
theorem ext_of_lessThan (s : String) (h : InRe s (Re.lessThan 4200000000).lang) : InRe s extRe.lang := by
  crush

theorem cDown_eq : cDown = downTag := by decide
theorem cExt_eq : cExt = externalTag := by decide
theorem cNoExport_eq : cNoExport = Bgp.noExport := by decide
theorem cNoAdv_eq : cNoAdv = Bgp.noAdvertise := by decide

theorem ownList_linesIn : ownList.linesIn ownBlocks = true := by native_decide

theorem cls_of_ofClass {t : Nat} {r : Route} (h : OfClass t r) : Cls t r.asPath.render := by
  have hu : ∀ u, 1 ≤ u → u ≤ 6 → ((Rof u).find r.asPath.render = true ↔ u = t) := fun u h1 h6 =>
    (inClass_iff h1 h6 r).symm.trans (h u h1 h6)
  have e : ∀ u, 1 ≤ u → u ≤ 6 → (Rof u).find r.asPath.render = (t == u) := by
    intro u h1 h6
    have := hu u h1 h6
    cases hb : (Rof u).find r.asPath.render <;> cases ht : (t == u) <;> simp_all [beq_iff_eq]
  exact ⟨e 1 (by omega) (by omega), e 2 (by omega) (by omega), e 3 (by omega) (by omega),
    e 4 (by omega) (by omega), e 5 (by omega) (by omega), e 6 (by omega) (by omega)⟩

theorem ofClass_of_facets {t : Nat} (h1 : 1 ≤ t) (h6 : t ≤ 6) {r : Route}
    (hf : ∀ q ∈ facetsOf t, J q r) : OfClass t r := by
  intro u hu1 hu6
  rw [inClass_iff hu1 hu6]
  rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp_all [facetsOf, J, Rof]

/-- What the WAN announces satisfies `M`. -/
theorem m_of_announced {p : Prefix} (hp : External p) {t : Nat} {i : Fin network.size} {x : Input}
    (hx : Announced network p t i x) : ∀ a ∈ x, a.2.network = p → M t a.2 := by
  intro a ha hn
  obtain ⟨network', asPath, communities, med, origin, he⟩ := hx.1 a ha
  have ho := hx.2.1 a ha hn
  obtain ⟨hcls, ⟨asns, hpath, hasns⟩, hd, he', hne, hna⟩ := ho
  refine ⟨?_, ?_, cls_of_ofClass hcls, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]; rfl
  · rw [he]; rfl
  · rw [hpath]
    exact inRe_path (inRe_literal (by decide)) fun b hb =>
      ext_of_lessThan _ (inRe_lessThan (hasns b hb).1 (hasns b hb).2)
  · rw [cDown_eq]; exact hd
  · rw [cExt_eq]; exact he'
  · rw [cNoExport_eq]; exact hne
  · rw [cNoAdv_eq]; exact hna
  · rw [hn]; exact RouteFilterList.permits_eq_false ownList_linesIn hp

theorem gateway_of_root : ∀ i : Fin network.size, (tierOf i.val == 3) = true → tier (hostOf network i) = some 3 := by
  native_decide

theorem tier_of_branch : ∀ i : Fin network.size, tier (hostOf network i) = some 0 → (tierOf i.val == 0) = true := by
  native_decide

theorem base_ok : network.baseIn ownBlocks = true := by native_decide

end Company.Regions.K4.Sol
