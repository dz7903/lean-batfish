import Crush.Frontend.Tactic
import experiments.fattree.runs.trial.Links
import LeanBatfishLib.Smt.Prefixes

/-!
# Every branch router reaches an external prefix (4 regions)

The interfaces are in `Spec`, the solver's conditions on every link in `Links`. Here: the
structural checks, and that the setting gives what the interfaces assume of announcements, and
that the interfaces give the requirement. The conclusion is `ReachSpec.eventuallyStable`, through
`PrefixProof` and its converges-before graph.
-/

namespace Company.Regions.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Company.Regions.K4.Trial

namespace Trial

theorem net_ok : spec.netOk network = true := by native_decide

def target (u : Nat) : Bool := tierAt u == 0

theorem reach_ok : spec.reachOk network 3 target = true := by native_decide

theorem base_ok : network.baseIn ownBlocks = true := by native_decide

theorem own_in : ownList.linesIn ownBlocks = true := by native_decide

theorem net_eq : network = Network.ofSnapshot spec.snapshot := rfl

theorem parse1 : parsesTo (classRegex 1) re1 = true := by native_decide
theorem parse2 : parsesTo (classRegex 2) re2 = true := by native_decide
theorem parse3 : parsesTo (classRegex 3) re3 = true := by native_decide
theorem parse4 : parsesTo (classRegex 4) re4 = true := by native_decide
theorem parse5 : parsesTo (classRegex 5) re5 = true := by native_decide
theorem parse6 : parsesTo (classRegex 6) re6 = true := by native_decide

theorem find_iff {lit : String} {re : Regex} (h : parsesTo lit re = true) (s : String) (b : Bool) :
    (regexFind lit s = .ok true ↔ b = true) ↔ Regex.find re s = b := by
  rw [regexFind_of_parsesTo h]
  cases Regex.find re s <;> cases b <;> simp [pure, Except.pure]

/-- The class of a route, from the solver's form to the property's. -/
theorem cls_iff (t : Nat) (r : Route) : Cls t r ↔ OfClass t r := by
  unfold Cls OfClass InClass
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6⟩ u hu1 hu6
    have key : ∀ (lit : String) (re : Regex), parsesTo lit re = true →
        Regex.find re r.asPath.render = (t == u) →
        (regexFind lit r.asPath.render = .ok true ↔ u = t) := by
      intro lit re hp he
      have := (find_iff hp r.asPath.render (t == u)).mpr he
      rw [this, beq_iff_eq]; exact eq_comm
    have : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact key _ _ parse1 h1
    · exact key _ _ parse2 h2
    · exact key _ _ parse3 h3
    · exact key _ _ parse4 h4
    · exact key _ _ parse5 h5
    · exact key _ _ parse6 h6
  · intro h
    have key : ∀ u, 1 ≤ u → u ≤ 6 → ∀ (re : Regex), parsesTo (classRegex u) re = true →
        Regex.find re r.asPath.render = (t == u) := by
      intro u h1 h6 re hp
      refine (find_iff hp r.asPath.render (t == u)).mp ?_
      rw [h u h1 h6, beq_iff_eq]; exact eq_comm
    exact ⟨key 1 (by omega) (by omega) _ parse1, key 2 (by omega) (by omega) _ parse2,
      key 3 (by omega) (by omega) _ parse3, key 4 (by omega) (by omega) _ parse4,
      key 5 (by omega) (by omega) _ parse5, key 6 (by omega) (by omega) _ parse6⟩

theorem tierAt_eq (i : Fin network.size) : tierAt i.val = tierOfHost (hostOf network i) := by
  unfold tierAt hostOf
  rw [ReachSpec.config_of net_eq net_ok i]
  rfl

theorem tier_of_getD {h : String} {k : Nat} (hk : k < 4) (e : tierOfHost h = k) : tier h = some k := by
  unfold tierOfHost at e
  unfold tier at e ⊢
  split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> omega

theorem getD_of_tier {h : String} {k : Nat} (e : tier h = some k) : tierOfHost h = k := by
  simp [tierOfHost, e]

theorem itf_bgp : ∀ i r, spec.I i r → r.isBgpRoute = true ∧ r.nonRouting = false := by
  intro ⟨k, t⟩ r h
  simp only [spec, I] at h
  obtain ⟨h1, h2, h3, _⟩ := h
  simp [Route.isBgpRoute, h1, h2, h3]

end Trial

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 6) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  have hc : t ∈ spec.cases := by
    simp only [spec, List.mem_cons, List.mem_nil_iff, or_false]; omega
  refine ReachSpec.eventuallyStable net_eq net_ok table_ok itf_bgp hc
    (Network.base_ne base_ok hp) ?hnh ?hadm ?hroot reach_ok _ ?hφ
  case hnh =>
    intro i x hx a ha
    obtain ⟨n, ap, cs, med, o, he⟩ := hx.1 a ha
    rw [he]; rfl
  case hadm =>
    intro i x hx a ha hn
    obtain ⟨n, ap, cs, med, o, he⟩ := hx.1 a ha
    obtain ⟨hcls, ⟨asns, hpath, hasns⟩, hd, hext, hne, hna⟩ := hx.2.1 a ha hn
    simp only [spec, M]
    refine ⟨by rw [he]; rfl, by rw [he]; rfl, by rw [he]; rfl, by rw [he]; rfl,
      by rw [hn]; exact RouteFilterList.permits_eq_false own_in hp, hd, hext, hne, hna, ?_,
      (cls_iff t a.2).mpr hcls⟩
    rw [hpath]
    exact inRe_path (inRe_literal (by decide))
      (fun b hb => inRe_lessThan (hasns b hb).1 (hasns b hb).2)
  case hroot =>
    intro i x hi hx
    refine hx.2.2 ?_
    simp only [spec, beq_iff_eq] at hi
    unfold IsGateway
    rw [tierAt_eq] at hi
    exact tier_of_getD (by decide) hi
  case hφ =>
    intro X hsel hP
    refine ⟨fun i hb => ?_, fun i r hr => ?_⟩
    · obtain ⟨r, hr, hn⟩ := hsel i (by
        simp only [target, beq_iff_eq]; rw [tierAt_eq]; exact getD_of_tier hb)
      exact ⟨r, hr, hn⟩
    · have h := (hP i r hr.1 hr.2).1
      simp only [spec, I] at h
      obtain ⟨_, _, _, hext, _, _, _, _, hcls⟩ := h
      exact ⟨hext, (cls_iff t r).mp hcls⟩

end Company.Regions.K4
