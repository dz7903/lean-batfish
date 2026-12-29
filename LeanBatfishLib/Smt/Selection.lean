import LeanBatfishLib.Lemmas.Routing.BestRoutes
import LeanBatfishLib.Smt.Transfer

/-!
# Best-route selection, for the SMT solver

A converged predicate often says which route a router selects, not only that it selects one:
the route from below, the shortest path, the one that is not a hijack. `selectBgp_dominant`
(`LeanBatfishLib.Lemmas.Routing.BestRoutes`) reduces that to a condition on two routes: every
candidate of the wanted kind beats every other candidate. This file puts the condition in a
form the solver decides fast.

* `Beats s c` says that `s` is preferred to `c` on the criteria BGP compares before IGP costs
  and arrival order: weight, local preference, aggregates, AS-path length, origin type, eBGP
  over iBGP, MED. It is a lexicographic comparison of seven numbers, so the solver needs linear
  arithmetic only. `prefCmp_of_beats` gives what `selectBgp_dominant` asks.
* `Dominates C S` is the condition on an interface `C` (what every candidate satisfies) and a
  kind `S`: a candidate of `S` beats a candidate that is not of `S`. `dominates_vc [defs]`
  proves it with the solver, after unfolding `defs`.
* `selectBgp_dominant_of` concludes: if every candidate for a prefix is in `C`, one is of `S`,
  and `Dominates C S`, every best path the BGP RIB selects for the prefix is of `S`.

**AS-path lengths.** The solver sees an AS path through its rendering, a string, and cannot
count the AS numbers of a string. So an interface that is to decide a selection states the
length too (`a.asPath.length = 3`, or a bound), next to the regex of the rendering. A link's
verification condition then proves the length of what it delivers: `AsPath.length_prepend`
(in `transfer_simp`) counts the AS numbers a router prepends, and `path_lengths`
(`LeanBatfishLib.Smt.Transfer`) hands the lengths that are left to the solver as numbers of
their own.
-/

namespace LeanBatfish

open LeanBatfish.Bgp

namespace Bgp

theorem cmpHigher_pos {a b : Nat} (h : a > b) : cmpHigher a b = 1 := by simp [cmpHigher, h]

theorem cmpHigher_neg {a b : Nat} (h : a > b) : cmpHigher b a = -1 := by
  have h1 : ¬ b > a := by omega
  simp [cmpHigher, h1, h]

theorem cmpHigher_self (a : Nat) : cmpHigher a a = 0 := by simp [cmpHigher]

theorem cmpLower_pos {a b : Nat} (h : a < b) : cmpLower a b = 1 := by
  simp [cmpLower, cmpHigher_neg h]

theorem cmpLower_neg {a b : Nat} (h : a < b) : cmpLower b a = -1 := by
  simp [cmpLower, cmpHigher_pos h]

theorem cmpLower_self (a : Nat) : cmpLower a a = 0 := by simp [cmpLower, cmpHigher_self]

/-- Route `s` is preferred to route `c` on the criteria that do not depend on IGP costs or
arrival order (those of `prefCmp`), read as a lexicographic comparison: a higher weight; else a
higher local preference; else an aggregate; else a shorter AS path; else a better origin type;
else eBGP over iBGP; else a lower MED. -/
def Beats (s c : Route) : Prop :=
  (s.bgp.getD {}).weight > (c.bgp.getD {}).weight ∨
  ((s.bgp.getD {}).weight = (c.bgp.getD {}).weight ∧
  ((s.bgp.getD {}).localPreference > (c.bgp.getD {}).localPreference ∨
  ((s.bgp.getD {}).localPreference = (c.bgp.getD {}).localPreference ∧
  (aggregatePreference s.protocol > aggregatePreference c.protocol ∨
  (aggregatePreference s.protocol = aggregatePreference c.protocol ∧
  ((s.bgp.getD {}).asPath.length < (c.bgp.getD {}).asPath.length ∨
  ((s.bgp.getD {}).asPath.length = (c.bgp.getD {}).asPath.length ∧
  ((s.bgp.getD {}).originType.preference > (c.bgp.getD {}).originType.preference ∨
  ((s.bgp.getD {}).originType.preference = (c.bgp.getD {}).originType.preference ∧
  (typeCost s.protocol > typeCost c.protocol ∨
  (typeCost s.protocol = typeCost c.protocol ∧ s.metric < c.metric)))))))))))

/-- A route that beats another wins `prefCmp` both ways. -/
theorem prefCmp_of_beats {s c : Route} (h : Beats s c) : prefCmp c s < 0 ∧ prefCmp s c > 0 := by
  unfold Beats at h
  unfold prefCmp
  rcases h with h | ⟨e1, h⟩
  · simp [cmpHigher_pos h, cmpHigher_neg h]
  rcases h with h | ⟨e2, h⟩
  · simp [e1, cmpHigher_self, cmpHigher_pos h, cmpHigher_neg h]
  rcases h with h | ⟨e3, h⟩
  · simp [e1, e2, cmpHigher_self, cmpHigher_pos h, cmpHigher_neg h]
  rcases h with h | ⟨e4, h⟩
  · simp [e1, e2, e3, cmpHigher_self, cmpLower_pos h, cmpLower_neg h]
  rcases h with h | ⟨e5, h⟩
  · simp [e1, e2, e3, e4, cmpHigher_self, cmpLower_self, cmpHigher_pos h, cmpHigher_neg h]
  rcases h with h | ⟨e6, h⟩
  · simp [e1, e2, e3, e4, e5, cmpHigher_self, cmpLower_self, cmpHigher_pos h, cmpHigher_neg h]
  · simp [e1, e2, e3, e4, e5, e6, cmpHigher_self, cmpLower_self, cmpLower_pos h, cmpLower_neg h]

end Bgp

namespace Smt

open LeanBatfish.Bgp LeanBatfish.Model Lean Elab Tactic Meta

/-- Among the routes of `C`, one of `S` beats one that is not of `S`. -/
def Dominates (C S : Route → Prop) : Prop :=
  ∀ c s, C c → ¬ S c → C s → S s → Beats s c

/-- **Dominant candidates win**, in the solver's form: if every candidate for prefix `p` is in
`C`, none of `C` is locally originated, some candidate is of `S`, and the routes of `S`
dominate, every best path the BGP RIB selects for `p` is of `S`. -/
theorem selectBgp_dominant_of {st : RibSettings} {main : Rib} {old cands : Array Route}
    {p : Prefix} {C S : Route → Prop} (hC : ∀ c ∈ cands, c.network = p → C c)
    (hloc : ∀ c, C c → (c.bgp.getD {}).isTrackableLocal = false)
    (hS : ∃ s ∈ cands, s.network = p ∧ S s) (hdom : Dominates C S) :
    ∀ x ∈ (selectBgp st main old cands).2, x.network = p → S x := by
  refine selectBgp_dominant hS fun c hc hcp hnS s hs hsp hSs igp arr => ?_
  have hb := prefCmp_of_beats (hdom c s (hC c hc hcp) hnS (hC s hs hsp) hSs)
  exact beats_of_prefCmp st (hloc s (hC s hs hsp)) (hloc c (hC c hc hcp)) hb.1 hb.2 igp arr

/-- Prove `Dominates C S`: take the two routes and their BGP attributes apart, unfold `C`, `S`
and the definitions `ls`, state the comparison on numbers, and call the solver. -/
syntax "dominates_vc" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| dominates_vc [$ls,*]) => `(tactic| (
    intro c s hc hnc hs hS
    obtain ⟨_, _, _, _, _, _, _, _, _, _, cb, _, _, _, _⟩ := c
    obtain ⟨_, _, _, _, _, _, _, _, _, _, sb, _, _, _, _⟩ := s
    rcases cb with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ <;>
      rcases sb with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
    all_goals simp only [$ls,*, LeanBatfish.Bgp.Beats, LeanBatfish.Bgp.aggregatePreference,
      LeanBatfish.Bgp.typeCost, Option.getD_some, Option.getD_none, Option.some.injEq,
      exists_eq_left', reduceCtorEq, false_and, and_false, exists_false, true_and, and_true,
      not_false_eq_true, not_true_eq_false] at hc hnc hs hS ⊢
    all_goals path_lengths
    all_goals solve_vc))

end Smt

end LeanBatfish
