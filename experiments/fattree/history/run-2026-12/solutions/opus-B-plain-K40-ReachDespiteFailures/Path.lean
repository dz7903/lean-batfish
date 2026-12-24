import LeanBatfishLib

/-!
# AS paths that walk down the distances to the origin

`dAs a` is the distance, in the fat tree with 40 pods, from the router of AS `a` to `edge0_0`
(AS 4200000200), read from the AS number. `GoodL` says that the ASes of a path, from the
sender to the origin, are at decreasing distances, ending at the origin.
-/

namespace FatTree.Trial

open LeanBatfish

/-- The AS of `edge0_0`. -/
def originAs : Nat := 4200000200

/-- The distance to `edge0_0` of the router with AS `a`: 0 for `edge0_0`, 1 for the
aggregation routers of pod 0, 2 for the cores and the other edge routers of pod 0, 3 for the
other aggregation routers and 4 for the other edge routers. -/
def dAs (a : Nat) : Nat :=
  if a = originAs then 0
  else if a < 4200000000 then 5
  else if 4200100000 ≤ a then 2
  else if (a - 4200000000) % 1000 < 200 then
    (if (a - 4200000000) / 1000 = 0 then 1 else 3)
  else (if (a - 4200000000) / 1000 = 0 then 2 else 4)

theorem dAs_eq_zero {a : Nat} (h : dAs a = 0) : a = originAs := by
  unfold dAs at h
  repeat' split at h
  all_goals first | assumption | omega

/-- The ASes of a path walk down the distances to the origin. -/
def GoodL : List AsSet → Prop
  | [] => True
  | s :: rest => s.confederation = false ∧ (∀ a ∈ s.asns, dAs a ≤ rest.length) ∧
      (rest = [] → originAs ∈ s.asns) ∧ GoodL rest

theorem goodL_cons_single {a : Nat} {l : List AsSet} (hd : dAs a ≤ l.length)
    (ho : l = [] → a = originAs) (hl : GoodL l) : GoodL (AsSet.single a :: l) := by
  refine ⟨rfl, ?_, ?_, hl⟩
  · intro b hb
    simp [AsSet.single] at hb
    subst hb; exact hd
  · intro h
    simp [AsSet.single, ho h]

theorem goodL_length : ∀ {l : List AsSet}, GoodL l →
    (l.filter (!·.confederation)).length = l.length
  | [], _ => rfl
  | s :: rest, ⟨hc, _, _, hr⟩ => by
    simp [List.filter_cons, hc, goodL_length hr]

theorem asPath_length {p : AsPath} (h : GoodL p.toList) : p.length = p.size := by
  unfold AsPath.length
  have := goodL_length h
  rw [← Array.length_toList, ← Array.length_toList]
  simpa [Array.toList_filter] using this

theorem goodL_bound : ∀ {l : List AsSet}, GoodL l → ∀ s ∈ l, ∀ a ∈ s.asns, dAs a < l.length
  | [], _ => by simp
  | s :: rest, ⟨_, hs, _, hr⟩ => by
    intro t ht a ha
    rcases List.mem_cons.mp ht with rfl | ht
    · have := hs a ha; simp; omega
    · have := goodL_bound hr t ht a ha; simp; omega

theorem containsAs_false {p : AsPath} (h : GoodL p.toList) {b : Nat} (hb : p.size ≤ dAs b) :
    Bgp.AsPath.containsAs p b = false := by
  unfold Bgp.AsPath.containsAs
  rw [Array.any_eq_false]
  intro i hi hc
  simp only [Bgp.AsSet.contains, Array.contains_iff_mem] at hc
  have := goodL_bound h p[i] (by simp) b hc
  simp at this
  omega

theorem containsAs_origin : ∀ {l : List AsSet}, l ≠ [] → GoodL l →
    Bgp.AsPath.containsAs l.toArray originAs = true
  | [], h, _ => absurd rfl h
  | [s], _, ⟨_, _, ho, _⟩ => by
    simp [Bgp.AsPath.containsAs, Bgp.AsSet.contains, ho rfl]
  | s :: t :: rest, _, ⟨_, _, _, hr⟩ => by
    have := containsAs_origin (l := t :: rest) (by simp) hr
    simp only [Bgp.AsPath.containsAs, List.any_toArray, List.any_cons] at this ⊢
    simp [this]

end FatTree.Trial
