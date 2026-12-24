import LeanBatfishLib

/-!
# Main-RIB facts: routes of distance 0 and metric 0 are active and resolve their addresses
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model

theorem mem_mainRib_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem mainRib_key {rs : Array Route} {x y : Route} (hx : x ∈ mainRib rs) (hy : y ∈ mainRib rs)
    (hn : y.network = x.network) :
    Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference x) = false := by
  unfold mainRib LeanBatfish.bestBy at hx hy
  have hx' := Array.mem_filter.mp (mem_dedup hx)
  have hy' := (Array.mem_filter.mp (mem_dedup hy)).1
  have := Array.all_eq_true'.mp hx'.2 y hy'
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
  rcases this with h | h
  · exact absurd hn h
  · exact h

theorem resolvable_of_zero {rs : Array Route} {b : Route} {ip : Ip} (hb : b ∈ mainRib rs)
    (ha : b.admin = 0) (hm : b.metric = 0) (hf : b.nonForwarding = false)
    (hnet : b.network = Prefix.make ip b.network.len) :
    Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  have hnr : b.nonRouting = false := by
    unfold mainRib at hb
    have := (Array.mem_filter.mp (mem_bestBy hb)).2
    simpa using this
  have hoff := ofRoutes_mem hb hnr
  have hbest : b ∈ (Rib.ofRoutes (mainRib rs)).routesAt b.network := by
    unfold Rib.routesAt
    refine best_of_sameKey hoff fun y hy => ?_
    obtain ⟨hy, hyn⟩ := ofRoutes_sub hy
    have := mainRib_key hy hb hyn.symm
    simp only [Rib.morePreferred, Rib.mainPreference, ha, hm, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, Bool.and_eq_false_imp, beq_iff_eq] at this
    simp only [Rib.mainPreference, ha, hm, Prod.mk.injEq]
    omega
  have hl : b.network.len.val < 33 := b.network.len.isLt
  have h := lpm_nonempty (rib := Rib.ofRoutes (mainRib rs)) (ip := ip) hl (r := b)
    (by
      have : Prefix.make ip ⟨b.network.len.val, hl⟩ = b.network := by
        rw [Fin.eta]; exact hnet.symm
      rw [this]; exact hbest) hf
  unfold Bgp.resolvable
  simp [h]

end FatTree.Plain.K12.Sol
