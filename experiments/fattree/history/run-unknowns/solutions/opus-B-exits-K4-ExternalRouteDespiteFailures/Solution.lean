import experiments.fattree.spec.exits.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Graph

/-!
# Every edge router reaches an external prefix despite failures (4 pods)

The CB-graph `FatTree.Sol.G` of the network for the tenants `S` and the cores `W` whose
announcement may be missing; its predicates at the edge routers are the ends of two link-disjoint
chains when every core announces the prefix, and of one chain when one core may not
(`chainsCheck`, computed). `SystemCBGraph.eventuallyStable_chains` concludes.
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

theorem chainsCheck_true : chainsCheck = true := by native_decide

theorem mem_allS {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    S ∈ allS := by
  match S, hS, hne, h2 with
  | [a], hS, _, _ =>
    have ha := hS a (by simp)
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨a - 1, List.mem_range.mpr (by omega), by simp; omega⟩
  | [a, b], hS, _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨b - 1, List.mem_range.mpr (by omega), by simp; omega⟩
  | [], _, hne, _ => exact absurd rfl hne
  | _ :: _ :: _ :: _, _, _, h2 => simp at h2

theorem mem_allW {W : List (Fin N.size)} (hW : W.length ≤ 1) : W ∈ allW := by
  match W, hW with
  | [], _ => exact List.mem_cons_self
  | [w], _ => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩)
  | _ :: _ :: _, h => simp at h

theorem certs {S : List Nat} (hS : S ∈ allS) {W : List (Fin N.size)} (hW : W ∈ allW) :
    ∀ f ∈ targets, chainsOk (roots W) (edges S) (1 - W.length) f.1 f.2 (cert S W f) = true := by
  have := List.all_eq_true.mp chainsCheck_true S hS
  simp only [chainsCheckFor, List.all_eq_true] at this
  exact this W hW

theorem tenant_mem_T {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) : tenantTag t ∈ T := by
  have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [T]

theorem requirement {p : Prefix} {S : List Nat} (hck : Cks S) (Y : Fin N.size → RouterState)
    (hY : ∀ v : Fin N.size, Inv p S v (Y v)) (hQ : ∀ f ∈ targets, Qp p f.1 f.2 (Y f.1)) :
    External.Requirement N p S Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have ht : tierOf i = 0 := by
      simp only [IsEdge, hostOf] at hi
      simp only [tierOf, Array.getElem?_eq_getElem i.isLt]
      simp only [Fin.getElem_fin] at hi; rw [hi]; rfl
    have hmem : (i, Idx.has) ∈ targets := by
      exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simp [ht]⟩, rfl⟩
    obtain ⟨r, hr, hrn⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · obtain ⟨hrb, hrn⟩ := hr
    obtain ⟨_, hprof, _⟩ := (hY i).2.2 r hrb hrn
    have hc : communitiesOf r = r.communities := rfl
    refine ⟨?_, fun t h1 h8 => ?_⟩
    · rw [hc, hprof _ (by simp [T]), hck.ext i]
    · rw [hc, hprof _ (tenant_mem_T h1 h8), hck.ten i t h1 h8]
      simp

end FatTree.Sol

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph FatTree.Sol

theorem external_route_despite_failures (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) := by
  have hSm := mem_allS hS hne h2
  have hck := cks_allS hSm
  have hWm := mem_allW (W := W) (by omega)
  refine (G p S W hp hck).eventuallyStable_chains (X := network.init)
    (fun v => inv_empty p S v) targets (1 - W.length) (cert S W) (certs hSm hWm)
    (External.Requirement network p S) (fun Y hY hQ => requirement hck Y hY hQ)
    (bothWays network F) F (by omega) ?_
  intro x hx
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  have hne : i ≠ j := by
    obtain ⟨l, hl, hls⟩ := hF (i, j) hij
    intro h
    have hl2 := liveB_all i
    simp only [liveB, Bool.and_eq_true, Array.all_eq_true'] at hl2
    have := (hl2.1 l hl).1.2
    simp only [bne_iff_ne, ne_eq] at this
    exact this (hls.trans (congrArg Fin.val h).symm)
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end FatTree.Exits.K4
