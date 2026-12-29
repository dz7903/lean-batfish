import experiments.fattree.runs.trial.Links

/-!
# Every edge router reaches an external prefix (4 pods)

The proof is a converges-before graph built by `PrefixProof` (`LeanBatfishLib/CBGraph/Bgp`): the
interface `Pt` of each router (`Defs`), the conditions on links and imports (`Links`), the CB-edges
`edgeB t` (the down links open to class `t`), whose reach from the cores to every edge router is
computed (`reach_all`).
-/

namespace FatTree.Paths.K4

open LeanBatfish LeanBatfish.Model

theorem plain : network.plainBgp = true := by native_decide

theorem baseIn : network.baseIn fabricBlocks = true := by native_decide

/-- The proof for class `t`. -/
def prefixProof (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    PrefixProof network (Announced network p t) p where
  plain := plain
  base := Network.base_ne baseIn hp
  P := Pt p t
  bgp := fun _ _ h => ⟨by simp [Route.isBgpRoute, h.bgp, h.gen], h.nr⟩
  input_nextHop := by
    intro i x hx a ha
    obtain ⟨n, ap, cs, med, o, he⟩ := hx.1 a ha
    rw [he]; rfl
  input_fits := input_fits_ok p t
  link_fits := link_fits_ok p t
  root := rootB
  root_ok := root_ok' p t hp
  edge := edgeB t
  edge_ok := edge_ok' p t h1 h8

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  have hreach : network.reaches rootB (edgeB t) 2 isEdgeB = true := by
    have := List.all_eq_true.mp reach_all t (List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), by omega⟩)
    exact this
  refine (prefixProof p hp t h1 h8).eventuallyStable 2 isEdgeB hreach _ ?_
  intro X hsel hP
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have hd : depth i.val = 2 := by
      have := List.all_eq_true.mp depth_ok i (List.mem_finRange i)
      simp only [IsEdge] at hi
      rw [hi] at this
      simpa using this
    obtain ⟨r, hr, hn⟩ := hsel i (by simp [isEdgeB, hd])
    exact ⟨r, hr, hn⟩
  · have h := hP i r hr.1 hr.2
    exact ⟨h.ext, h.cls⟩

end FatTree.Paths.K4
