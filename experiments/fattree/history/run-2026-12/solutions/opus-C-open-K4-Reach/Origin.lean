import experiments.fattree.runs.trial.Defs

/-!
# The routes of the interfaces were originated by `edge0_0`
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

theorem parse_reEdge : Regex.parse "(^| )4200000200$" = .ok reEdge :=
  parse_of_parsesTo (by native_decide)

theorem reEdge_a0 : ∀ s : String, s = "4200000200" → reEdge.find s = true := by
  crush

theorem reEdge_core : ∀ s : String, (s = "4200000100 4200000200" ∨
    s = "4200000101 4200000101 4200000101 4200000101 4200000200") → reEdge.find s = true := by
  crush

/-- What the routes of an interface say about their origin. -/
theorem fromOrigin_of_iface (k : Nat) (r : Route) (h : Iface k r) : FatTree.FromOrigin r := by
  unfold FatTree.FromOrigin
  rcases h with ⟨_, hb, _⟩ | h
  · left; simp [Route.asPath, hb]; rfl
  · have hre : ∀ a, r.bgp = some a → reEdge.find a.asPath.render = true →
        FatTree.FromOrigin r := by
      intro a ha hf
      right
      exact ⟨reEdge, parse_reEdge, by simpa [Route.asPath, ha] using hf⟩
    unfold IfaceBgp at h
    split at h
    · obtain ⟨a, ha, hr, _⟩ := h
      left; simpa [Route.asPath, ha] using hr
    · obtain ⟨a, ha, hr, _⟩ := h
      exact hre a ha (reEdge_a0 _ hr)
    · obtain ⟨a, ha, hr, _⟩ := h
      exact hre a ha (reEdge_core _ hr)
    · obtain ⟨a, ha, _, he, _⟩ := h
      exact hre a ha he
    · obtain ⟨a, ha, hr, _⟩ := h
      exact hre a ha hr

end FatTree.Open.K4.Trial
