import experiments.fattree.runs.trial.Live

/-!
# The CB-graph of a network that passes the checks, and the property from it
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Theory
open IndexedCBGraph

section
variable {N : Network}

set_option maxRecDepth 100000 in
/-- **The CB-graph.** -/
def graph (H : NetFacts N) (HL : LiveFacts N) :
    SystemCBGraph N.system (FatTree.Quiet N) Idx ({} : RouterState) where
  Inv := Inv N
  Q := Q N
  roots := rootsOf N
  edges := edgesOf N
  edge_ne e he := edge_ne H he
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update H v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [rootsOf, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨v, rfl⟩ | hr
    · exact root_conn H HL v Y x hx
    · split at hr
      · rename_i h
        simp only [List.mem_singleton] at hr
        subst hr
        exact root_sel H HL ⟨e00, h⟩ rfl Y x hx hY (hown .conn (by simp))
      · simp at hr
  edge_update e he Y x hx hY hQ hown := by
    obtain ⟨v, l, hl, h, hed, rfl⟩ := mem_edgesOf he
    exact edge_sel H HL v l hl h hed Y x hx hY hQ (hown .conn (by simp))

theorem mem_targetsOf {i : Fin N.size} (hi : FatTree.IsEdge N i) : (i, Idx.sel) ∈ targetsOf N := by
  simp only [targetsOf, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Prod.mk.injEq, and_true]
  exact ⟨i, by simpa [FatTree.IsEdge] using hi, rfl⟩

/-- **The property, for a network that passes the checks.** -/
theorem vf_generic (H : NetFacts N) (HL : LiveFacts N)
    (hchains : ∀ f ∈ targetsOf N, chainsOk (rootsOf N) (edgesOf N) 9 f.1 f.2 (certOf N f) = true)
    (hVF : ∀ (i : Fin N.size) (r : Route), P (roleIn N i) r → r.network = FatTree.dst →
      FatTree.ValleyFree N i r)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2)
    (hk : F.length ≤ 9) :
    N.system.EventuallyStableExcept (FatTree.bothWays N F) (FatTree.Quiet N) N.init
      (ValleyFreeDespiteFailures.Requirement N) := by
  refine (graph H HL).eventuallyStable_chains (fun _ => keepsBlockP_empty) (targetsOf N) 9
    (certOf N) hchains _ ?_ (FatTree.bothWays N F) F hk ?_
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · obtain ⟨b, hb, hbn, -⟩ := hQ _ (mem_targetsOf hi)
      exact ⟨b, hb, hbn⟩
    · have hP : PnOf N i r := (Every.ofKeepsP (hY i)).2.2.1 r hr.1
        (show block r.network = true by simp [block, hr.2])
      exact hVF i r hP hr.2
  · intro x hx
    simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨a, b⟩, hab, hx⟩ := hx
    have hne : a ≠ b := by
      obtain ⟨l, hl, hs⟩ := hF (a, b) hab
      intro h
      have := ((spec H a).2.links l hl).2.1
      apply this
      rw [(spec H a).1, hs, h]
    rcases hx with rfl | rfl
    · exact ⟨hne, (a, b), hab, by simp [sameLink]⟩
    · exact ⟨Ne.symm hne, (a, b), hab, by simp [sameLink]⟩

end

end FatTree.Guarded.K20.Trial
