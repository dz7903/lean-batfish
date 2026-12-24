import experiments.fattree.runs.trial.Graph

/-!
# RF from the CB-graph, for any network that passes the checks

`reach_of_checks`: if the checks of `Graph.lean` pass, and every edge router's `has` ends more
than `k` link-disjoint chains of the CB-graph (`chainsOk`), every edge router selects a route
for `dst` eventually forever, when any `k` links fail. The conclusion is
`SystemCBGraph.eventuallyStable_chains`.
-/

namespace FatTree.RFProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The predicates the requirement needs: `has` of each edge router. -/
def targets (N : Network) : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun i => decide (FatTree.tier (FatTree.hostOf N i) = some 0)).map
    (·, Idx.has)

/-- The chains for each target, found by the (untrusted) search. -/
def certOf (N : Network) (U : Nat → Array Route) (o : Fin N.size) (m : Nat) :
    Fin N.size × Idx → List Chain :=
  let S := Search.make (roots N o) (edges N U o)
  fun f => S.findChains m f.1 f.2

/-- All the checks, as one computation. -/
def allOkB (N : Network) (U : Nat → Array Route) (o : Fin N.size) (k : Nat)
    (cert : Fin N.size × Idx → List Chain) : Bool :=
  let R := roots N o
  let E := edges N U o
  netOkB N U && originOkB N U o && (List.finRange N.size).all (nonOriginOkB N U o) &&
    (targets N).all fun f => chainsOk R E k f.1 f.2 (cert f)

theorem reach_of_checks (N : Network) (U : Nat → Array Route) (o : Fin N.size) (k : Nat)
    (cert : Fin N.size × Idx → List Chain) (hall : allOkB N U o k cert = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2)
    (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (FatTree.bothWays N F) (FatTree.Quiet N) N.init
      (FatTree.ReachDespiteFailures.Requirement N) := by
  simp only [allOkB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hall
  obtain ⟨⟨⟨hnet, horig⟩, hnon⟩, hchains⟩ := hall
  let G := graph (N := N) (U := U) (o := o) hnet horig hnon
  refine G.eventuallyStable_chains (X := N.init)
    (fun v => ⟨keepsBlock_empty, by simp [Network.init, AllFwd, Every, RouterState.routes]⟩)
    (targets N) k cert hchains _ ?_ (FatTree.bothWays N F) F hk ?_
  · intro Y _ hQ i hi
    have hmem : (i, Idx.has) ∈ targets N := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Prod.mk.injEq, and_true]
      exact ⟨i, hi, rfl⟩
    obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · obtain ⟨_, _, _, hidx, hrok⟩ := netOk_parts hnet
    intro x hx
    simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    have hne : i ≠ j := by
      obtain ⟨l, hl, hs⟩ := hF _ hij
      have := ((routerOk_parts (hrok _ (Array.getElem_mem (i := i.val) i.isLt))).2.2.2.2 l hl).2
      intro h
      apply this
      rw [hs, ← h]
      exact (hidx i).symm
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end FatTree.RFProof
