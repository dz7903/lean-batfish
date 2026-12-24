import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# RF for the fat tree with 4 pods, policy `irregular`

The CB-graph `Sol.cbGraph` (see `Graph.lean`) on the network's system: the invariant keeps
every router's routes for `dst` within its interface (`Defs.lean`, by the solver on every
link, `Links.lean`); edge0_0 selects its own route, and the selection goes over the links
that must deliver. Every edge router's `sel` ends two link-disjoint chains, so one failed
link leaves one (`eventuallyStable_chains`, with certificates found by `findChains` and
checked by `native_decide`).
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

namespace Sol

theorem edges_ne : edgesL.all (fun e => e.src != e.dst) = true := by native_decide

/-- The CB-graph. -/
def cbGraph : SystemCBGraph network.system (Quiet network) Ix
    (show network.system.State from ({} : RouterState)) where
  Inv := Inv
  Q := Q
  roots := rootsL
  edges := edgesL
  edge_ne e he := by
    have h := List.all_eq_true.mp edges_ne e he
    simpa using h
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := by
    obtain ⟨st, _, _, heq, hst, _⟩ := update_parts (Y := Y) hx
    exact heq ▸ step_inv hx hY hst
  root_update r hr Y x hx hY hown := by
    simp only [rootsL, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, beq_iff_eq] at hr
    rcases hr with ⟨v, rfl⟩ | ⟨v, h12, rfl⟩
    · exact root_conn hx
    · exact root_sel h12 hx hY (hown .conn (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    simp only [edgesL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
    obtain ⟨v, l, hl, hle⟩ := he
    split at hle
    · rename_i hs
      split at hle
      · rename_i hdel
        cases hle
        exact edge_sel (Array.mem_toList_iff.mp hl) hdel hs hx hY hsrc (hown .conn (by simp))
      · cases hle
    · cases hle

/-- The predicates the property needs: every edge router's `sel`. -/
def targets : List (Fin network.size × Ix) := edgeRouters.map (·, Ix.sel)

/-- The chain certificates. -/
def cert (f : Fin network.size × Ix) : List Chain := findChains rootsL edgesL 2 f.1 f.2

theorem certs_ok : targets.all (fun f => chainsOk rootsL edgesL 1 f.1 f.2 (cert f)) = true := by
  native_decide

theorem no_self {i j : Fin network.size} (h : FatTree.Link network i j) : i ≠ j := by
  obtain ⟨l, hl, hs⟩ := h
  have hc := link_chk hl
  simp only [linkChk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  intro hij
  exact hc.1.1.1.1.1 (by rw [hs, hij])

end Sol

open Sol in
theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  refine cbGraph.eventuallyStable_chains (X := network.init) (fun _ => keepsBlockP_empty)
    targets 1 cert (fun f hf => List.all_eq_true.mp certs_ok f hf) _ ?_ (bothWays network F) F hk
    ?_
  · intro Y _ hQ i hi
    have hmem : (i, Ix.sel) ∈ targets := by
      simp only [targets, edgeRouters, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        beq_iff_eq, Prod.mk.injEq, and_true]
      exact ⟨i, hi, rfl⟩
    obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    have hne := no_self (hF _ hij)
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [sameLink]⟩

end FatTree.Irregular.K4
