import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import experiments.fattree.runs.trial.CB

/-!
# RF for the fat tree with 4 pods under the policy `open`

The proof is a converges-before graph (`Sol.G`, a `SystemCBGraph` of `network.system`), and
the conclusion is `SystemCBGraph.eventuallyStable_chains`: every edge router's predicate `has`
ends two link-disjoint chains (`Sol.chains_ok`), so it converges when any one link fails.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

theorem mem_roots {r : Root network.size P} (h : r ∈ roots) :
    (r.own = [] ∧ r.concl = .conn) ∨ r = { router := e00, own := [.conn], concl := .has } := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at h
  rcases h with ⟨v, rfl⟩ | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr rfl

theorem mem_edges {e : Edge network.size P} (h : e ∈ edges) :
    ∃ w : Fin network.size, ∃ l ∈ network.routers[w].bgpLinks, ∃ h1 : l.sender < network.size,
      edgeOkB w.val l = true ∧
      e = { src := ⟨l.sender, h1⟩, prem := .has, dst := w, own := [.conn], concl := .has } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at h
  obtain ⟨w, l, hl, he⟩ := h
  split at he
  · rename_i hh
    cases he
    exact ⟨w, l, Array.mem_toList_iff.mp hl, hh.1, hh.2, rfl⟩
  · cases he

/-- The CB-graph. -/
def G : SystemCBGraph network.system (Open network) P ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨w, l, hl, h1, _, rfl⟩ := mem_edges he
    intro heq
    exact check_link w l hl (congrArg Fin.val heq)
  inv_empty _ := ⟨keepsBlock_empty, allFwd_empty⟩
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases mem_roots hr with ⟨_, hc⟩ | rfl
    · rw [hc]; exact conn_update r.router Y x hx
    · exact root_e00 Y x hx hY (hown .conn (List.mem_singleton_self _))
  edge_update e he Y x hx hY hQ hown := by
    obtain ⟨w, l, hl, h1, hok, rfl⟩ := mem_edges he
    exact edge_has hl h1 hok Y x hx hY hQ (hown .conn (List.mem_singleton_self _))

end FatTree.Open.K4.Sol

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Sol

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ReachOriginDespiteFailures.Requirement network) := by
  haveI : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)
  refine G.eventuallyStable_chains (fun _ => ⟨keepsBlock_empty, allFwd_empty⟩) targets 1 cert
    chains_ok _ ?_ (bothWays network F) F hk ?_
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have hmem : (i, P.has) ∈ targets := by
        simp only [targets, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨i, by simp [show tier (hostOf network i) = some 0 from hi]⟩
      obtain ⟨y, hy, hyn, _⟩ := hQ _ hmem
      exact ⟨y, hy, hyn⟩
    · obtain ⟨hr, hrn⟩ := hr
      have hb : block r.network = true := by simp [block, hrn]
      exact fromOrigin_of (check_origin i r ((Every.ofKeeps (hY i).1).2.2.1 r hr hb) hb)
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨⟨a, b⟩, hab, hx⟩ := hx
    obtain ⟨bl, hbl, hs⟩ := hF _ hab
    have hne : b ≠ a := fun h => check_link a bl hbl (by rw [hs, h])
    rcases hx with rfl | rfl
    · exact ⟨fun h => hne h.symm, (a, b), hab, by simp [IndexedCBGraph.sameLink]⟩
    · exact ⟨hne, (a, b), hab, by simp [IndexedCBGraph.sameLink]⟩

end FatTree.Open.K4
