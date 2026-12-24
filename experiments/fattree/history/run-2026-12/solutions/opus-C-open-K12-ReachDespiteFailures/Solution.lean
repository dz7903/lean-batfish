import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# RF for the fat tree with 12 pods, policy `open`

The CB-graph of `Graph.lean` as a `SystemCBGraph` of the network, with the invariant of
`Inv.lean`; every edge router's `best` ends six link-disjoint chains (checked by computation),
so `eventuallyStable_chains` concludes for any five failed links.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

attribute [local irreducible] FatTree.Open.K12.network

namespace Trial


/-- **The CB-graph of the network.** -/
def G : SystemCBGraph network.system (FatTree.Open network) Pred ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, hl, hlt, _, rfl⟩ := mem_edges he
    intro h
    exact ((facts v).links l hl).2.1 (congrArg Fin.val h)
  inv_empty := inv_empty
  inv_update v Y x hx hY := by
    obtain ⟨st, h, heq⟩ := update_eq v Y x hx
    rw [heq]
    exact step_inv v Y hY x hx h
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with ⟨v, rfl⟩ | rfl | rfl
    · exact res_update v Y hY x hx
    · exact orig_update Y hY x hx
    · exact best_root Y hY x hx (hown .orig (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, l, hl, hlt, hc, rfl⟩ := mem_edges he
    exact best_edge v hl hlt hc Y hY x hx hsrc (hown .res (by simp))

/-- The targets: `best` at every edge router. -/
def targets : List (Fin n × Pred) :=
  ((List.finRange n).filter fun i => tier (hostOf network i) == some 0).map (·, Pred.best)

/-- The chains, found by search (only their check is trusted). -/
def cert (f : Fin n × Pred) : List IndexedCBGraph.Chain :=
  IndexedCBGraph.findChains roots edges 6 f.1 f.2

theorem certs_ok :
    targets.all (fun f => IndexedCBGraph.chainsOk roots edges 5 f.1 f.2 (cert f)) = true := by
  native_decide

theorem reOrigin_parse : Regex.parse "(^| )4200000200$" = .ok reOrigin :=
  Smt.parse_of_parsesTo (by native_decide)

theorem fromOrigin_of {ro : Role} {r : Route} (h : BgpIface ro r) : FromOrigin r := by
  have hfind : ∀ a, r.bgp = some a → Regex.find reOrigin a.asPath.render = true →
      FromOrigin r := by
    intro a ha hf
    refine Or.inr ⟨reOrigin, reOrigin_parse, ?_⟩
    simp only [Route.asPath, ha, Option.map_some, Option.getD_some]
    exact hf
  cases ro
  · obtain ⟨_, _, a, ha, _, hr, _⟩ := h
    left
    simp only [Route.asPath, ha, Option.map_some, Option.getD_some]
    exact hr
  · obtain ⟨_, a, ha, _, hf⟩ := h; exact hfind a ha hf
  · obtain ⟨_, a, ha, _, hf, _⟩ := h; exact hfind a ha hf
  · obtain ⟨_, a, ha, _, hf, _⟩ := h; exact hfind a ha hf
  · obtain ⟨_, a, ha, _, hf, _⟩ := h; exact hfind a ha hf
  · obtain ⟨_, a, ha, _, hf⟩ := h; exact hfind a ha hf

theorem requirement (Y : Fin n → RouterState) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) :
    ReachOriginDespiteFailures.Requirement network Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have hmem : (i, Pred.best) ∈ targets := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        beq_iff_eq]
      exact ⟨i, hi, rfl⟩
    obtain ⟨b, hb, hbn⟩ := hQ _ hmem
    exact ⟨b, hb, hbn⟩
  · obtain ⟨hr, hrn⟩ := hr
    exact fromOrigin_of ((hY i).2.1 r hr (by simp [InBlock, block, hrn]))

end Trial

open Trial in
theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ReachOriginDespiteFailures.Requirement network) := by
  refine G.eventuallyStable_chains (X := network.init) (fun v => inv_empty v) targets 5 cert
    (fun f hf => List.all_eq_true.mp certs_ok f hf) _ requirement (bothWays network F) F hk ?_
  intro x hx
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  obtain ⟨l, hl, hlj⟩ := hF _ hij
  have hne : i ≠ j := by
    intro h; subst h
    exact ((facts i).links l hl).2.1 hlj
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [IndexedCBGraph.sameLink]⟩
  · exact ⟨Ne.symm hne, (i, j), hij, by simp [IndexedCBGraph.sameLink]⟩

end FatTree.Open.K12
