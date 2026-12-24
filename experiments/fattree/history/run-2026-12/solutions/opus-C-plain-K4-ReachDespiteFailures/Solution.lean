import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# RF. Every edge router reaches the destination when links fail (4 pods, policy `plain`)

The proof is a CB-graph of the network (`SystemCBGraph`), concluded by
`eventuallyStable_chains`:

* invariant (`Inv`): every router keeps the destination in its interface `Iface (dist v)`, a
  predicate on the route's attributes (`Defs.lean`), and its routes are usable for forwarding;
* converged predicates: `Sel v` (0), `v` selects a route for the destination and all its routes
  for it are shortest; `Res v` (1), its neighbors' addresses resolve; `CMain` (2), `edge0_0`'s
  main RIB has its connected route;
* CB-roots: `Res v` for every router, `CMain` and then `Sel` at `edge0_0`;
* CB-edges: `Sel u` to `Sel v` over every link from `u` to `v` one step further from `edge0_0`,
  with `Res v` of `v`'s own state;
* every edge router ends two link-disjoint chains (through `aggr0_0` and `aggr0_1`), found by
  `findChains` and checked by `chainsOk`, so one failed link leaves one of them.

The verification conditions about routes are proved by the SMT solver (`Vcs.lean`).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The converged predicates. -/
def Q (v : Fin network.size) : Nat → RouterState → Prop
  | 0 => Sel v
  | 1 => Res v
  | _ => CMain

def roots : List (Root network.size Nat) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := 1 }) ++
    [{ router := o, own := [], concl := 2 }, { router := o, own := [2], concl := 0 }]

def edges : List (Edge network.size Nat) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size then
        if dist v = dist l.sender + 1 then
          some { src := ⟨l.sender, h⟩, prem := 0, dst := v, own := [1], concl := 0 }
        else none
      else none

theorem mem_edges {e : Edge network.size Nat} (he : e ∈ edges) :
    ∃ v : Fin network.size, ∃ l ∈ network.routers[v].bgpLinks, ∃ h : l.sender < network.size,
      dist v = dist l.sender + 1 ∧
      e = { src := ⟨l.sender, h⟩, prem := 0, dst := v, own := [1], concl := 0 } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
  obtain ⟨v, l, hl, h⟩ := he
  split at h
  · rename_i hs
    split at h
    · rename_i hd
      exact ⟨v, l, Array.mem_toList_iff.mp hl, hs, hd, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- The CB-graph. -/
def G : SystemCBGraph network.system (Quiet network) Nat {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, hl, h, _, rfl⟩ := mem_edges he
    intro heq
    have := (link_facts hl).2.1
    exact this (congrArg Fin.val heq)
  inv_empty v := inv_empty v
  inv_update v Y x hx hY := by
    obtain rfl : x = #[] := hx
    obtain ⟨st, hst, heq⟩ := update_eq v Y
    rw [heq]
    exact inv_step v Y hY hst
  root_update r hr Y x hx hY hown := by
    obtain rfl : x = #[] := hx
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨v, rfl⟩ | rfl | rfl
    · exact res_update v Y hY
    · exact cmain_update Y hY
    · exact sel_o_update Y hY (hown 2 (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain rfl : x = #[] := hx
    obtain ⟨v, l, hl, h, hd, rfl⟩ := mem_edges he
    exact sel_edge_update v ⟨l.sender, h⟩ l hl rfl hd Y hY hsrc (hown 1 (by simp))

/-- The edge routers, with the predicate `Sel`. -/
def targets : List (Fin network.size × Nat) :=
  ((List.finRange network.size).filter fun i => tier (hostOf network i) == some 0).map (·, 0)

/-- Two link-disjoint chains to each target, found by search and checked by `chainsOk`. -/
theorem certs_ok : ∀ f ∈ targets,
    chainsOk roots edges 1 f.1 f.2 (findChains roots edges 2 f.1 f.2) = true := by
  native_decide

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph Sol

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  refine G.eventuallyStable_chains (X := network.init) (fun v => inv_empty v) targets 1
    (fun f => findChains roots edges 2 f.1 f.2) certs_ok _ ?_ (bothWays network F) F hk ?_
  · intro Y _ hQ i hi
    have hmem : (i, 0) ∈ targets := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Prod.mk.injEq, and_true]
      exact ⟨i, by simpa [IsEdge] using hi, rfl⟩
    obtain ⟨⟨r, hr, hrn, _⟩, _⟩ := hQ (i, 0) hmem
    exact ⟨r, hr, hrn⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hlj⟩ := hF (i, j) hij
    have hne : i ≠ j := by
      intro h
      have := (link_facts hl).2.1
      exact this (by rw [hlj, h])
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end FatTree.Plain.K4
