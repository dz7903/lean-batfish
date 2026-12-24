import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Edge

/-!
# RF for the fat tree with 20 pods, policy `plain`, by a converges-before graph

The CB-graph has two predicates per router (`Idx`): `.base`, its main RIB resolves its
neighbors' addresses (a CB-root of every router, `base_root`), and `.sel`, it selects a
shortest path to the destination (`QSel`): a CB-root at `edge0_0`, which originates the
destination (`sel_root_o`), and a CB-edge along every link that gets one hop farther from
`edge0_0` (`sel_edge`). The invariant is `KeepsBlockP` with the symbolic interfaces `Iface`
(`inv_update`). Every condition about what a BGP link carries is proved by the SMT solver
(`Links.lean`, `LinksDel.lean`, by `link_classes`).

Each edge router ends ten link-disjoint chains from `edge0_0` (one through each aggregation
router of pod 0), checked by `chainsOk`, so any nine failed links leave one
(`eventuallyStable_chains`).
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open FatTree FatTree.Plain.K20.Trial

attribute [local irreducible] FatTree.Plain.K20.network

/-- The converged predicates of a router. -/
inductive Idx where
  | base
  | sel
  deriving DecidableEq, Hashable, Repr

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

theorem o_lt : o < network.size := by native_decide

/-- The converged predicates. -/
def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .base => QBase v
  | .sel => QSel v

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .base }) ++
    [{ router := ⟨o, o_lt⟩, own := [.base], concl := .sel }]

/-- The CB-edges into router `v`: along its links from routers one hop closer to `edge0_0`. -/
def edgesOf (v : Fin network.size) : List (Edge network.size Idx) :=
  (R v).bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size ∧ dist v.val = dist l.sender + 1 then
      some { src := ⟨l.sender, h.1⟩, prem := .sel, dst := v, own := [.base], concl := .sel }
    else none

def edges : List (Edge network.size Idx) := (List.finRange network.size).flatMap edgesOf

theorem mem_edges {e : Edge network.size Idx} (he : e ∈ edges) :
    ∃ v l, ∃ hl : l ∈ (R v).bgpLinks, ∃ _ : dist v.val = dist l.sender + 1,
      e = { src := ⟨l.sender, sender_lt hl⟩, prem := .sel, dst := v, own := [.base],
            concl := .sel } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, he⟩ := he
  simp only [edgesOf, List.mem_filterMap] at he
  obtain ⟨l, hl, he⟩ := he
  split at he
  · rename_i h
    cases he
    exact ⟨v, l, Array.mem_toList_iff.mp hl, h.2, rfl⟩
  · cases he

/-- **The CB-graph.** -/
def G : SystemCBGraph network.system (Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := by
    intro e he
    obtain ⟨v, l, hl, -, rfl⟩ := mem_edges he
    intro h
    exact (lf v hl).ne (congrArg Fin.val h)
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := inv_update
  root_update := by
    intro r hr Y x hx hY hown
    have hx : x = #[] := hx
    subst hx
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact base_root v Y
    · exact sel_root_o ⟨o, o_lt⟩ rfl Y hY (hown .base (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    have hx : x = #[] := hx
    subst hx
    obtain ⟨v, l, hl, hd, rfl⟩ := mem_edges he
    exact sel_edge v hl hd Y hY hsrc (hown .base (by simp))

/-- The edge routers, whose `.sel` predicate the property needs. -/
def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter fun v => tier (hostOf network v) == some 0).map
    fun v => (v, .sel)

/-- Chains to each target, found by search (only `chainsOk` is trusted). -/
def cert (f : Fin network.size × Idx) : List Chain := findChains roots edges 10 f.1 f.2

theorem certOk : targets.all (fun f => chainsOk roots edges 9 f.1 f.2 (cert f)) = true := by
  native_decide

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  refine G.eventuallyStable_chains (X := network.init) (fun _ => keepsBlockP_empty) targets 9 cert
    (fun f hf => List.all_eq_true.mp certOk f hf) _ ?_ (bothWays network F) F hk ?_
  · intro Y _ hQ i hi
    have h := hQ (i, .sel) (by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Prod.mk.injEq, and_true]
      exact ⟨i, beq_iff_eq.mpr hi, rfl⟩)
    change QSel i (Y i) at h
    unfold QSel at h
    split at h
    · obtain ⟨r, hr, hrn, -⟩ := h
      exact ⟨r, hr, hrn⟩
    · obtain ⟨⟨r, hr, hrn, -⟩, -⟩ := h
      exact ⟨r, hr, hrn⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hlj⟩ := hF (i, j) hij
    have hne : j ≠ i := fun h => (lf i hl).ne (by rw [hlj, h])
    rcases hx with rfl | rfl
    · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩

end FatTree.Plain.K20
