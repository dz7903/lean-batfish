import experiments.fattree.runs.trial.Defs

/-!
# The converges-before graph

Converged predicates, indexed by `Bool`:
* `false` (`conn`): the router's main RIB resolves the addresses of its BGP neighbors (and, at
  `edge0_0`, holds its connected route for the destination);
* `true` (`sel`): the router selects a BGP route for the destination, of its interface.

Roots: `conn` at every router; `sel` at `edge0_0` (from its own `conn`). Edges: `sel` goes from
`edge0_0` up to the aggregation routers of pod 0, to the cores, down to the other aggregation
routers and to the edge routers; each needs its router's own `conn`.
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

abbrev n : Nat := network.size

/-- Whether the CB-graph has an edge for `sel` from role `a` to role `b`. -/
def upDown (a b : Nat) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) || (a == 1 && b == 4) ||
    (a == 3 && b == 4)

def roots : List (Root n Bool) :=
  (List.finRange n).map (fun v => { router := v, own := [], concl := false }) ++
    (List.finRange n).filterMap fun v =>
      if v.val = 12 then some { router := v, own := [false], concl := true } else none

def edges : List (Edge n Bool) :=
  (List.finRange n).flatMap fun v =>
    (network.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < n then
        if upDown (role l.sender) (role v.val) then
          some { src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true }
        else none
      else none)

/-- Every router's `sel` is connected to the roots. -/
theorem sel_connected : ∀ v : Fin n, connected roots edges v true = true := by
  native_decide

theorem edges_ne : ∀ e ∈ edges, e.src ≠ e.dst := by
  have : edges.all (fun e => e.src != e.dst) = true := by native_decide
  intro e he
  have := List.all_eq_true.mp this e he
  simpa using this

end FatTree.Open.K4.Trial

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

theorem edge_shape : ∀ e ∈ edges, e.prem = true ∧ e.own = [false] ∧ e.concl = true := by
  intro e he
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
  obtain ⟨v, l, _, hl⟩ := he
  split at hl
  · split at hl
    · cases hl; exact ⟨rfl, rfl, rfl⟩
    · cases hl
  · cases hl

theorem root_shape : ∀ r ∈ roots, (r.concl = false) ∨
    (r.router.val = 12 ∧ r.own = [false] ∧ r.concl = true) := by
  intro r hr
  simp only [roots, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_finRange,
    true_and] at hr
  rcases hr with ⟨v, rfl⟩ | ⟨v, hv⟩
  · exact Or.inl rfl
  · split at hv
    · cases hv; exact Or.inr ⟨‹_›, rfl, rfl⟩
    · cases hv

end FatTree.Open.K4.Trial
