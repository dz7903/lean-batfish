import experiments.fattree.runs.trial.Graph
import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures

/-!
# VF for the fat tree with 40 pods, policy `plain`

The CB-graph `G` (`Graph.lean`): its targets are the predicates `Sel` of the edge routers, each
the end of 20 link-disjoint chains from `edge0_0` (found by `findChains`, checked by
`chainsOk`), so they converge whichever 19 links fail (`eventuallyStable_chains`). From `Sel` and
the invariant, an edge router selects a route of the shortest length of its kind, whose path is
a shortest path of the fat tree, valley-free (`Valley.lean`).
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] network snapshot

/-- The edge routers, by their tier. -/
def isEdgeB (i : Fin network.size) : Bool := tier (hostOf network i) == some 0

/-- The targets: `Sel` of every edge router. -/
def targets : List (Fin network.size × Bool) :=
  ((List.finRange network.size).filter isEdgeB).map (·, true)

/-- The edges, by position. -/
def edgeArr : Array (Edge network.size Bool) := edges.toArray

/-- The positions of the edges into each router. -/
def inEdges : Std.HashMap Nat (Array Nat) :=
  edges.zipIdx.foldl (fun m (e, j) => m.alter e.dst.val (fun a => some ((a.getD #[]).push j))) {}

/-- A chain back to `edge0_0` from edge `j`, through the first edge into each router. -/
def climb : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | f + 1, j, acc =>
    match edgeArr[j]? with
    | none => acc
    | some e =>
      if e.src.val = 1200 then j :: acc
      else match inEdges[e.src.val]? with
        | some a => climb f (a.getD 0 0) (j :: acc)
        | none => j :: acc

/-- The chains of each target: one through each edge into it (and `edge0_0`'s root, 20
times, for `edge0_0`). Only `chainsOk` is trusted. -/
def cert (f : Fin network.size × Bool) : List Chain :=
  if f.1.val = 1200 then List.replicate 20 { root := 2000, edges := [] }
  else ((inEdges[f.1.val]?).getD #[]).toList.map fun j => { root := 2000, edges := climb 5 j [] }

def chainsChk : Bool := targets.all fun f => chainsOk roots edges 19 f.1 f.2 (cert f)

theorem chainsChk_ok : chainsChk = true := by native_decide

def edgeKindsChk : Bool :=
  (List.finRange network.size).all fun i =>
    !isEdgeB i || kind i.val == 0 || kind i.val == 3 || kind i.val == 5

theorem edgeKindsChk_ok : edgeKindsChk = true := by native_decide

theorem edge_kind (i : Fin network.size) (hi : IsEdge network i) :
    kind i.val = 0 ∨ kind i.val = 3 ∨ kind i.val = 5 := by
  have h := edgeKindsChk_ok
  simp only [edgeKindsChk, List.all_eq_true] at h
  have := h i (List.mem_finRange i)
  have hb : isEdgeB i = true := by simp [isEdgeB, IsEdge] at hi ⊢; exact hi
  simp only [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at this
  rcases this with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem asPath_render {r : Route} {a : BgpAttrs} (ha : r.bgp = some a) :
    r.asPath.render = a.asPath.render := by
  simp [Route.asPath, ha]

/-- What the invariant and `Sel` give at an edge router. -/
theorem requirement_of (Y : Fin network.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (i : Fin network.size) (hi : IsEdge network i) (hS : Sel i (Y i)) :
    (∃ r, Selects (Y i) r) ∧ ∀ r, Selects (Y i) r → ValleyFree network i r := by
  obtain ⟨⟨r, hr, hrn, -⟩, hshort⟩ := hS
  refine ⟨⟨r, hr, hrn⟩, fun r ⟨hr, hrn⟩ => ?_⟩
  have hin : InBlock blk r := by simp [InBlock, blk, hrn]
  have hP : P i.val r := (Every.ofKeepsP (hY i)).2.2.1 r hr hin
  have hsh := hshort r (Array.mem_append_right _ hr) hrn
  unfold P at hP
  rcases edge_kind i hi with hk | hk | hk
  · rw [hk] at hP
    apply vf_empty hi
    cases ha : r.bgp with
    | some a => rw [asPath_render ha]; exact (hP.2 a ha).1
    | none => simp [Route.asPath, ha]; rfl
  · rw [hk] at hP hsh
    obtain ⟨-, -, a, ha, -, -, -, -, -, -, hf⟩ := hP
    apply vf_two hi
    rw [asPath_render ha]
    exact hf (hsh a ha)
  · rw [hk] at hP hsh
    obtain ⟨-, -, a, ha, -, -, -, -, -, -, hf⟩ := hP
    apply vf_four hi
    rw [asPath_render ha]
    exact hf (hsh a ha)

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model

attribute [local irreducible] network snapshot

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) := by
  refine Sol.G.eventuallyStable_chains (X := network.init) (fun v => keepsBlockP_empty)
    Sol.targets 19 Sol.cert ?_ _ ?_ (bothWays network F) F hk ?_
  · intro f hf
    have h := Sol.chainsChk_ok
    simp only [Sol.chainsChk, List.all_eq_true] at h
    exact h f hf
  · intro Y hY hQ i hi
    have hmem : (i, true) ∈ Sol.targets := by
      simp only [Sol.targets, List.mem_map, List.mem_filter, Prod.mk.injEq, and_true]
      refine ⟨i, ⟨List.mem_finRange i, ?_⟩, rfl⟩
      simp [Sol.isEdgeB, IsEdge] at hi ⊢; exact hi
    exact Sol.requirement_of Y hY i hi (hQ _ hmem)
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨⟨a, b⟩, hab, hx⟩ := hx
    obtain ⟨l, hl, hlb⟩ := hF _ hab
    have hne : a ≠ b := by
      intro h; subst h
      exact (Sol.f_links a l hl).2.1 hlb
    refine ⟨?_, ⟨a, b⟩, hab, ?_⟩
    · rcases hx with rfl | rfl
      · exact hne
      · exact Ne.symm hne
    · rcases hx with rfl | rfl <;> simp [LeanBatfish.Theory.IndexedCBGraph.sameLink]

end FatTree.Plain.K40
