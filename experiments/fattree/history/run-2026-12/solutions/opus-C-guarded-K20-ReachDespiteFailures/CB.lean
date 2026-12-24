import experiments.fattree.runs.trial.Glue
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# The CB-graph of a fat tree under `guarded`, and the property

The CB-roots: every router reaches its predicates 0 (it resolves its neighbors' addresses)
and 2 (its main RIB has its connected routes) in any update; `edge0_0` reaches 1 (it selects
the destination) once it has 2. The CB-edges: over each link the destination is to be carried
on (`giveLabel`), the receiver reaches 1 once the sender has 1 and the receiver has 0.
The property follows by `SystemCBGraph.eventuallyStable_chains`.
-/

namespace FatTree.GuardedProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

section
variable (N : Network) (role : Nat → Nat)

def cbRoots : List (Root N.size Nat) :=
  (List.finRange N.size).flatMap fun (v : Fin N.size) =>
    [{ router := v, concl := 0 }, { router := v, concl := 2 }] ++
      (if role v.val = 0 then [{ router := v, own := [2], concl := 1 }] else [])

def cbEdges : List (Edge N.size Nat) :=
  (List.finRange N.size).flatMap fun (v : Fin N.size) =>
    N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size then
        if giveLabel (10 * role l.sender + role v.val) && role v.val != 0 && l.sender != v.val then
          some { src := ⟨l.sender, h⟩, prem := 1, dst := v, own := [0], concl := 1 }
        else none
      else none

/-- The predicates the property needs: every edge router selects the destination. -/
def targets : List (Fin N.size × Nat) :=
  ((List.finRange N.size).filter fun v => tier (hostOf N v) == some 0).map (·, 1)

/-- The chains, found by search (not trusted: `chainsOk` checks them). -/
def cert (f : Fin N.size × Nat) : List Chain :=
  findChains (cbRoots N role) (cbEdges N role) 10 f.1 f.2

end

variable {N : Network} {role : Nat → Nat}

/-- **The CB-graph.** -/
def graph (hf : Facts N role) : SystemCBGraph N.system (Quiet N) Nat {} where
  Inv v x := KeepsBlockP block (P (role v)) x
  Q := Q N
  roots := cbRoots N role
  edges := cbEdges N role
  edge_ne e he := by
    obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
    obtain ⟨l, _, he⟩ := List.mem_filterMap.mp he
    split at he
    · split at he
      · rename_i h hc
        simp only [Option.some.injEq] at he
        subst he
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        intro heq
        exact hc.2 (congrArg Fin.val heq)
      · cases he
    · cases he
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update hf v Y x hx hY
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨v, _, hr⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with (rfl | rfl) | hr
    · exact root_zero hf v Y
    · exact root_two hf v Y
    · split at hr
      · rename_i h0
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        subst hr
        exact root_e0 hf v h0 Y hY (hown 2 (by simp))
      · cases hr
  edge_update e he Y x hx hY hQ hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
    obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
    split at he
    · split at he
      · rename_i h hc
        simp only [Option.some.injEq] at he
        subst he
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        exact edge_one hf v (Array.mem_toList_iff.mp hl) hc.1.1 hc.1.2 ⟨l.sender, h⟩ rfl Y hY hQ
          (hown 0 (by simp))
      · cases he
    · cases he

/-- **The property**, from the facts, the chains and the absence of links from a router to
itself. -/
theorem reach_of (hf : Facts N role)
    (hcert : (targets N).all (fun f => chainsOk (cbRoots N role) (cbEdges N role) 9 f.1 f.2
      (cert N role f)) = true)
    (hnoself : ∀ v : Fin N.size, ∀ l ∈ N.routers[v].bgpLinks, l.sender ≠ v.val)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length ≤ 9) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (ReachDespiteFailures.Requirement N) := by
  refine (graph hf).eventuallyStable_chains (fun _ => keepsBlockP_empty) (targets N) 9
    (cert N role) (fun f hf' => List.all_eq_true.mp hcert f hf') _ ?_ (bothWays N F) F hk ?_
  · intro Y _ hQ i hi
    have hmem : (i, 1) ∈ targets N := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Prod.mk.injEq, and_true, exists_eq_right]
      simpa [IsEdge] using hi
    obtain ⟨r, hr, hn, _⟩ := hQ _ hmem
    exact ⟨r, hr, hn⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨bl, hbl, hs⟩ := hF _ hij
    have hne : i ≠ j := by
      intro h
      subst h
      exact hnoself i bl hbl hs
    rcases hx with rfl | rfl
    · refine ⟨hne, (i, j), hij, ?_⟩
      simp [sameLink]
    · refine ⟨Ne.symm hne, (i, j), hij, ?_⟩
      simp [sameLink]

end FatTree.GuardedProof
