import experiments.fattree.runs.trial.Learn
import experiments.fattree.runs.trial.Exports
import experiments.fattree.spec.Properties.EdgeValleyFree
set_option linter.unusedSimpArgs false

/-!
# The invariant and the converged predicates of the CB-graph
-/

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model

/-- The tiers along a shortest path from `edge0_0` to a router at distance `k`, without the
router itself. -/
def T : Nat → List Nat
  | 0 => []
  | 1 => [0]
  | 2 => [0, 1]
  | 3 => [0, 1, 2]
  | _ => [0, 1, 2, 1]

section
variable (N : Network)

/-- The tiers of the ASes of an AS path, from the origin. -/
def asTier (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => tierOfAs N a
  | _, _ => none

/-- The tiers of the ASes of an AS path, from the origin. -/
def tiersOf (p : AsPath) : Option (List Nat) := p.toList.reverse.mapM (asTier N)

theorem pathTiers_eq (i : Fin N.size) (r : Route) :
    pathTiers N i r = (tiersOf N r.asPath).bind fun ts => (tier (hostOf N i)).map fun t => ts ++ [t] := by
  show (do let ts ← tiersOf N r.asPath; let t ← tier (hostOf N i); pure (ts ++ [t])) = _
  cases tiersOf N r.asPath <;> cases tier (hostOf N i) <;> rfl

theorem tiersOf_prepend (a : Nat) (p : AsPath) :
    tiersOf N (#[AsSet.single a] ++ p) = (tiersOf N p).bind fun ts => (tierOfAs N a).map fun t => ts ++ [t] := by
  unfold tiersOf
  simp only [Array.toList_append, List.reverse_append, AsSet.single]
  rw [List.mapM_append]
  simp [bind, pure, Option.bind]
  cases List.mapM (asTier N) p.toList.reverse <;> simp [asTier] <;> cases tierOfAs N a <;> rfl

variable (d : Fin N.size → Nat) (asn : Fin N.size → Nat)

/-- A route at `v` whose AS path is a walk toward `edge0_0`: each AS of it belongs to a router
no farther from `edge0_0` than the rest of the path, and a path as short as `v`'s distance
climbs the tiers as a shortest path does. -/
structure Good (v : Fin N.size) (x : Route) : Prop where
  len : d v ≤ x.asPath.size
  pos : ∀ k (h : k < x.asPath.size), ∃ w, x.asPath[k] = AsSet.single (asn w) ∧ d w + k + 1 ≤ x.asPath.size
  shape : x.asPath.size = d v → tiersOf N x.asPath = some (T (d v))

theorem good_prepend {v k : Fin N.size} {x y : Route} (hx : Good N d asn k x)
    (hy : y.asPath = #[AsSet.single (asn k)] ++ x.asPath) (hd : d v ≤ d k + 1)
    (hshape : d v = d k + 1 → ∃ t, tierOfAs N (asn k) = some t ∧ T (d k) ++ [t] = T (d v)) :
    Good N d asn v y := by
  have hsize : y.asPath.size = x.asPath.size + 1 := by rw [hy]; simp; omega
  constructor
  · have := hx.len; omega
  · intro j hj
    cases j with
    | zero => exact ⟨k, by simp [hy], by have := hx.len; omega⟩
    | succ j =>
      have hj' : j < x.asPath.size := by omega
      obtain ⟨w, hw, hle⟩ := hx.pos j hj'
      refine ⟨w, ?_, by omega⟩
      have : y.asPath[j + 1] = x.asPath[j] := by
        simp only [hy]
        rw [Array.getElem_append_right (by simp)]
        simp
      rw [this, hw]
  · intro h
    have h1 : x.asPath.size = d k := by have := hx.len; omega
    have h2 : d v = d k + 1 := by have := hx.len; omega
    obtain ⟨t, ht, hT⟩ := hshape h2
    rw [hy, tiersOf_prepend, hx.shape h1, ht]
    simp [hT]

theorem upThenDown_T {k : Nat} (hk : k ≠ 3) : UpThenDown (T k ++ [0]) := by
  match k, hk with
  | 0, _ => exact ⟨[0], [], by simp [T], by simp, by simp⟩
  | 1, _ => exact ⟨[0, 0], [], by simp [T], by simp, by simp⟩
  | 2, _ => exact ⟨[0, 1], [0], by simp [T], by simp, by simp⟩
  | k + 4, _ => exact ⟨[0, 1, 2], [1, 0], by simp [T], by simp, by simp⟩

theorem valleyFree_of_good {v : Fin N.size} {x : Route} (hx : Good N d asn v x)
    (hlen : x.asPath.size = d v) (htier : tier (hostOf N v) = some 0) (hd : d v ≠ 3) :
    ValleyFree N v x :=
  ⟨T (d v) ++ [0], by rw [pathTiers_eq, hx.shape hlen, htier]; rfl, upThenDown_T hd⟩

end

end FatTree.PlainProof
