import experiments.fattree.runs.trial.Graph

/-! # Chain certificates and the generic theorem -/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy LeanBatfish.Reasoning
  LeanBatfish.Theory.IndexedCBGraph FatTree

section
variable (N : Network) (o : Fin N.size)

def distN (k : Nat) : Nat := if h : k < N.size then dist N ⟨k, h⟩ else 0

/-- The senders one hop closer to `o`. -/
def downs (v : Nat) : List Nat :=
  ((N.routers[v]?.map (·.bgpLinks.toList)).getD []).filterMap fun l =>
    if l.sender < N.size && distN N l.sender + 1 == distN N v then some l.sender else none

/-- The position of each CB-edge, by its source and router. -/
def edgeIndex : Std.HashMap (Nat × Nat) Nat :=
  (edgesOf N).zipIdx.foldl (fun m (e, i) => m.insert (e.src.val, e.dst.val) i) {}

/-- The edges of a greedy path from `o` to router `k`. -/
def pathTo (idx : Std.HashMap (Nat × Nat) Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, k =>
    if k = o.val then [] else
    match (downs N k).head? with
    | some p => pathTo idx fuel p ++ [idx.getD (p, k) 0]
    | none => []

/-- The chains of predicate `f`: through each neighbor one hop closer to `o`. -/
def cert (m : Nat) (f : Fin N.size × Idx) : List Chain :=
  let idx := edgeIndex N
  if f.1 = o then List.replicate m { root := 0, edges := [] }
  else (downs N f.1.val).map fun a => { root := 0, edges := pathTo N o idx 5 a ++ [idx.getD (a, f.1.val) 0] }

/-- The targets: `.q` of every edge router. -/
def targets : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun v => FatTree.tier (hostOf N v) == some 0).map (·, .q)

/-- The chain check. -/
def chainsCheck (k : Nat) : Bool :=
  let R := rootsOf N o
  let E := edgesOf N
  let c := cert N o (k + 1)
  (targets N).all fun f => chainsOk R E k f.1 f.2 (c f)

end

theorem vf_generic (N : Network) (o : Fin N.size) (hN : netCheck N o = true)
    (hS : N.stepCheck = true) (k : Nat) (hc : chainsCheck N o k = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (EdgeValleyFreeDespiteFailures.Requirement N) := by
  let G := graph hN hS
  refine G.eventuallyStable_chains (fun v => inv_empty v) (targets N) k (cert N o (k + 1)) ?_
    (EdgeValleyFreeDespiteFailures.Requirement N) ?_ (bothWays N F) F hk ?_
  · intro f hf
    unfold chainsCheck at hc
    exact List.all_eq_true.mp hc f hf
  · intro Y hY hQ
    refine requirement_of hN Y hY fun v hv => hQ (v, .q) ?_
    simp [targets, hv]
  · intro x hx
    unfold bothWays at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨l, hl, hlj⟩ := hF _ hij
    obtain ⟨_, hne, _⟩ := linkCheck_spec ((routerFacts hN i).links l hl)
    have hne' : i ≠ j := fun h => hne (by subst h; exact Fin.ext hlj)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hne', (i, j), hij, by simp [sameLink]⟩
    · exact ⟨fun h => hne' h.symm, (i, j), hij, by simp [sameLink]⟩

end FatTreeVF
