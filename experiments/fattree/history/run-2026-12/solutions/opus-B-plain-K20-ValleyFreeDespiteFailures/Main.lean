import experiments.fattree.runs.trial.Graph

/-!
# Edge routers keep valley-free routes despite failures, from the CB-graph

The conclusion is `SystemCBGraph.eventuallyStable_chains`: each edge router's `best` ends more
than `k` link-disjoint chains of the CB-graph, checked by computation (`chainsOk`).
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph FatTree

section
variable (N : Network)

/-- The targets: `best` at every edge router. -/
def targets : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun v => tier (hostOf N v) == some 0).map fun v => (v, .best)

theorem host_eq (i : Fin N.size) : host N i.val = hostOf N i := by
  simp [host, hostOf, Array.getElem?_eq_getElem i.isLt]

variable {N} {e0 : Nat} {R0 C0 : Route}

theorem requirement_of (Y : N.system.States) (hY : ∀ v : Fin N.size, Inv N e0 R0 C0 v.val (Y v))
    (hQ : ∀ f ∈ targets N, Q N e0 C0 f.1.val f.2 (Y f.1)) :
    EdgeValleyFreeDespiteFailures.Requirement N Y := by
  intro i hi
  have hmem : (i, Idx.best) ∈ targets N := by
    simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and, Prod.mk.injEq,
      and_true]
    exact ⟨i, by simpa [IsEdge] using hi, rfl⟩
  obtain ⟨hex, hlen⟩ := hQ _ hmem
  refine ⟨hex, fun r ⟨hr, hrn⟩ => ?_⟩
  obtain ⟨a, ha, _, _, _, hpo, _, _⟩ := (hY i).1 r hr hrn
  have hl : a.asPath.length = dist N i := by
    have := hlen r hr hrn; simpa [Route.asPath, ha] using this
  obtain ⟨⟨ts, hts, hutd, _⟩, _⟩ := hpo.2 hl
  have ht : tierN N i = 0 := by
    simp only [tierN, host_eq]
    simp only [IsEdge] at hi
    rw [hi]; rfl
  rw [ht] at hutd
  refine ⟨ts ++ [0], ?_, hutd⟩
  unfold tiersOf at hts
  simp only [IsEdge] at hi
  simp only [pathTiers, Route.asPath, ha, Option.map_some, Option.getD_some, hi]
  generalize hm : (List.mapM (m := Option) _ a.asPath.toList.reverse : Option (List Nat)) = m
  have : m = some ts := by rw [← hm]; exact hts
  subst this
  rfl

theorem bothWays_ok (G : GlobalFacts N e0 R0 C0) (F : List (Fin N.size × Fin N.size))
    (hF : ∀ l ∈ F, Link N l.1 l.2) :
    ∀ x ∈ bothWays N F, x.1 ≠ x.2 ∧ ∃ y ∈ F, sameLink x y = true := by
  intro x hx
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  obtain ⟨l, hl, hs⟩ := hF _ hij
  have L := linkFacts_of ((G.routers i).links l hl)
  have hne : i ≠ j := by
    intro h; apply L.ne; rw [hs, ← h]
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

/-- **The theorem, for any fat tree that passes the checks.** -/
theorem valleyFree_of (G : GlobalFacts N e0 R0 C0) (k : Nat) (cert : Fin N.size × Idx → List Chain)
    (hcert : ((targets N).all fun f => chainsOk (rootList N e0) (edgeList N) k f.1 f.2 (cert f))
      = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (EdgeValleyFreeDespiteFailures.Requirement N) := by
  refine (graph G).eventuallyStable_chains (X := N.init) (fun v => inv_empty N e0 R0 C0 v.val)
    (targets N) k cert ?_ _ (fun Y hY hQ => requirement_of Y hY hQ) (bothWays N F) F hk
    (bothWays_ok G F hF)
  intro f hf
  exact List.all_eq_true.mp hcert f hf

end

end FatTreeVF
