import experiments.fattree.runs.trial.Proof

/-!
# The CB-graph, and eventual stability from it

`graph` gathers the verification conditions of `Proof.lean` into a `SystemCBGraph`; the
requirement follows from the invariant and the predicates `route` of all routers, which the
CB-graph connects (`chainsOk`, checked in `allChecks`). Eventual stability is the library's
`SystemCBGraph.eventuallyStable`.
-/

namespace FatTree.Open.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

section
variable {N : Network} {Ut : Array (Array Route)}

theorem mem_cbRoots {r : Root N.size Idx} (hr : r ∈ cbRoots N) :
    (r.own = [] ∧ r.concl = .nh) ∨
      ∃ h : e00 < N.size, r.router = ⟨e00, h⟩ ∧ r.own = [.nh] ∧ r.concl = .route := by
  simp only [cbRoots, rootsOf, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨v, _, rfl⟩ | hr
  · exact Or.inl ⟨rfl, rfl⟩
  · split at hr
    · rename_i h
      simp only [List.mem_singleton] at hr
      subst hr
      exact Or.inr ⟨h, rfl, rfl, rfl⟩
    · cases hr

/-- **The CB-graph.** -/
def graph (hN : allChecks N Ut = true) :
    SystemCBGraph N.system (Open N) Idx ({} : RouterState) where
  Inv := Inv N Ut
  Q := Q N Ut
  roots := cbRoots N
  edges := cbEdges N Ut
  edge_ne e he := edge_ne he
  inv_empty _ := keepsBlock_empty
  inv_update v Y _ hx hY := inv_update hN v Y hx hY
  root_update r hr Y _ hx hY hown := by
    rcases mem_cbRoots hr with ⟨_, hc⟩ | ⟨h, hrt, ho, hc⟩
    · rw [hc]
      exact nh_update hN r.router Y hx
    · obtain ⟨router, own, concl⟩ := r
      simp only at hrt ho hc
      subst hrt ho hc
      exact root_update hN h Y hx hY (hown .nh (by simp))
  edge_update e he Y _ hx hY hsrc hown := edge_update hN he Y hx hY hsrc hown

theorem fromOrigin_of {r : Route} (h : fromOriginB r = true) : FromOrigin r := by
  unfold fromOriginB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · split at h
    · rename_i re hre
      exact Or.inr ⟨re, hre, h⟩
    · cases h

/-- **Eventual stability**, for any network that passes the checks. -/
theorem reach_of_checks (hN : allChecks N Ut = true) :
    N.system.EventuallyStable (Open N) N.init (ReachOrigin.Requirement N) := by
  refine (graph hN).eventuallyStable (X := N.init) (fun _ => keepsBlock_empty)
    ((List.finRange N.size).map fun v => (v, Idx.route)) ?_ _ ?_
  · intro f hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    have := connected_of_chainsOk (F := []) ((checks hN).2.2.2.2 v) [] (by simp) (by simp)
    simpa [graph] using this
  · intro Y hY hQ i
    obtain ⟨r, hr, hrG⟩ : Q N Ut i .route (Y i) :=
      hQ (i, .route) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    have hrd : r.network = dst := by
      have := (Array.mem_filter.mp hrG).2
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    refine ⟨⟨r, hr, hrd⟩, fun s ⟨hs, hsd⟩ => ?_⟩
    have hsU : s ∈ U Ut i.val :=
      (Every.ofKeeps (hY i)).2.2.1 s hs (by simp [InBlock, block, hsd])
    exact fromOrigin_of ((facts hN i).origin s hsU hsd)

end

end FatTree.Open.K12.Proof
