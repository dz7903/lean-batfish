import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Graph

/-!
# V for the fat tree with 4 pods, policy `guarded`

By a converges-before graph (`Proof.G`, a `SystemCBGraph`): the invariant keeps every route
for the destination among routes that are all valley-free (`Proof.U`), and the CB-graph
connects, for every router, the predicate that it selects a route for the destination.
-/

namespace FatTree.Guarded.K4

namespace Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

theorem mem_rootList {r : Root network.size Ix} (h : r ∈ rootList) :
    (r.own = [] ∧ r.concl = .conn) ∨ (origChk r.router = true ∧ r.own = [.conn] ∧ r.concl = .sel) := by
  simp only [rootList, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ⟨v, _, rfl⟩ | ⟨v, ⟨_, hv⟩, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hv, rfl, rfl⟩

theorem mem_edgeList {e : Edge network.size Ix} (h : e ∈ edgeList) :
    edgeChk e.src e.dst = true ∧ e.prem = .sel ∧ e.own = [.conn] ∧ e.concl = .sel := by
  simp only [edgeList, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨u, _, v, ⟨_, hv⟩, rfl⟩ := h
  exact ⟨hv, rfl, rfl, rfl⟩

/-- The CB-graph. -/
def G : SystemCBGraph network.system (FatTree.Quiet network) Ix ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := rootList
  edges := edgeList
  edge_ne e he := by
    have h := (mem_edgeList he).1
    simp only [edgeChk, Bool.and_eq_true, bne_iff_ne] at h
    exact h.1.1.1.1
  inv_empty v := inv_empty' v
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hstep, hupd⟩ := stepOf v Y
    rw [hupd]
    exact step_inv hY hstep
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    rcases mem_rootList hr with ⟨_, hc⟩ | ⟨ho, hown', hc⟩
    · rw [hc]; exact root_conn r.router Y hY
    · rw [hc]
      exact root_sel r.router ho Y hY (hown .conn (by simp [hown']))
  edge_update e he Y x hx hY hsrc hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨hchk, hp, ho, hc⟩ := mem_edgeList he
    rw [hc]
    rw [hp] at hsrc
    exact edge_sel e.src e.dst hchk Y hY hsrc (hown .conn (by simp [ho]))

/-- Every router's `sel` is connected to the CB-roots, by computation. -/
theorem connected_sel : ∀ v : Fin network.size, connected rootList edgeList v .sel = true := by
  native_decide

end Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph Proof

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) := by
  refine G.eventuallyStable (fun v => inv_empty' v)
    ((List.finRange network.size).map fun v => (v, Ix.sel))
    (fun f hf => ?_) _ ?_
  · simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact Connected.of_connected (connected_sel v)
  · intro Y hY hQ i
    have hsel : Qsel i (Y i) := hQ (i, .sel) (by simp)
    obtain ⟨r, hr, hrn, _⟩ := hsel
    refine ⟨⟨r, hr, hrn⟩, fun r' ⟨hr', hr'n⟩ => ?_⟩
    have hU := mem_U_of_best (hY i).1 hr' hr'n
    have := Array.all_eq_true'.mp (facts i).vf r' hU
    simp only [hr'n, blk, beq_self_eq_true, Bool.not_true, Bool.false_or] at this
    exact valleyFree_of_vfB this

end FatTree.Guarded.K4
