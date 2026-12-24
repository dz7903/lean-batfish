import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# RF for the fat tree with 12 pods, policy `guarded`, by a converges-before graph

The CB-graph (`Sol.G`): each router has two converged predicates, `conn` (its main RIB resolves
the next hops of its sessions, and holds its own route for the destination) and `sel` (it
selects a route for the destination). Every router reaches `conn` in every update (CB-roots);
`edge0_0` reaches `sel` once it holds `conn` (a CB-root); and over every link on which the
destination passes (computed), a router reaches `sel` once its neighbor holds `sel` and its own
state `conn` (CB-edges). The invariant bounds the routes for the destination each router may
hold to a computed finite list. Every edge router ends 6 pairwise link-disjoint chains
(checked by computation), so any 5 failed links leave one, and the conclusion is
`SystemCBGraph.eventuallyStable_chains`.
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

namespace Sol

attribute [local irreducible] network e00



instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

theorem edges_facts {e : Edge n Idx} (he : e ∈ edges) :
    edgeOkB e.src.val e.dst.val = true ∧ e.src.val ≠ e.dst.val ∧ e.prem = .sel ∧
      e.concl = .sel ∧ e.own = [.conn] := by
  have h := edges_ok
  unfold edgesB at h
  rw [List.all_eq_true] at h
  have := h e he
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  exact ⟨h1, h2, h3, h4, h5⟩

theorem update_eq (v : Fin n) (Y : Fin n → RouterState) (x : Input) :
    network.system.update v Y x = (R v).update network.routers (network.states Y) x := rfl

/-- The CB-graph. -/
def G : SystemCBGraph network.system (Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he h := (edges_facts he).2.1 (congrArg Fin.val h)
  inv_empty _ := ⟨keepsBlock_empty, allFwd_empty⟩
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, -, heq, hinv⟩ := upd (v := v) hY
    rw [heq]; exact hinv
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, heq, hinv⟩ := upd (v := r.router) hY
    rw [heq]
    unfold roots at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact conn_of hst hinv
    · rw [List.mem_singleton] at hr
      subst hr
      exact root_sel hst (hown .conn (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨hok, -, hprem, hconcl, hownl⟩ := edges_facts he
    obtain ⟨st, hst, heq, hinv⟩ := upd (v := e.dst) hY
    rw [heq, hconcl]
    rw [hprem] at hsrc
    exact edge_sel hok hY hst hsrc (hown .conn (by simp [hownl]))

theorem mem_targets {i : Fin n} (hi : IsEdge network i) : (i, Idx.sel) ∈ targets := by
  unfold targets
  refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
  have : tier (hostOf network i) = some 0 := hi
  simp [this]

theorem no_self {i j : Fin n} (h : Link network i j) : i ≠ j := by
  rintro rfl
  obtain ⟨l, hl, hs⟩ := h
  have := (linkB_parts ((routerB_parts i).2.2.2.2.2.2.2.1 l hl)).2.2.2.1
  exact this hs

end Sol

attribute [local irreducible] network Sol.e00 in
open Sol in
theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  have hcert : ∀ f ∈ targets, chainsOk G.roots G.edges 5 f.1 f.2 (cert f) = true := by
    have h := chains_ok
    unfold chainsB at h
    rw [List.all_eq_true] at h
    exact h
  refine G.eventuallyStable_chains (X := network.init) (fun _ => G.inv_empty _) targets 5 cert
    hcert _ ?_ (bothWays network F) F hk ?_
  · intro Y _ hQ i hi
    obtain ⟨r, hr, hrn, -⟩ := hQ (i, .sel) (mem_targets hi)
    exact ⟨r, hr, hrn⟩
  · intro x hx
    unfold bothWays at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := List.mem_flatMap.mp hx
    have hne := no_self (hF _ hij)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end FatTree.Guarded.K12
