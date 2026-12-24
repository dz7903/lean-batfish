import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# RF for the fat tree with 4 pods, policy `irregular`, by a CB-graph

The CB-graph (`graph`, a `SystemCBGraph` of `network.system`):

* invariant: each router's routes for the destination are among its menu (`Graph.U`), and all
  its routes are usable for forwarding;
* predicates: `ready` (the next hops of the router's sessions resolve), `conn` (`edge0_0`'s main
  RIB has its connected route for the destination), `has` (the router's best path for the
  destination is one of its menu's, kept for export);
* CB-roots: `ready` at every router, `conn` at `edge0_0`, and `has` at `edge0_0` from `conn`;
* CB-edges: `has` crosses each session that passes `edgeOkB`, with the receiver `ready`.

Every edge router ends two link-disjoint chains (`cert`, checked by `chainsOk`), so its `has`
is eventually stable when any one link fails (`SystemCBGraph.eventuallyStable_chains`).
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph FatTree

/-- The converged predicates. -/
def Q (v : Fin N.size) : Pred → RouterState → Prop
  | .ready => ReadyQ N v
  | .conn => ConnQ N U dst mAdm v
  | .has => HasQ N U dst mAdm v

/-! ## Checks by computation -/

theorem stepCheck_ok : N.stepCheck = true := by native_decide

theorem routers_all :
    (List.finRange N.size).all (fun v => routerChecks N U dst mAdm v && readyOkB N v) = true := by
  native_decide

theorem routers_ok (v : Fin N.size) :
    routerChecks N U dst mAdm v = true ∧ readyOkB N v = true := by
  have := List.all_eq_true.mp routers_all v (List.mem_finRange v)
  simpa using this

theorem v0_ok : connOkB N dst mAdm v0 = true ∧ originOkB N U dst mAdm v0 = true := by
  native_decide

theorem no_self_all :
    (List.finRange N.size).all (fun i => N.routers[i].bgpLinks.all (·.sender != i.val)) = true := by
  native_decide

theorem no_self (i : Fin N.size) : ∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val := by
  intro l hl
  have := List.all_eq_true.mp no_self_all i (List.mem_finRange i)
  have := Array.all_eq_true'.mp this l hl
  simpa using this

theorem certs_all : targets.all (fun f => chainsOk roots edges 1 f.1 f.2 (cert f)) = true := by
  native_decide

theorem certs_ok : ∀ f ∈ targets, chainsOk roots edges 1 f.1 f.2 (cert f) = true :=
  fun f hf => List.all_eq_true.mp certs_all f hf

theorem edge_targets (i : Fin N.size) (hi : IsEdge N i) : (i, Pred.has) ∈ targets := by
  unfold targets
  refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
  unfold IsEdge at hi
  simp [hi]

/-! ## Membership in the roots and edges -/

theorem mem_edges {e : Edge N.size Pred} (he : e ∈ edges) :
    edgeOkB N U dst mAdm e.src e.dst = true ∧ e.prem = .has ∧ e.own = [.ready] ∧
      e.concl = .has := by
  unfold edges at he
  obtain ⟨v, -, he⟩ := List.mem_flatMap.mp he
  obtain ⟨u, -, he⟩ := List.mem_filterMap.mp he
  split at he
  · rename_i hok
    cases he
    exact ⟨hok, rfl, rfl, rfl⟩
  · cases he

theorem mem_roots {r : Root N.size Pred} (hr : r ∈ roots) :
    (r.concl = .ready ∧ r.own = []) ∨ (r.router = v0 ∧ r.concl = .conn ∧ r.own = []) ∨
      (r.router = v0 ∧ r.concl = .has ∧ r.own = [.conn]) := by
  unfold roots readyRoots at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    exact Or.inl ⟨rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

/-! ## The CB-graph -/

instance : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

theorem upd (v : Fin N.size) (Y : N.system.States) (x : N.system.Input) (hx : Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y x = st := by
  have hx : x = #[] := hx
  subst hx
  exact update_ok N stepCheck_ok v Y #[] (by simp)

theorem inv_empty (v : Fin N.size) : Inv N U dst v {} :=
  ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes]⟩

def graph : SystemCBGraph N.system (Quiet N) Pred ({} : RouterState) where
  Inv := Inv N U dst
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨l, hl, hs⟩ := edgeOkB_link (mem_edges he).1
    intro heq
    exact no_self e.dst l hl (by rw [hs, heq])
  inv_empty := inv_empty
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, heq⟩ := upd v Y x hx
    rw [heq]
    exact (step_facts (routers_ok v).1 hY hst).1
  root_update r hr Y x hx hY hown := by
    obtain ⟨st, hst, heq⟩ := upd r.router Y x hx
    rw [heq]
    rcases mem_roots hr with ⟨hc, -⟩ | ⟨hv, hc, -⟩ | ⟨hv, hc, ho⟩
    · rw [hc]
      exact ready_root (routers_ok _).1 (routers_ok _).2 hY hst
    · rw [hc]
      rw [hv] at hst ⊢
      exact conn_root (routers_ok v0).1 v0_ok.1 hY hst
    · rw [hc]
      have hconn : Q r.router .conn (Y r.router) := hown .conn (by simp [ho])
      rw [hv] at hst hconn ⊢
      exact has_of_cand (routers_ok v0).1 hY hst
        (fun _ _ hp hc => cand_of_origin v0_ok.2 hconn hp hc)
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨st, hst, heq⟩ := upd e.dst Y x hx
    rw [heq]
    obtain ⟨hok, hp, ho, hc⟩ := mem_edges he
    rw [hc]
    have hu : Q e.src .has (Y e.src) := hp ▸ hprem
    have hv : Q e.dst .ready (Y e.dst) := hown .ready (by simp [ho])
    exact has_of_cand (routers_ok e.dst).1 hY hst
      (fun _ _ _ hc => cand_of_edge hok hu hv hc)

end FatTreeTrial

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model FatTreeTrial

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  refine graph.eventuallyStable_chains (X := network.init) (fun v => inv_empty v) targets 1 cert
    certs_ok (ReachDespiteFailures.Requirement network) ?_ (bothWays network F) F hk ?_
  · intro Y _ hQ i hi
    obtain ⟨b, hb, hbL, -⟩ := hQ (i, .has) (edge_targets i hi)
    exact ⟨b, hb, hbL⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hs⟩ := hF (i, j) hij
    have hne : i ≠ j := by
      intro h
      subst h
      exact no_self i l hl hs
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [LeanBatfish.Theory.IndexedCBGraph.sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [LeanBatfish.Theory.IndexedCBGraph.sameLink]⟩

end FatTree.Irregular.K4
