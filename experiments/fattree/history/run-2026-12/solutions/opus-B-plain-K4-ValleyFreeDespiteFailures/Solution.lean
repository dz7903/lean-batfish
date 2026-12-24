import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# VF for the fat tree with 4 pods under `plain`, by a converges-before graph

The CB-graph (`graph`, a `SystemCBGraph`):

* invariant: every route a router holds for the destination is among the finite set `U` of its
  routes, computed as a closure and checked by `blockRouterCheck` (`Defs.lean`);
* converged predicates: `conn` (the main RIB resolves the neighbors' addresses and holds the
  connected routes for the destination) and `best` (the router selects a route for the
  destination of AS-path length at most its distance from `edge0_0`, which it exports, and all
  its best paths and main-RIB BGP routes for the destination are that short);
* CB-roots: `conn` at every router; `best` at `edge0_0`, given its `conn`;
* CB-edges: `best` from `u` to `v` along each link where `v` is one hop further, given `v`'s
  `conn`.

Every edge router ends two link-disjoint chains (`chainsOk`), so with one failed link the
conclusion follows from `SystemCBGraph.eventuallyStable_chains`. A short route at an edge
router is valley-free (`finalCheck`).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

theorem mem_rootsL {r : Root network.size Pr} (hr : r ∈ rootsL) :
    (r.own = [] ∧ r.concl = .conn) ∨ (r.router = o12 ∧ r.own = [.conn] ∧ r.concl = .best) := by
  simp only [rootsL, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hr
  rcases hr with ⟨v, rfl⟩ | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩

theorem mem_edgesL {e : Edge network.size Pr} (he : e ∈ edgesL) :
    edgeCheck e.src e.dst = true ∧ e.prem = .best ∧ e.own = [.conn] ∧ e.concl = .best := by
  simp only [edgesL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter] at he
  obtain ⟨v, u, hu, rfl⟩ := he
  exact ⟨hu, rfl, rfl, rfl⟩

/-- **The CB-graph.** -/
def graph : SystemCBGraph network.system (Quiet network) Pr ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := rootsL
  edges := edgesL
  edge_ne e he := by
    obtain ⟨_, hvo, ⟨l, hl, hlu⟩, _⟩ := edge_facts (mem_edgesL he).1
    intro h
    exact (link_facts hl).1 (by rw [hlu, h])
  inv_empty _ := keepsBlock_empty
  inv_update v Y x hx hY := by
    subst hx
    obtain ⟨st, hst, heq⟩ := update_step v Y
    show Inv v (network.system.update v Y #[])
    rw [heq]
    exact inv_step hY hst
  root_update r hr Y x hx hY hown := by
    subst hx
    rcases mem_rootsL hr with ⟨_, hc⟩ | ⟨hro, ho, hc⟩
    · rw [hc]
      exact conn_update r.router Y
    · rw [hc]
      rw [ho] at hown
      have h := hown .conn (by simp)
      rw [hro] at h ⊢
      exact origin_update hY h
  edge_update e he Y x hx hY hsrc hown := by
    subst hx
    obtain ⟨hchk, hp, ho, hc⟩ := mem_edgesL he
    rw [hp] at hsrc
    rw [ho] at hown
    rw [hc]
    exact edge_update hchk hY hsrc (hown .conn (by simp))

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph Sol

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) := by
  refine graph.eventuallyStable_chains (X := network.init) (fun _ => keepsBlock_empty) targetsL 1
    cert (fun f hf => List.all_eq_true.mp chains_ok f hf) _ ?_ (bothWays network F) F hk ?_
  · intro Y hY hQ i hi
    have hmem : (i, Pr.best) ∈ targetsL := by
      simp only [targetsL, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Prod.mk.injEq, and_true, exists_eq_right]
      simpa [IsEdge] using hi
    have hq : QBest i (Y i) := hQ _ hmem
    refine ⟨?_, fun r ⟨hrB, hrn⟩ => ?_⟩
    · obtain ⟨r, hrB, hrblk, _⟩ := hq.1
      exact ⟨r, hrB, blk_iff.mp hrblk⟩
    · have hrblk : blk r.network = true := blk_iff.mpr hrn
      have hrU : r ∈ U i.val := (Every.ofKeeps (hY i)).2.2.1 r hrB hrblk
      have hshort := hq.2 r (Array.mem_append_left _ hrB) hrblk
      have h := finalCheck_ok i
      simp only [finalCheck, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      have h := Array.all_eq_true'.mp (h.resolve_left (by simpa [IsEdge] using hi)) r hrU
      simp only [hrblk, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at h
      rcases h with ⟨hb, hns⟩ | h
      · exact absurd (hshort hb) hns
      · exact valleyFree_of h
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨a, b⟩, hab, hx⟩ := hx
    obtain ⟨l, hl, hlb⟩ := hF _ hab
    have hne : a ≠ b := by
      intro h
      exact (link_facts hl).1 (by rw [hlb, h])
    refine ⟨?_, (a, b), hab, ?_⟩
    · rcases hx with rfl | rfl
      · exact hne
      · exact Ne.symm hne
    · rcases hx with rfl | rfl <;> simp [sameLink]

end FatTree.Plain.K4
