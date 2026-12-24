import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Keep
import experiments.fattree.runs.trial.Edge

/-!
# R. Every router reaches the destination (4 pods, policy `plain`)

The proof is a converges-before graph of the network (`Sol.cbGraph`, a `SystemCBGraph`):

* the invariant is `KeepsBlockP` with the symbolic interfaces `Intf` (`Defs.lean`): at
  `edge0_0` its connected route and its own BGP route; elsewhere learned routes whose AS path
  either is a shortest path to the router (a regex on its rendering, and its length) or is
  longer than one;
* the converged predicates: `false`, the router's base routes are in its main RIB (so its
  neighbors' addresses resolve); `true`, the router selects a shortest path (`Sel`);
* CB-roots `false` at every router and `true` at `edge0_0`; CB-edges `true` along every link of a
  shortest path.

The conditions on the routes the links carry are proved by the SMT solver (`Keep.lean`,
`link_classes`), and so is the condition on which route a router selects (`Edge.dominates`).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
open IndexedCBGraph

theorem edge_ne_of_mem {e : Edge network.size Bool} (he : e ∈ edges) : e.src ≠ e.dst := by
  obtain ⟨_, _, _, _, l, hl, hls, _⟩ := mem_edges he
  intro h
  have hlinks := of_allRouters chk_links e.dst
  simp only [Bool.and_eq_true, Array.all_eq_true', bne_iff_ne, ne_eq] at hlinks
  exact (hlinks l hl).1.1.1.1.2 (by rw [hls, h])

/-- **The converges-before graph of the network.** -/
def cbGraph : SystemCBGraph network.system (Quiet network) Bool ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := fun _ he => edge_ne_of_mem he
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := fun v Y x hx hY => inv_update linkVc origin_vc v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    rcases mem_roots hr with ⟨_, hc⟩ | ⟨h12, ho, hc⟩
    · rw [hc]; exact root_false r.router Y x hx
    · rw [hc]
      have hv : r.router = v12 := Fin.ext h12
      have hconn := hown false (by rw [ho]; simp)
      rw [hv] at hx hconn ⊢
      have hconn' : HasConn (Y v12) := by
        have h : Q v12 false (Y v12) = if v12.val = 12 then HasConn (Y v12) else _ := rfl
        rw [h, if_pos rfl] at hconn
        exact hconn
      exact root_true12 linkVc Y x hx hY hconn'
  edge_update := by
    intro e he Y x hx hY hsrc hown
    obtain ⟨hv, hprem, ho, hc, l, hl, hls, hd⟩ := mem_edges he
    rw [hc]
    rw [hprem] at hsrc
    have hres := hown false (by rw [ho]; simp)
    have hres' : Resolves e.dst (Y e.dst) := by
      have h : Q e.dst false (Y e.dst) =
          if e.dst.val = 12 then HasConn (Y e.dst) else Resolves e.dst (Y e.dst) := rfl
      rw [h, if_neg hv] at hres
      exact hres
    exact edge_true linkVc hv hl hls hd Y x hx hY hsrc hres'

theorem selects_of_QB {v : Fin network.size} {x : RouterState} (h : QB v x) :
    ∃ r, FatTree.Selects x r := by
  unfold QB at h
  split at h
  · obtain ⟨b, hb, hbn, _⟩ := h
    exact ⟨b, hb, hbn⟩
  · obtain ⟨⟨b, hb, hbn, _⟩, _⟩ := h
    exact ⟨b, hb, hbn⟩

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  refine Sol.cbGraph.eventuallyStable (fun _ => keepsBlockP_empty)
    ((List.finRange network.size).map fun v => (v, true)) ?_ _ ?_
  · intro f hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    exact Connected.of_connected (List.all_eq_true.mp Sol.connected_all v (List.mem_finRange v))
  · intro Y _ hQ i
    exact Sol.selects_of_QB (hQ (i, true) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

end FatTree.Plain.K4
