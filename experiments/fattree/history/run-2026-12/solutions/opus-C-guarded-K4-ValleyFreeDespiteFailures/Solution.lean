import Crush.Frontend.Tactic
import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.CB
import experiments.fattree.runs.trial.Valley

/-!
# VF for the fat tree with 4 pods, policy `guarded`: valley-free routes despite one failed link

The proof is a converges-before graph of the network (`Proof.graph`, a `SystemCBGraph`):

* the invariant (`Proof.Inv`) is `KeepsBlockP` for the destination's block with symbolic
  interfaces (`Proof.P`: AS-path renderings, communities, flags), whose link conditions the SMT
  solver proves (`Proof.keepOk`, by `link_classes`);
* the converged predicates (`Proof.Q`) say that a router resolves its neighbors' next hops,
  that `edge0_0` has its connected route, and that a router selects a route for the
  destination; the CB-edges go up from `edge0_0` to the cores and down to every edge router,
  their deliveries proved by the solver (`Proof.deliverOk`);
* every edge router's `sel` ends two link-disjoint chains (checked by computation), so it
  converges when any one link fails (`eventuallyStable_chains`);
* the interfaces hold only valley-free routes (`Proof.valleyFree_of_P`).
-/

namespace FatTree.Guarded.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

namespace Proof

theorem size_pos : 0 < network.size := by rw [size_eq]; decide

/-- Router `k`. -/
def fin (k : Nat) : Fin network.size := ⟨k % network.size, Nat.mod_lt _ size_pos⟩

theorem fin_val {k : Nat} (h : k < 20) : (fin k).val = k := by
  simp [fin, size_eq, Nat.mod_eq_of_lt h]

/-- The CB-roots: `conn` at every router; `orig`, then `sel`, at `edge0_0`. -/
def roots : List (Root network.size Ix) :=
  (List.range 20).map (fun k => { router := fin k, concl := .conn }) ++
  [{ router := fin 12, concl := .orig }, { router := fin 12, own := [.orig], concl := .sel }]

/-- The CB-edges: `sel` over each link of `cbLinks`, with the receiver's `conn`. -/
def edges : List (Edge network.size Ix) :=
  cbLinks.map fun e => { src := fin e.1, prem := .sel, dst := fin e.2, own := [.conn], concl := .sel }

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

theorem edges_ne : ∀ e ∈ edges, e.src ≠ e.dst := by native_decide

theorem quiet_eq {i : Fin network.size} {x : network.system.Input} (h : Quiet network i x) :
    x = #[] := h

/-- **The CB-graph.** -/
def graph : SystemCBGraph network.system (Quiet network) Ix {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := edges_ne
  inv_empty := inv_empty
  inv_update v Y x hx hY := inv_update v Y x (quiet_eq hx) hY
  root_update := by
    intro r hr Y x hx hY hown
    have hx := quiet_eq hx
    subst hx
    simp only [roots, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨k, _, rfl⟩ | rfl | rfl
    · exact root_conn _ Y hY
    · exact root_orig _ (fin_val (by decide)) Y hY
    · exact root_sel _ (fin_val (by decide)) Y hY (hown .orig (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    have hx := quiet_eq hx
    subst hx
    simp only [edges, List.mem_map] at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
    obtain ⟨-, ha, hb, -⟩ := cbLinks_ok _ hab
    exact edge_sel (fin a) (fin b) (by rw [fin_val ha, fin_val hb]; exact hab) Y hY hsrc
      (hown .conn (by simp))

/-- The predicates to converge: `sel` at every edge router. -/
def targets : List (Fin network.size × Ix) := (List.range 8).map fun k => (fin (12 + k), .sel)

/-- The chains of each target, found by search (only their check is trusted). -/
def cert (f : Fin network.size × Ix) : List Chain := findChains roots edges 2 f.1 f.2

theorem cert_ok : ∀ f ∈ targets, chainsOk roots edges 1 f.1 f.2 (cert f) = true := by
  native_decide

/-- The requirement follows from the invariant and the targets' predicates. -/
theorem requirement (Y : Fin network.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) : ValleyFreeDespiteFailures.Requirement network Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have h12 := edge_index i hi
    have h20 : i.val < 20 := size_eq ▸ i.isLt
    have hi' : i = fin (12 + (i.val - 12)) := Fin.ext (by rw [fin_val (by omega)]; omega)
    have hmem : (i, Ix.sel) ∈ targets := by
      rw [hi']
      exact List.mem_map.mpr ⟨i.val - 12, List.mem_range.mpr (by omega), rfl⟩
    obtain ⟨r, hr, hrn, -⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · obtain ⟨hr, hrn⟩ := hr
    exact valleyFree_of_P i r ((Every.ofKeepsP (hY i).1).2.2.1 r hr (dst_inBlock hrn))

/-- The failed links are links between two routers, each one of `F` up to direction. -/
theorem failed_links (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) :
    ∀ x ∈ FatTree.bothWays network F, x.1 ≠ x.2 ∧ ∃ y ∈ F, sameLink x y = true := by
  intro x hx
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  obtain ⟨l, hl, hlj⟩ := hF _ hij
  have hlk := link_facts i l hl
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq] at hlk
  have hne : i ≠ j := fun h => hlk.1.1.1.2 (by rw [hlj, h])
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [sameLink]⟩

end Proof

open Proof in
theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  graph.eventuallyStable_chains (X := network.init) (fun v => inv_empty v) targets 1 cert cert_ok
    _ requirement (bothWays network F) F hk (failed_links F hF)

end FatTree.Guarded.K4
