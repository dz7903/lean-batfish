import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.CB
import experiments.fattree.runs.trial.VF

/-!
# VF despite failures, 4 pods, policy `open`

The CB-graph of `CB.lean` as a `SystemCBGraph` of the network, with the invariant of `Inv.lean`;
every edge router's `sel` ends two link-disjoint chains (checked by `chainsOk`), so one failed
link leaves it connected (`eventuallyStable_chains`). The requirement follows from the
invariant (every selected route is in the interface, so valley-free, `vf_of_P`) and from `sel`
at the edge routers.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

theorem mem_roots {r : Root network.size Pred} (hr : r ∈ roots) :
    (r.own = [] ∧ r.concl = .conn) ∨ (r.router = i12 ∧ r.own = [] ∧ r.concl = .own) ∨
      (r.router = i12 ∧ r.own = [.own] ∧ r.concl = .sel) := by
  unfold roots at hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

/-- The CB-graph of the network. -/
def graph : SystemCBGraph network.system (_root_.FatTree.Open network) Pred {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨l, hl, hls, -⟩ := mem_edges he
    intro h
    have := ((rfacts e.dst).links l hl).2.1
    rw [index_eq, hls, h] at this
    exact this rfl
  inv_empty := inv_empty
  inv_update := inv_update
  root_update r hr Y x hx hY hown := by
    rcases mem_roots hr with ⟨-, hc⟩ | ⟨hv, -, hc⟩ | ⟨hv, ho, hc⟩
    · rw [hc]; exact conn_update r.router Y x hx hY
    · rw [hc]; rw [hv] at hx ⊢; exact own_update Y x hx
    · rw [hc]; rw [hv] at hx hown ⊢
      exact sel_root Y x hx hY (hown .own (by rw [ho]; exact List.mem_singleton_self _))
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨l, hl, hls, hd, hp, ho, hc⟩ := mem_edges he
    rw [hc]
    rw [hp] at hprem
    exact sel_edge e.src e.dst hl hls hd Y x hx hY hprem
      (hown .conn (by rw [ho]; exact List.mem_singleton_self _))

/-- The predicates the requirement needs: `sel` at every edge router. -/
def targets : List (Fin network.size × Pred) :=
  ((List.finRange network.size).filter fun i => decide (12 ≤ i.val)).map (·, .sel)

/-- Two link-disjoint chains for each target, found by search and checked. -/
def cert (f : Fin network.size × Pred) : List Chain := findChains roots edges 2 f.1 f.2

theorem cert_ok : ∀ f ∈ targets, chainsOk roots edges 1 f.1 f.2 (cert f) = true := by
  native_decide

theorem isEdge_iff : ∀ i : Fin network.size,
    (FatTree.tier (FatTree.hostOf network i) == some 0) = decide (12 ≤ i.val) := by
  native_decide

theorem dst_eq : FatTree.dst = dstP := by native_decide

theorem requirement (Y : network.system.States) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) : ValleyFreeDespiteFailures.Requirement network Y := by
  constructor
  · intro i hi
    have h12 : 12 ≤ i.val := by
      have := isEdge_iff i
      unfold FatTree.IsEdge at hi
      rw [hi] at this
      simpa using this
    obtain ⟨b, hb, hbn, -⟩ := hQ (i, .sel) (List.mem_map.mpr ⟨i, List.mem_filter.mpr
      ⟨List.mem_finRange i, by simpa using h12⟩, rfl⟩)
    exact ⟨b, hb, by rw [dst_eq]; exact hbn⟩
  · intro i r ⟨hr, hrn⟩
    have hP := (Every.ofKeepsP (hY i).1).2.2.1 r hr (inBlock_iff.mpr (by rw [hrn, dst_eq]))
    exact vf_of_P i r hP

end FatTree.Open.K4.Sol

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  refine Sol.graph.eventuallyStable_chains (X := network.init) (fun v => Sol.inv_empty v)
    Sol.targets 1 Sol.cert Sol.cert_ok _ Sol.requirement (bothWays network F) F hk ?_
  intro x hx
  unfold bothWays at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := List.mem_flatMap.mp hx
  have hne : i ≠ j := by
    obtain ⟨l, hl, hls⟩ := hF (i, j) hij
    intro h
    have := ((Sol.rfacts i).links l hl).2.1
    rw [Sol.index_eq, hls, h] at this
    exact this rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [LeanBatfish.Theory.IndexedCBGraph.sameLink]⟩
  · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [LeanBatfish.Theory.IndexedCBGraph.sameLink]⟩

end FatTree.Open.K4
