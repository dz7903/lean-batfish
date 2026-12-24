import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.VF

/-!
# VF for the fat tree with 20 pods under the policy `open`, by a converges-before graph

* **Invariant** (`Inv`): every router keeps the destination in its interface
  (`KeepsBlockP block (Iface (kindOf v))`), symbolic predicates on the AS path's rendering, its
  length and the communities; updates keep it (`inv_update`), with the solver's verification
  conditions of every BGP link (`inv_links`, `link_classes`).
* **Valley-free** (`vf_of_iface`): every route of an interface is valley-free at its router.
* **CB-graph** (`G`): the connected routes converge at every router (CB-roots); `edge0_0`
  selects its own route (CB-root); a best path moves over each link up from `edge0_0` to the
  aggregation routers of pod 0 and the cores, and down to the other pods' aggregation routers
  and to the edge routers (CB-edges, with the solver's delivery conditions `dev_links`).
* **Failures**: every edge router ends ten link-disjoint chains of the CB-graph (one through
  each aggregation router of its pod), checked by computation (`chainsOk`), so any nine failed
  links leave it connected (`SystemCBGraph.eventuallyStable_chains`).
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
open IndexedCBGraph

/-- The CB-roots: the connected routes at every router; a best path at `edge0_0`, given its
connected routes. -/
def rootsOf (N : Network) : List (Root N.size Bool) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := false }) ++
  ((List.finRange N.size).filter (fun v => kindOf v.val == 0)).map
    (fun v => { router := v, own := [false], concl := true })

/-- The CB-edges: over each link that delivers the destination, a best path of the sender gives
one to the receiver, given its connected routes. -/
def edgesOf (N : Network) : List (Edge N.size Bool) :=
  (List.finRange N.size).flatMap fun v => N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if deliverLabel (kindOf l.sender, kindOf v.val) then
        some { src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true }
      else none
    else none

theorem mem_rootsOf {N : Network} {r : Root N.size Bool} (hr : r ∈ rootsOf N) :
    (r.own = [] ∧ r.concl = false) ∨ (kindOf r.router.val = 0 ∧ r.own = [false] ∧ r.concl = true) := by
  unfold rootsOf at hr
  simp only [List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at hr
  rcases hr with ⟨v, _, rfl⟩ | ⟨v, ⟨_, hv⟩, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hv, rfl, rfl⟩

theorem mem_edgesOf {N : Network} {e : Edge N.size Bool} (he : e ∈ edgesOf N) :
    ∃ l ∈ N.routers[e.dst].bgpLinks, ∃ h : l.sender < N.size, e.src = ⟨l.sender, h⟩ ∧
      deliverLabel (kindOf l.sender, kindOf e.dst.val) = true ∧ e.prem = true ∧ e.own = [false] ∧
      e.concl = true := by
  unfold edgesOf at he
  simp only [List.mem_flatMap, List.mem_filterMap] at he
  obtain ⟨v, _, l, hl, he⟩ := he
  split at he
  · rename_i h
    split at he
    · rename_i hd
      cases he
      exact ⟨l, Array.mem_toList_iff.mp hl, h, rfl, hd, rfl, rfl, rfl⟩
    · cases he
  · cases he

/-- **The CB-graph.** -/
def G : SystemCBGraph network.system (Open network) Bool ({} : RouterState) where
  Inv v x := Inv v.val x
  Q v i x := QQ network v i x
  roots := rootsOf network
  edges := edgesOf network
  edge_ne e he := by
    obtain ⟨l, hl, h, hsrc, _⟩ := mem_edgesOf he
    rw [hsrc]
    intro heq
    have := ((graph_facts rfl e.dst).2.1 l hl).1
    exact this (by rw [← heq])
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x _ hY := inv_update rfl v Y x hY
  root_update r hr Y x hx hY hown := by
    rcases mem_rootsOf hr with ⟨_, hc⟩ | ⟨hk, ho, hc⟩
    · rw [hc]; exact base_update rfl r.router Y x hx
    · rw [hc]
      exact orig_update rfl r.router hk Y x hx hY (hown false (by rw [ho]; simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨l, hl, h, hs, hd, hp, ho, hc⟩ := mem_edgesOf he
    rw [hc]
    rw [hs, hp] at hsrc
    exact edge_update rfl e.dst hl h hd Y x hx hY hsrc (hown false (by rw [ho]; simp))

/-- The targets: a best path at every edge router. -/
def targets : List (Fin network.size × Bool) :=
  ((List.finRange network.size).filter (fun v => decide (kindOf v.val ≤ 2))).map (·, true)

/-- The chains of each target, found by search (not trusted: `chainsOk` checks them). -/
def cert (f : Fin network.size × Bool) : List Chain :=
  findChains (rootsOf network) (edgesOf network) 10 f.1 f.2

theorem chains_check :
    targets.all (fun f => chainsOk (rootsOf network) (edgesOf network) 9 f.1 f.2 (cert f)) = true := by
  native_decide

theorem G_roots : G.roots = rootsOf network := by simp only [G]
theorem G_edges : G.edges = edgesOf network := by simp only [G]

theorem tierOfKind_zero {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5, 7, 8]) (h : tierOfKind k = 0) :
    k ≤ 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [tierOfKind]

set_option maxRecDepth 100000 in
/-- The requirement follows from the invariant and the targets' predicates. -/
theorem requirement (Y : Fin network.size → RouterState) (hY : ∀ v, G.Inv v (Y v))
    (hT : ∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) :
    ValleyFreeDespiteFailures.Requirement network Y := by
  simp only [G] at hY hT
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have ht := host_tier i
    have hk : kindOf i.val ≤ 2 := by
      unfold IsEdge at hi
      rw [ht.1] at hi
      exact tierOfKind_zero ht.2 (Option.some.inj hi)
    have hmem : (i, true) ∈ targets := by
      unfold targets
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Prod.mk.injEq, and_true]
      exact ⟨i, hk, rfl⟩
    obtain ⟨b, hb, hbn, _⟩ := hT _ hmem
    exact ⟨b, hb, hbn⟩
  · obtain ⟨hb, hn⟩ := hr
    have := (Every.ofKeepsP (hY i)).2.2.1 r hb (inBlock_of hn)
    exact vf_of_iface i r this

end FatTree.Open.K20.Sol

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  refine Sol.G.eventuallyStable_chains (X := network.init) (fun _ => keepsBlockP_empty)
    Sol.targets 9 Sol.cert ?_ _ Sol.requirement (bothWays network F) F hk ?_
  · intro f hf
    rw [Sol.G_roots, Sol.G_edges]
    exact List.all_eq_true.mp Sol.chains_check f hf
  · intro x hx
    unfold bothWays at hx
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hs⟩ := hF _ hij
    have hne : i ≠ j := by
      intro h
      have := ((Sol.graph_facts rfl i).2.1 l hl).1
      exact this (by rw [hs, h])
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [LeanBatfish.Theory.IndexedCBGraph.sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [LeanBatfish.Theory.IndexedCBGraph.sameLink]⟩

end FatTree.Open.K20
