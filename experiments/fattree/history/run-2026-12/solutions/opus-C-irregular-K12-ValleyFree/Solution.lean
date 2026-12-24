import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Origin

/-!
# V. Every router reaches the destination along a valley-free path (12 pods, `irregular`)

The proof (see `NOTES.md`):

* `Iface.lean`: the interfaces, predicates on the attributes of the routes for the
  destination (AS-path renderings, communities);
* `Links.lean`: the verification conditions of all the BGP links, by the SMT solver
  (`link_classes`);
* `Invariant.lean`: the origination at `edge0_0`, by the solver (`route_vc`);
* `Graph.lean`: the invariant (`KeepsBlockP`), the CB-graph (`SystemCBGraph`) and the
  conclusion by `SystemCBGraph.eventuallyStable`, for any network that meets `Facts`;
* here: the fat tree meets `Facts` (the solver's conditions, and facts about the
  configurations' literals and the CB-graph's connectivity, by evaluation).
-/

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph Std.WP
open FatTree.Irregular.K12.Trial

namespace Trial

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The facts about the routers' configurations, for all routers at once. -/
def allRouterFacts : Bool :=
  (List.range network.size).all fun i => routerFacts network i network.routers[i]!

theorem allRouterFacts_ok : allRouterFacts = true := by native_decide

/-- The renderings of the interfaces are valley-free, for all routers at once. -/
def allVf : Bool :=
  (List.range network.size).all fun i =>
    if h : i < network.size then (pathsOf i).all (fun s =>
      s == renderNums (parseNums s) && vfCheck network ⟨i, h⟩ (parseNums s)) else true

theorem allVf_ok : allVf = true := by native_decide

/-- The CB-graph connects `sel` at every router. -/
def allConn : Bool :=
  (List.range network.size).all fun i =>
    if h : i < network.size then
      decide (((⟨i, h⟩ : Fin network.size), Idx.sel) ∈ closure (roots network) (edges network) 8)
    else true

theorem allConn_ok : allConn = true := by native_decide

theorem cfgOf_eq {u : Nat} (h : u < network.size) : cfgOf u = network.routers[u].config := by
  simp [cfgOf, h]

theorem getElem!_eq {u : Nat} (h : u < network.size) : network.routers[u]! = network.routers[u] :=
  getElem!_pos network.routers u h

/-- The link of `l` into `v` is in the table. -/
theorem mem_links {v : Nat} (hv : v < network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) :
    { sender := l.sender, receiver := v, session := l.session, label := labelOf l.sender v }
      ∈ links := by
  unfold links
  refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_append_left _ ?_⟩
  rw [getElem!_eq hv]
  exact List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩

/-- The direct export of `edge0_0`'s main RIB over `l` into `v` is in the table. -/
theorem mem_links_main {v : Nat} (hv : v < network.size) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (he : l.sender = e00) :
    { sender := l.sender, receiver := v, session := l.session, main := true,
      label := mainLabelOf v } ∈ links := by
  unfold links
  refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_append_right _ ?_⟩
  rw [getElem!_eq hv]
  exact List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hl, by simp [he]⟩, rfl⟩

/-- **The fat tree meets the facts.** -/
theorem facts : Facts network where
  router i h := by
    have := List.all_eq_true.mp allRouterFacts_ok i (List.mem_range.mpr h)
    rwa [getElem!_eq h] at this
  step := Trial.stepCheck_ok'
  e00_lt := e00_lt'
  vc v hv l hl hu r hr hpre := by
    have := tableOk _ (mem_links hv hl) r (fun p hp => by cases hp; exact hr) hpre
    simpa only [table, xfer, cfgOf_eq hu, cfgOf_eq hv] using this
  vcMain v hv l hl he r hr hpre := by
    have := tableOk _ (mem_links_main hv hl he) r (fun p hp => by cases hp; exact hr) hpre
    simp only [table, xfer, cfgOf_eq hv, he] at this
    rwa [cfgOf_eq e00_lt'] at this
  bgpE00 := by native_decide
  polE00 := by native_decide
  origin p pol hpol x h1 h2 h3 h4 := by
    have hc : (network.routers[e00]'e00_lt').config = snapshot.configs[e00]! := config_e00'
    rw [hc] at hpol ⊢
    have : pol = polE00 := by unfold redistName at hpol; unfold polE00; rw [hpol]; rfl
    subst this
    exact origin_triple p x h1 h2 h3 h4
  vf i h := by
    have := List.all_eq_true.mp allVf_ok i (List.mem_range.mpr h)
    simpa [h] using this
  conn v := by
    have := List.all_eq_true.mp allConn_ok v.val (List.mem_range.mpr v.isLt)
    simpa [v.isLt] using this

end Trial

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  valley_free_of Trial.facts

end FatTree.Irregular.K12
