import experiments.fattree.runs.trial.Interfaces

/-!
# The verification conditions of the links, by the solver

* `keepTable`: every BGP session of the network, with what it must keep: a route of the
  sender's interface, sent and imported, is in the receiver's interface (or is not delivered).
  The sessions of `edge0_0` also carry the condition for its connected route, exported from its
  main RIB.
* `liveTable`: the sessions of the CB-graph's edges, with what they must deliver: a route of
  the sender's interface gets through, with the sender's address as next hop.
* `redist_keeps`, `redist_live`: what `edge0_0` originates from its connected route.

`link_classes` proves the conditions of the links with the SMT solver; `route_vc` those of the
redistribution.
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

/-- The CB-graph's edges: the sessions along which the destination spreads. -/
def tree : List (Nat × Nat) :=
  [(12, 0), (12, 1), (0, 8), (0, 9), (1, 10), (1, 11), (0, 13), (8, 2), (8, 4), (8, 6), (10, 3),
   (10, 5), (10, 7), (2, 14), (2, 15), (4, 16), (4, 17), (6, 18), (6, 19)]

/-- A session of router `r`, seen from `r`, as a link of a table. -/
def specOf {κ : Type} (r : Router) (l : BgpLink) (m : Bool) (label : κ) : LinkSpec κ :=
  { sender := l.sender, receiver := r.index, session := l.session, main := m, label }

/-- Every session, and for those from `edge0_0` also the export from the main RIB. -/
def keepLinks : List (LinkSpec (Nat × Nat × Bool)) :=
  FatTree.Irregular.K4.network.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    (if l.sender = 12 then [false, true] else [false]).map fun m => specOf r l m (l.sender, r.index, m)

def keepTable : LinkTable (Nat × Nat × Bool) where
  net := some FatTree.dst
  cfg := configAt FatTree.Irregular.K4.snapshot
  links := keepLinks
  Pre := fun l r => if l.2.2 then l.1 = 12 ∧ r.generated = false ∧ r.bgp = none else IfaceB l.1 r
  Post := fun l _ o => ∀ z, o = some z → IfaceB l.2.1 z
  Err := fun _ _ => True

link_classes keepOk : keepTable unfolding [Iface, IfaceB, Body, false_or, or_false]

/-- The sessions of the CB-graph's edges. -/
def liveLinks : List (LinkSpec (Nat × Nat)) :=
  FatTree.Irregular.K4.network.routers.toList.flatMap fun r => r.bgpLinks.toList.filterMap fun l =>
    if (l.sender, r.index) ∈ tree then some (specOf r l false (l.sender, r.index)) else none

def liveTable : LinkTable (Nat × Nat) where
  net := some FatTree.dst
  cfg := configAt FatTree.Irregular.K4.snapshot
  links := liveLinks
  Pre := fun l r => IfaceB l.1 r
  Post := fun _ ip o => ∃ z, o = some z ∧ z.nextHop = .ip ip
  Err := fun _ _ => False

link_classes liveOk : liveTable unfolding [IfaceB, Body, false_or, or_false]

theorem mem_keepLinks {r : Router} (hr : r ∈ FatTree.Irregular.K4.network.routers) {l : BgpLink}
    (hl : l ∈ r.bgpLinks) {m : Bool} (hm : m = true → l.sender = 12) :
    specOf r l m (l.sender, r.index, m) ∈ keepLinks := by
  simp only [keepLinks, List.mem_flatMap]
  refine ⟨r, Array.mem_toList_iff.mpr hr, l, Array.mem_toList_iff.mpr hl, ?_⟩
  cases m with
  | false => split <;> simp
  | true => simp [hm rfl]

theorem mem_liveLinks {r : Router} (hr : r ∈ FatTree.Irregular.K4.network.routers) {l : BgpLink}
    (hl : l ∈ r.bgpLinks) (ht : (l.sender, r.index) ∈ tree) :
    specOf r l false (l.sender, r.index) ∈ liveLinks := by
  simp only [liveLinks, List.mem_flatMap, List.mem_filterMap]
  exact ⟨r, Array.mem_toList_iff.mpr hr, l, Array.mem_toList_iff.mpr hl, by simp [ht]⟩

/-! ## What `edge0_0` originates -/

/-- The name of the policy of `edge0_0`'s `network` statements. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

set_option maxHeartbeats 2000000 in
/-- Redistributing a route without BGP attributes gives a route of `edge0_0`'s interface. -/
theorem redist_keeps (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (configAt FatTree.Irregular.K4.snapshot 12).routingPolicies.find? redistName = some pol)
    (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none) (hg : x.generated = false) :
    Triple (Bgp.redistribute (configAt FatTree.Irregular.K4.snapshot 12) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → IfaceB 12 z) (fun _ => True) := by
  simp only [redistName, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  route_cases x
  all_goals simp only [reduceCtorEq] at hb hg
  subst hn
  route_vc [Bgp.redistribute, Bgp.fromMainRib, IfaceB, Body]

set_option maxHeartbeats 2000000 in
/-- Redistributing `edge0_0`'s connected route gives a route. -/
theorem redist_live (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (configAt FatTree.Irregular.K4.snapshot 12).routingPolicies.find? redistName = some pol)
    (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none) (hg : x.generated = false)
    (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt FatTree.Irregular.K4.snapshot 12) p pol .redistribute x) True
      (fun o => ∃ z, o = some z) (fun _ => False) := by
  simp only [redistName, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  route_cases x
  all_goals simp only [reduceCtorEq] at hb hg hp
  subst hn hp
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib]
  all_goals first | (simp_all; done) | crush

end FatTree.Irregular.K4.Trial
