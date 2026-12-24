import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Links40

/-!
# RF for the fat tree with 40 pods under the policy `plain`

The CB-graph of `Graph.lean` (`FatTree.PlainProof.reach`), instantiated on the 40-pod fat tree:

* the structural facts (`facts`), checked by computation on the topology and configurations;
* the links' verification conditions (`keepVc`, `throughVc` in `Links40.lean`), by the solver;
* the origin's redistribution (`originVc`), from its policy, unfolded on symbolic routes;
* 20 link-disjoint chains of CB-edges to every edge router (`certs`), written down and
  checked by `chainsOk`, so that any 19 failed links leave one.
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory.IndexedCBGraph LeanBatfish.Staged
  LeanBatfish.Smt LeanBatfish.Policy Std.WP FatTree.PlainProof

set_option maxRecDepth 100000 in
theorem facts : Facts network snapshot := facts_of_check (by native_decide) (by native_decide)

set_option maxRecDepth 100000 in
theorem originVc : OriginVc network := by
  have hsome : ((configAt snapshot 1200).routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by
    native_decide
  obtain ⟨pol0, hpol0⟩ := Option.isSome_iff_exists.mp hsome
  refine originVc_of facts 1200 "~BGP_REDISTRIBUTION_POLICY:default~" (by native_decide) ?_
    ⟨pol0, hpol0, ?_⟩
  · intro p mech pol x hfind hx hn
    obtain rfl : pol = ((configAt snapshot 1200).routingPolicies.find?
        "~BGP_REDISTRIBUTION_POLICY:default~").get! := by
      rw [hfind]; rfl
    clear hfind hsome hpol0
    apply fitsOptP_of_triple
    route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, Iface, OriginOk]
    all_goals try (simp_all; done)
    all_goals try (simp [LeanBatfish.CommunitySet.contains_empty]; done)
    all_goals try rfl
  · intro p y hyn hyp hyb hyg hynr
    obtain rfl : pol0 = ((configAt snapshot 1200).routingPolicies.find?
        "~BGP_REDISTRIBUTION_POLICY:default~").get! := by
      rw [hpol0]; rfl
    clear hsome hpol0
    have t : Triple (Bgp.redistribute (configAt snapshot 1200) p
        ((configAt snapshot 1200).routingPolicies.find?
          "~BGP_REDISTRIBUTION_POLICY:default~").get! .redistribute y)
        True (fun o => ∃ z, o = some z ∧ z.network = dst) (fun _ => False) := by
      route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib]
      all_goals try (simp_all; done)
      all_goals try (simp [LeanBatfish.CommunitySet.contains_empty]; done)
      all_goals try rfl
      all_goals
        rename_i h
        rw [hyn] at h
        exact absurd (by native_decide) h
    obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok t
    exact ⟨z, ho, hz⟩

/-- The CB-roots, CB-edges and targets, as constants: computed once by `native_decide`. -/
def R40 := roots network
def E40 := edges network
def T40 := targets network

/-! ### The chain certificates

They are computed, not trusted: `chainsOk` checks them. To edge router `edge<p>_<x>` the `i`-th
chain goes from the origin's CB-root through `aggr0_<i>`, then (for `p ≠ 0`) through the core
`core<20 i>` and `aggr<p>_<i>`: 20 chains on pairwise distinct links. -/

/-- Router positions by hostname. -/
def hostIdx : Std.HashMap String Nat :=
  network.routers.foldl (init := {}) fun m r => m.insert r.config.hostname r.index

/-- CB-edge positions by their link. -/
def edgeIdx : Std.HashMap (Nat × Nat) Nat :=
  E40.zipIdx.foldl (init := {}) fun m (e, j) => m.insert (e.src.val, e.dst.val) j

/-- The position of the CB-edge from `u` to `v`, by hostnames. -/
def edgeAt (u v : String) : Nat :=
  edgeIdx.getD (hostIdx.getD u 0, hostIdx.getD v 0) 0

/-- The position of the origin's CB-root for `sel`. -/
def rootSel : Nat := (R40.findIdx? fun r => r.concl == iSel).getD 0

def chainsTo (h : String) : List Chain :=
  match (h.drop 4).toString.splitOn "_" with
  | [ps, xs] =>
    let p := ps.toNat!
    let x := xs.toNat!
    (List.range 20).map fun i =>
      if p == 0 && x == 0 then { root := rootSel, edges := [] }
      else if p == 0 then
        { root := rootSel, edges := [edgeAt "edge0_0" s!"aggr0_{i}", edgeAt s!"aggr0_{i}" h] }
      else
        { root := rootSel, edges := [edgeAt "edge0_0" s!"aggr0_{i}",
            edgeAt s!"aggr0_{i}" s!"core{20 * i}", edgeAt s!"core{20 * i}" s!"aggr{p}_{i}",
            edgeAt s!"aggr{p}_{i}" h] }
  | _ => []

def cert (f : Fin network.size × Idx) : List Chain :=
  chainsTo network.routers[f.1.val]!.config.hostname

set_option maxRecDepth 100000 in
theorem certs40 : ∀ f ∈ T40, chainsOk R40 E40 19 f.1 f.2 (cert f) = true := by
  native_decide

theorem certs : ∀ f ∈ targets network, chainsOk (roots network) (edges network) 19 f.1 f.2
    (cert f) = true :=
  certs40

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  reach facts keepVc throughVc originVc 19 cert certs F hF hk

end FatTree.Plain.K40
