import experiments.fattree.runs.trial.Defs

/-!
# What `edge0_0` originates

`edge0_0` (router 108) originates the destination by redistributing its connected route
through its BGP redistribution policy. Its configuration and that policy as literal terms, and
the two conditions on the redistribution, proved by the solver (`route_vc`): what it originates
fits its interface, and the connected route of the destination gives a route.
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The index of `edge0_0`. -/
def i00 : Nat := 108

/-- The name of the redistribution policy of `edge0_0`. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

literal_def cfg108 : Configuration := snapshot.configs[108]!

set_option maxRecDepth 1000000 in
theorem cfg108_eq : configAt snapshot i00 = cfg108 := by rfl

literal_def pol108 : RoutingPolicy := (cfg108.routingPolicies.find? redistName).get!

set_option maxRecDepth 1000000 in
theorem pol108_eq : cfg108.routingPolicies.find? redistName = some pol108 := by rfl

/-- The destination, as a literal. -/
theorem dst_eq : FatTree.dst = ⟨⟨167772160⟩, 24⟩ := by decide

/-- What a route of the main RIB must be for `edge0_0` to originate the destination from it: its
connected route. -/
def OrigOk (y : Route) : Prop :=
  y.network = FatTree.dst ∧ y.protocol = .connected ∧ y.bgp = none ∧ y.generated = false

set_option maxHeartbeats 0 in
set_option crush.timeout 60 in
/-- What `edge0_0` originates for the destination fits its interface, and is a BGP route. -/
theorem redist_fits (p : BgpProcess) (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.redistribute cfg108 p pol108 .redistribute x) True
      (fun o => ∀ z, o = some z → PT .e00 z ∧ ∃ a, z.bgp = some a) (fun _ => True) := by
  obtain ⟨network, _⟩ := x
  subst hx
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, cfg108, pol108, PT, down, dst_eq]
  all_goals add_path_facts
  all_goals path_lengths
  all_goals first | (simp at *; done) | rfl | (simp [CommunitySet.contains]; done) | crush

set_option maxHeartbeats 0 in
set_option crush.timeout 60 in
/-- `edge0_0` originates the destination from its connected route. -/
theorem redist_some (p : BgpProcess) (x : Route) (hx : OrigOk x) :
    Triple (Bgp.redistribute cfg108 p pol108 .redistribute x) True
      (fun o => ∃ z, o = some z) (fun _ => False) := by
  obtain ⟨network, nextHop, protocol, _⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := hx
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  route_vc_prepare [Bgp.redistribute, cfg108, pol108, dst_eq]
  all_goals add_path_facts
  all_goals path_lengths
  all_goals first | (simp at *; done) | crush

end FatTree.Irregular.K12.Sol
