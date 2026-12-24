import experiments.fattree.runs.trial.Roles

/-!
# Conditions on single routers, by the solver

* What a core imports from the WAN for the destination: nothing (`FROM-WAN` denies the fabric's
  prefixes). One condition per core, on its configuration and its WAN session.
* What `edge0_0` redistributes into BGP: its own route for the destination, a BGP route with the
  empty path and no community, and it does redistribute its connected route.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

-- The BGP process of `edge0_0`.
literal_def bgpE00 : BgpProcess := (network.routers[108]!).bgp.get!

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem e00_redistribute (pol : RoutingPolicy)
    (hpol : snapshot.configs[108].routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hx : x.network = FatTree.dst) (hb : x.bgp = none) (hg : x.generated = false) :
    Triple (Bgp.redistribute snapshot.configs[108] bgpE00 pol .redistribute x) True
      (fun o => ∀ z, o = some z → IfaceSem (5, []) z) (fun _ => True) := by
  have : pol = (snapshot.configs[108].routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get! := by
    rw [hpol]; rfl
  subst this
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx hb hg
  subst hx hb hg
  route_vc [Bgp.redistribute, Bgp.fromMainRib, Option.map_some, bgpE00, IfaceSem, down, Route.asPath,
    Route.communities]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem e00_redistribute_some (pol : RoutingPolicy)
    (hpol : snapshot.configs[108].routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol)
    (x : Route) (hx : x.network = FatTree.dst) (hb : x.bgp = none) (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute snapshot.configs[108] bgpE00 pol .redistribute x) True
      (fun o => ∃ z, o = some z) (fun _ => False) := by
  have : pol = (snapshot.configs[108].routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get! := by
    rw [hpol]; rfl
  subst this
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx hb hp
  subst hx hb hp
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, Option.map_some, bgpE00]
  all_goals try simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true] at *
  all_goals first | exact ⟨_, rfl⟩ | crush

-- The WAN session of router 72.
literal_def wan72 : Bgp.Session := ((network.routers[72]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan72_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[72] wan72 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan72]

-- The WAN session of router 73.
literal_def wan73 : Bgp.Session := ((network.routers[73]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan73_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[73] wan73 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan73]

-- The WAN session of router 74.
literal_def wan74 : Bgp.Session := ((network.routers[74]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan74_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[74] wan74 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan74]

-- The WAN session of router 75.
literal_def wan75 : Bgp.Session := ((network.routers[75]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan75_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[75] wan75 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan75]

-- The WAN session of router 76.
literal_def wan76 : Bgp.Session := ((network.routers[76]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan76_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[76] wan76 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan76]

-- The WAN session of router 77.
literal_def wan77 : Bgp.Session := ((network.routers[77]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan77_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[77] wan77 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan77]

-- The WAN session of router 78.
literal_def wan78 : Bgp.Session := ((network.routers[78]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan78_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[78] wan78 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan78]

-- The WAN session of router 79.
literal_def wan79 : Bgp.Session := ((network.routers[79]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan79_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[79] wan79 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan79]

-- The WAN session of router 80.
literal_def wan80 : Bgp.Session := ((network.routers[80]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan80_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[80] wan80 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan80]

-- The WAN session of router 81.
literal_def wan81 : Bgp.Session := ((network.routers[81]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan81_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[81] wan81 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan81]

-- The WAN session of router 82.
literal_def wan82 : Bgp.Session := ((network.routers[82]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan82_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[82] wan82 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan82]

-- The WAN session of router 83.
literal_def wan83 : Bgp.Session := ((network.routers[83]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan83_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[83] wan83 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan83]

-- The WAN session of router 84.
literal_def wan84 : Bgp.Session := ((network.routers[84]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan84_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[84] wan84 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan84]

-- The WAN session of router 85.
literal_def wan85 : Bgp.Session := ((network.routers[85]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan85_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[85] wan85 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan85]

-- The WAN session of router 86.
literal_def wan86 : Bgp.Session := ((network.routers[86]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan86_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[86] wan86 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan86]

-- The WAN session of router 87.
literal_def wan87 : Bgp.Session := ((network.routers[87]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan87_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[87] wan87 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan87]

-- The WAN session of router 88.
literal_def wan88 : Bgp.Session := ((network.routers[88]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan88_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[88] wan88 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan88]

-- The WAN session of router 89.
literal_def wan89 : Bgp.Session := ((network.routers[89]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan89_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[89] wan89 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan89]

-- The WAN session of router 90.
literal_def wan90 : Bgp.Session := ((network.routers[90]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan90_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[90] wan90 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan90]

-- The WAN session of router 91.
literal_def wan91 : Bgp.Session := ((network.routers[91]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan91_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[91] wan91 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan91]

-- The WAN session of router 92.
literal_def wan92 : Bgp.Session := ((network.routers[92]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan92_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[92] wan92 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan92]

-- The WAN session of router 93.
literal_def wan93 : Bgp.Session := ((network.routers[93]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan93_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[93] wan93 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan93]

-- The WAN session of router 94.
literal_def wan94 : Bgp.Session := ((network.routers[94]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan94_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[94] wan94 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan94]

-- The WAN session of router 95.
literal_def wan95 : Bgp.Session := ((network.routers[95]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan95_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[95] wan95 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan95]

-- The WAN session of router 96.
literal_def wan96 : Bgp.Session := ((network.routers[96]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan96_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[96] wan96 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan96]

-- The WAN session of router 97.
literal_def wan97 : Bgp.Session := ((network.routers[97]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan97_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[97] wan97 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan97]

-- The WAN session of router 98.
literal_def wan98 : Bgp.Session := ((network.routers[98]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan98_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[98] wan98 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan98]

-- The WAN session of router 99.
literal_def wan99 : Bgp.Session := ((network.routers[99]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan99_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[99] wan99 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan99]

-- The WAN session of router 100.
literal_def wan100 : Bgp.Session := ((network.routers[100]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan100_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[100] wan100 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan100]

-- The WAN session of router 101.
literal_def wan101 : Bgp.Session := ((network.routers[101]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan101_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[101] wan101 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan101]

-- The WAN session of router 102.
literal_def wan102 : Bgp.Session := ((network.routers[102]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan102_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[102] wan102 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan102]

-- The WAN session of router 103.
literal_def wan103 : Bgp.Session := ((network.routers[103]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan103_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[103] wan103 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan103]

-- The WAN session of router 104.
literal_def wan104 : Bgp.Session := ((network.routers[104]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan104_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[104] wan104 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan104]

-- The WAN session of router 105.
literal_def wan105 : Bgp.Session := ((network.routers[105]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan105_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[105] wan105 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan105]

-- The WAN session of router 106.
literal_def wan106 : Bgp.Session := ((network.routers[106]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan106_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[106] wan106 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan106]

-- The WAN session of router 107.
literal_def wan107 : Bgp.Session := ((network.routers[107]!).externalPeers[0]!).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option experimental.vcgen true in
theorem wan107_none (x : Route) (hx : x.network = FatTree.dst) :
    Triple (Bgp.importRoute snapshot.configs[107] wan107 x) True (fun o => o = none) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx
  subst hx
  route_vc [Bgp.importRoute, wan107]

end FatTree.Open.K12.Trial
