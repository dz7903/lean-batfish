import experiments.fattree.runs.trial.Defs

/-!
# What `edge0_0` originates (redistribution into BGP), by the solver
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

set_option crush.timeout 60

/-- The routes `edge0_0` originates: its own, with an empty path, from itself. -/
def OrigPost (z : Route) : Prop :=
  ∃ a, z.bgp = some a ∧ z.generated = false ∧ a.asPath.render = "" ∧ a.asPath.length = 0 ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    a.receivedFrom = .self

/-- The redistribution policy of `edge0_0`. -/
def polE0 : RoutingPolicy :=
  ((configAt snapshot 108).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!

set_option maxHeartbeats 0 in
theorem orig_fits (p : BgpProcess) (x : Route) (hb : x.bgp = none) (hg : x.generated = false)
    (hn : x.network = FatTree.dst) :
    Triple (Bgp.redistribute (configAt snapshot 108) p polE0 .redistribute x) True
      (fun o => ∀ z, o = some z → OrigPost z) (fun _ => True) := by
  obtain ⟨net, nh, proto, adm, met, tag, nr, nf, rec, spl, bgp, omt, ospf, gen, ia⟩ := x
  simp only at hb hg hn
  subst hb hg hn
  route_vc [polE0, Bgp.redistribute, Bgp.fromMainRib, Option.map_some, OrigPost, FatTree.dst]

set_option maxHeartbeats 0 in
theorem orig_some (p : BgpProcess) (x : Route) (hb : x.bgp = none) (hg : x.generated = false)
    (hn : x.network = FatTree.dst) (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot 108) p polE0 .redistribute x) True
      (fun o => ∃ z, o = some z) (fun _ => True) := by
  obtain ⟨net, nh, proto, adm, met, tag, nr, nf, rec, spl, bgp, omt, ospf, gen, ia⟩ := x
  simp only at hb hg hn hp
  subst hb hg hn hp
  route_vc [polE0, Bgp.redistribute, Bgp.fromMainRib, Option.map_some, FatTree.dst,
    Option.isSome_none, Option.isSome_some]

end FatTree.Plain.K12.Sol
