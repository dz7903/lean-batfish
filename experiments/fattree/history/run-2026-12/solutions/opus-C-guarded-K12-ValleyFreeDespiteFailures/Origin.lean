import experiments.fattree.runs.trial.Table

/-!
# What `edge0_0` originates, by the SMT solver

`edge0_0` (router 108) originates the destination by redistributing its main RIB through its
redistribution policy. Redistribution keeps routes within its interface
(`origin_redistribute`), and makes a BGP route of its connected route for the destination
(`origin_originates`).
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

set_option maxHeartbeats 0 in
theorem origin_redistribute (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (some "~BGP_REDISTRIBUTION_POLICY:default~").bind
      (configAt snapshot 108).routingPolicies.find? = some pol)
    (x : Route) (hx : Iface .origin x) :
    Triple (Bgp.redistribute (configAt snapshot 108) p pol .redistribute x) True
      (fun o => ∀ z, o = some z → Iface .origin z ∧ z.protocol = .bgp) (fun _ => True) := by
  simp only [LeanBatfish.Smt.reduceClosed, Option.bind_some, Option.some.injEq] at hpol
  subst hpol
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  simp only [Exportable] at h3
  route_vc [Bgp.redistribute, Bgp.fromMainRib, Iface, Exportable, down, Route.asPath,
    Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, true_or, or_true,
    or_false]

set_option maxHeartbeats 0 in
theorem origin_originates (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (some "~BGP_REDISTRIBUTION_POLICY:default~").bind
      (configAt snapshot 108).routingPolicies.find? = some pol)
    (x : Route) (hb : x.bgp = none) (hp : x.protocol = .connected) (hn : x.network = FatTree.dst) :
    Triple (Bgp.redistribute (configAt snapshot 108) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.protocol = .bgp ∧ z.network = FatTree.dst) (fun _ => False) := by
  simp only [LeanBatfish.Smt.reduceClosed, Option.bind_some, Option.some.injEq] at hpol
  subst hpol
  obtain ⟨net, nh, proto, adm, met, tg, nr, nf, rc, spl, bg, omt, osp, gen, ia⟩ := x
  simp only at hb hp hn
  subst hb hp hn
  route_vc [Route.isBgpRoute, Option.isSome_none, Bool.false_and, FatTree.dst, Bgp.redistribute,
    Bgp.fromMainRib, Route.asPath, Option.map_some, Option.getD_some, Option.map_none,
    Option.getD_none, true_or, or_true, or_false]

end FatTree.Guarded.K12.Trial
