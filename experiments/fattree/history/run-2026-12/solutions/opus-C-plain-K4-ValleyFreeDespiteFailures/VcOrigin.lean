import experiments.fattree.runs.trial.Defs

/-!
# Origination at `edge0_0`, by the SMT solver

`edge0_0` redistributes its connected route for the destination into BGP (its `network`
statement). What it originates is in its interface, and its connected route is originated.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

/-- `edge0_0`'s BGP process. -/
def proc12 : BgpProcess := (((configAt snapshot 12).vrfs.find? "default").bind (·.bgpProcess)).get!

/-- `edge0_0`'s redistribution policy. -/
def pol12 : RoutingPolicy :=
  ((configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!

theorem orig_fits (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none) :
    Triple (Bgp.redistribute (configAt snapshot 12) proc12 pol12 .redistribute x) True
      (fun o => ∀ z, o = some z → Origin z ∧ ∃ a, z.bgp = some a) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, b, _, _, _, _⟩ := x
  simp only at hn hb
  subst hn hb
  route_vc [Bgp.redistribute, Origin, NoFar, farAs, NoAs, Route.asPath, proc12, pol12, Bgp.fromMainRib, Option.isSome_some]

theorem orig_some (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none)
    (hp : x.protocol = .connected) (hg : x.generated = false) :
    Triple (Bgp.redistribute (configAt snapshot 12) proc12 pol12 .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, b, _, _, _, _⟩ := x
  simp only at hn hb hp hg
  subst hn hb hp hg
  route_vc [Bgp.redistribute, proc12, pol12, Bgp.fromMainRib, Option.isSome_none]

end FatTree.Plain.K4.Sol
