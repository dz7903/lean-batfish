import experiments.fattree.runs.trial.Iface

/-!
# Verification conditions besides the links, by the SMT solver

Redistribution into BGP at `edge0_0` (the origin of the destination) and the import of what the
WAN announces at the cores.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

/-- The redistribution of `edge0_0`, by its policy. -/
def orig12 (p : BgpProcess) (x : Route) : EvalM (Option Route) :=
  match (configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" with
  | some pol => Bgp.redistribute (configAt snapshot 12) p pol .redistribute x
  | none => pure none

/-- What `edge0_0` originates for the destination is in its interface. -/
theorem orig12_keep (p : BgpProcess) (x : Route) (hn : x.network = dstP) (hb : x.bgp = none) :
    Triple (orig12 p x) True (fun o => ∀ z, o = some z → pE00 z ∧ z.bgp.isSome = true)
      (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  subst hb hn
  simp only [orig12, configAt] at *
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, dstP, pE00, noStop, down, Route.asPath,
    Route.communities, Route.isBgpRoute, Option.map_some, Option.getD_some, Option.map_none,
    Option.getD_none, Option.isSome_none, Option.isSome_some]
  all_goals try simp only [Option.isSome_some]
  all_goals crush

/-- `edge0_0` originates a route for the destination from its connected route. -/
theorem orig12_deliver (p : BgpProcess) (x : Route) (hn : x.network = dstP) (hb : x.bgp = none)
    (hc : x.protocol = .connected) :
    Triple (orig12 p x) True (fun o => ∃ z, o = some z ∧ pE00 z ∧ z.bgp.isSome = true ∧ z.network = dstP)
      (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  subst hb hn hc
  simp only [orig12, configAt] at *
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, dstP, pE00, noStop, down, Route.asPath,
    Route.communities, Route.isBgpRoute, Option.map_some, Option.getD_some, Option.map_none,
    Option.getD_none, Option.isSome_none, Option.isSome_some]
  all_goals try simp only [Option.isSome_some]
  all_goals crush

/-- A core imports nothing for the destination from the WAN. -/
theorem wan_none (c : Nat) (hc : c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11) (s : Bgp.Session)
    (hs : s.localEnd.af.importPolicy = some "FROM-WAN") (x : Route) (hn : x.network = dstP) :
    Triple (Bgp.importRoute (configAt snapshot c) s x) True
      (fun o => ∀ z, o = some z → False) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  subst hn
  rcases hc with rfl | rfl | rfl | rfl
  all_goals simp only [configAt] at *
  all_goals route_vc_prepare [Bgp.importRoute, hs, dstP]
  all_goals crush

end FatTree.Open.K4.Sol
