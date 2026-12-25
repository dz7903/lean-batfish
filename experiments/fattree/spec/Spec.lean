import LeanBatfish

/-!
# Vocabulary of the properties

The properties in this folder are about the routing systems of fat trees with 4, 20 and 40 pods
(`README.md` describes them). The network with 4 pods is `FatTree.Tenants.K4.network`, defined in
`tenants/k4/Model.lean`, and likewise for the others. Every network starts from empty tables
(`network.init`). The definitions here are stated for any network `N`, and the challenges
instantiate them with one of the networks.

A fat tree has three tiers of routers, named by their hostnames: edge (top-of-rack) routers
`edge<p>_<x>`, aggregation routers `aggr<p>_<i>` and cores `core<c>`. Links go between
adjacent tiers only. Every router runs eBGP, each in its own AS, with one session per link.

The networks have no BGP neighbors outside them, so the routers receive nothing from outside
(`Quiet`). The properties are stated with `EventuallyStable` (`LeanBatfish.Theory.System`):
under every fair schedule there is a time after which the requirement holds forever.
-/

namespace FatTree

open LeanBatfish LeanBatfish.Model

section
variable (N : Network)

/-! ## Routers and tiers -/

/-- The hostname of router `i`. -/
def hostOf (i : Fin N.size) : String := N.routers[i].config.hostname

/-- The tier of a router, by its hostname: 0 for edge routers, 1 for aggregation routers and
2 for cores. -/
def tier (host : String) : Option Nat :=
  if host.startsWith "edge" then some 0
  else if host.startsWith "aggr" then some 1
  else if host.startsWith "core" then some 2
  else none

/-- Router `i` is an edge (top-of-rack) router. -/
def IsEdge (i : Fin N.size) : Prop := tier (hostOf N i) = some 0

/-- Router `i` receives nothing from outside the network. -/
def Quiet (_ : Fin N.size) (x : Input) : Prop := x = #[]

end

/-! ## The destinations and the routes to them -/

/-- The server subnet of the edge router `edge<p>_<x>`, which announces it in BGP:
10.`p`.`x`.0/24. -/
def serverSubnet (p x : Nat) : Prefix :=
  .make (.ofOctets 10 (UInt8.ofNat p) (UInt8.ofNat x) 0) ⟨24, by decide⟩

/-- A router in state `x` selected `r` as a best BGP route for the prefix `d`. -/
def Selects (x : RouterState) (d : Prefix) (r : Route) : Prop := r ∈ x.bgpBest ∧ r.network = d

end FatTree
