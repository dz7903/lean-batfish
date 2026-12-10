import LeanBatfish

/-!
# Vocabulary of the fault-tolerance properties

The properties in this folder are about the routing systems of fat trees with 4, 12 and 20
pods whose routing policy is written with communities only, from an assignment of links to
tenants (`light` or `heavy`; see `README.md`). The network of the assignment `light` with 4
pods is `Tolerance.Light.K4.network`, defined in `light/k4/Model.lean`, and likewise for the
others. Every network starts from empty tables (`network.init`). The definitions here are
stated for any network `N`, and the challenges instantiate them with one of the networks.

A fat tree has three tiers of routers, named by their hostnames: edge (top-of-rack) routers
`edge<p>_<x>`, aggregation routers `aggr<p>_<i>` and cores `core<c>`. Links go between
adjacent tiers only. Every router runs eBGP, each in its own AS, with one session per link.
The networks have no BGP neighbors outside them, so the routers receive nothing from outside
(`Quiet`).

A property that is to hold when links fail is stated with `EventuallyStableExcept F`
(`LeanBatfish.Theory.System`): under every schedule that is fair except on the links in `F`
(`Schedule.FairExcept`), and from some time on. On a failed link, what a router reads of its
neighbor may stay old forever (the link is down, possibly from the start) or come back from
time to time (the link flaps). `Tolerates` says that a property holds whichever `f` links
fail.
-/

namespace Tolerance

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

/-- Routers `i` and `j` are linked: `i` has a BGP session with `j`. Every link of the fabric
carries one session. -/
def Link (i j : Fin N.size) : Prop := ∃ l ∈ N.routers[i].bgpLinks, l.sender = j.val

/-- The links in `F`, in both directions: the failed links of a schedule
(`Schedule.FairExcept`), when the links `F` fail. -/
def bothWays (F : List (Fin N.size × Fin N.size)) : List (Fin N.size × Fin N.size) :=
  F.flatMap fun (i, j) => [(i, j), (j, i)]

/-! ## What the routers receive from outside -/

/-- Router `i` receives nothing from outside the network. -/
def Quiet (_ : Fin N.size) (x : Input) : Prop := x = #[]

end

/-! ## The destination and the routes to it -/

/-- The destination: the server subnet 10.0.0.0/24 of `edge0_0`, the first edge router of the
first pod, which announces it in BGP. -/
def dst : Prefix := .make (.ofOctets 10 0 0 0) ⟨24, by decide⟩

/-- A router in state `x` selected `r` as a best BGP route for the destination. -/
def Selects (x : RouterState) (r : Route) : Prop := r ∈ x.bgpBest ∧ r.network = dst

/-! ## Fault tolerance -/

/-- Network `N` *tolerates `f` failed links* for the requirement `P` on the states of its
routers: whichever links fail, as long as they are at most `f`, `P` holds from some time on.
`F` lists the failed links (`Link`), each failing in both directions: on each, what a router
reads of its neighbor may stay old forever or come back from time to time
(`EventuallyStableExcept (bothWays F)`). The routers receive nothing from outside (`Quiet`). -/
def Tolerates (N : Network) (P : N.system.States → Prop) (f : Nat) : Prop :=
  ∀ F : List (Fin N.size × Fin N.size), (∀ l ∈ F, Link N l.1 l.2) → F.length ≤ f →
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init P

end Tolerance
