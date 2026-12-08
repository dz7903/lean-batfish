import LeanBatfish

/-!
# Vocabulary of the fat-tree properties

The properties in this folder are about the routing systems of fat trees with 4, 12, 20 and 40
pods, each configured under one of four policies (`plain`, `guarded`, `open`, `irregular`; see
`README.md`). The network of policy `Guarded` with 4 pods is `FatTree.Guarded.K4.network`,
defined in `guarded/k4/Model.lean`, and likewise for the others. Every network starts from
empty tables (`network.init`). The definitions here are stated for any network `N`, and the
challenges instantiate them with one of the networks.

A fat tree has three tiers of routers, named by their hostnames: edge (top-of-rack) routers
`edge<p>_<x>`, aggregation routers `aggr<p>_<i>` and cores `core<c>`. Links go between
adjacent tiers only. Every router runs eBGP, each in its own AS, with one session per link.

What the routers receive from outside the network is the setting of a property. Under the
policies `plain`, `guarded` and `irregular` the network has no BGP neighbors outside it, and
its routers receive nothing (`Quiet`). Under `open` every core has a neighbor outside the
network, which may announce anything, differently at every update (`Open`).

A property is stated in one of two forms (`LeanBatfish.Theory.System`):

* `EventuallyStable`: it holds of the converged state. Under every fair schedule, and
  whatever the routers receive from outside within the setting, there is a time after which
  it holds forever.
* `EventuallyStableExcept F`: the same, under every schedule that is fair except on the links
  in `F` (`Schedule.FairExcept`). On a failed link, what a router reads of its neighbor may
  stay old forever (the link is down, possibly from the start) or come back from time to time
  (the link flaps).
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

/-- The AS of router `i`: the local AS of its BGP sessions. -/
def asOf (i : Fin N.size) : Option Nat := (N.routers[i].bgpLinks[0]?).map (·.session.localAs)

/-- The tier of the router whose AS is `a`. -/
def tierOfAs (a : Nat) : Option Nat :=
  (List.finRange N.size).findSome? fun i => if asOf N i = some a then tier (hostOf N i) else none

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

/-- A route as the BGP neighbor at `peer` announces it. A neighbor chooses the network, the
AS path, the communities, the MED and the origin type. The next hop is the neighbor's own
address, and the attributes that are not passed between ASes keep their defaults. -/
def announcement (peer : Ip) (network : Prefix) (asPath : AsPath) (communities : CommunitySet)
    (med : Nat) (origin : OriginType) : Route :=
  { network, nextHop := .ip peer, protocol := .bgp, admin := 20, metric := med, tag := -1
    bgp := some { asPath, communities, originType := origin, originatorIp := peer
                  receivedFrom := .ip peer } }

section
variable (N : Network)

/-- Router `i` receives any announcements from outside the network: each route of its input
is an announcement (`announcement`) of the neighbor it comes from, of any network, with any AS
path, communities, MED and origin type. The input may differ at every update. A router takes
only the announcements of the neighbors it has a session with. -/
def Open (_ : Fin N.size) (x : Input) : Prop :=
  ∀ a ∈ x, ∃ network asPath communities med origin,
    a.2 = announcement a.1 network asPath communities med origin

/-! ## The destination and the routes to it -/

/-- The destination: the server subnet 10.0.0.0/24 of `edge0_0`, the first edge router of the
first pod, which announces it in BGP. -/
def dst : Prefix := .make (.ofOctets 10 0 0 0) ⟨24, by decide⟩

/-- A router in state `x` selected `r` as a best BGP route for the destination. -/
def Selects (x : RouterState) (r : Route) : Prop := r ∈ x.bgpBest ∧ r.network = dst

/-- Route `r` was originated by `edge0_0`: its AS path is empty, as that of `edge0_0`'s own
route, or it ends with `edge0_0`'s AS, 4200000200. Stated on the AS path as Batfish renders it
(AS numbers in decimal, separated by spaces), the way an AS-path access list is matched: the
rendering is the empty string, or the regular expression `(^| )4200000200$` finds a match in
it. -/
def FromOrigin (r : Route) : Prop :=
  r.asPath.render = "" ∨
    ∃ re, Regex.parse "(^| )4200000200$" = .ok re ∧ re.find r.asPath.render = true

/-- The tiers along the path of route `r` at router `i`: the tiers of the ASes of its AS path,
from the origin to the neighbor that sent it, followed by the tier of `i` itself. None if an
AS of the path is not a router of the network (or is an AS set). -/
def pathTiers (i : Fin N.size) (r : Route) : Option (List Nat) := do
  let ts ← r.asPath.toList.reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => tierOfAs N a
    | _, _ => none
  let t ← tier (hostOf N i)
  pure (ts ++ [t])

end

/-- A list of tiers that first climbs and then descends: it never goes down and then up
again. -/
def UpThenDown (l : List Nat) : Prop :=
  ∃ up down, l = up ++ down ∧ up.Pairwise (· ≤ ·) ∧ down.Pairwise (· ≥ ·)

/-- Route `r` at router `i` is valley-free: its path, from the origin through the ASes of its
AS path to `i`, first climbs the tiers of the fat tree and then descends. -/
def ValleyFree (N : Network) (i : Fin N.size) (r : Route) : Prop :=
  ∃ l, pathTiers N i r = some l ∧ UpThenDown l

end FatTree
