import LeanBatfish

/-!
# Vocabulary of the properties

The properties in this folder are about the routing systems of fat trees with 4, 20 and 40 pods
(`README.md` describes them). The network with 4 pods is `FatTree.Exits.K4.network`, defined in
`exits/k4/Model.lean`, and likewise for the others. Every network starts from empty tables
(`network.init`). The definitions here are stated for any network `N`, and the challenges
instantiate them with one of the networks.

A fat tree has three tiers of routers, named by their hostnames: edge (top-of-rack) routers
`edge<p>_<x>`, aggregation routers `aggr<p>_<i>` and cores `core<c>`. Links go between
adjacent tiers only. Every router runs eBGP, each in its own AS, with one session per link.

Every core also has a BGP neighbor outside the network, a WAN router. The properties are about a
prefix that these neighbors announce. The prefix, the tenants it is for, and everything else in
the announcements are unknown (`Announced`), and the announcements may change at every update.

A property is stated in one of two forms (`LeanBatfish.Theory.System`):

* `EventuallyStable`: under every fair schedule, and whatever the routers receive from outside
  within the setting, there is a time after which the requirement holds forever.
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

/-- Router `i` is a core. -/
def IsCore (i : Fin N.size) : Prop := tier (hostOf N i) = some 2

/-- Routers `i` and `j` are linked: `i` has a BGP session with `j`. Every link of the fabric
carries one session. -/
def Link (i j : Fin N.size) : Prop := ∃ l ∈ N.routers[i].bgpLinks, l.sender = j.val

/-- The links in `F`, in both directions: the failed links of a schedule
(`Schedule.FairExcept`), when the links `F` fail. -/
def bothWays (F : List (Fin N.size × Fin N.size)) : List (Fin N.size × Fin N.size) :=
  F.flatMap fun (i, j) => [(i, j), (j, i)]

end

/-! ## Communities -/

/-- The community of tenant `t`, `65100:<t>`. -/
def tenantTag (t : Nat) : Community := .standard (UInt32.ofNat (65100 * 65536 + t))

/-- The community of routes that have gone down a link, `65000:1`. -/
def downTag : Community := .standard (UInt32.ofNat (65000 * 65536 + 1))

/-- The community of routes learned from the WAN, `65003:1`. -/
def externalTag : Community := .standard (UInt32.ofNat (65003 * 65536 + 1))

/-- The communities of route `r`. -/
def communitiesOf (r : Route) : CommunitySet := (r.bgp.map (·.communities)).getD {}

/-- Route `r` is for the tenants `S`: it carries the communities of the tenants in `S`, and of no
other of the 8 tenants. -/
def ForTenants (S : List Nat) (r : Route) : Prop :=
  ∀ t, 1 ≤ t → t ≤ 8 → ((communitiesOf r).contains (tenantTag t) = true ↔ t ∈ S)

/-! ## What the routers receive from outside -/

/-- A route as the BGP neighbor at `peer` announces it. A neighbor chooses the network, the
AS path, the communities, the MED and the origin type. The next hop is the neighbor's own
address, and the attributes that are not passed between ASes keep their defaults. -/
def announcement (peer : Ip) (network : Prefix) (asPath : AsPath) (communities : CommunitySet)
    (med : Nat) (origin : OriginType) : Route :=
  { network, nextHop := .ip peer, protocol := .bgp, admin := 20, metric := med, tag := -1
    bgp := some { asPath, communities, originType := origin, originatorIp := peer
                  receivedFrom := .ip peer } }

/-- The address blocks the fabric uses: server subnets, loopbacks, links and WAN links. -/
def fabricBlocks : List Prefix :=
  [.make (.ofOctets 10 0 0 0) ⟨8, by decide⟩, .make (.ofOctets 172 16 0 0) ⟨12, by decide⟩,
   .make (.ofOctets 100 64 0 0) ⟨10, by decide⟩, .make (.ofOctets 198 18 0 0) ⟨15, by decide⟩]

/-- Prefix `p` is not one of the fabric's own: no block of the fabric contains it. -/
def External (p : Prefix) : Prop := ∀ q ∈ fabricBlocks, q.containsPrefix p = false

/-- An announcement for the tenants `S` that a neighbor may make in good order: it carries the
communities of the tenants in `S` and of no other tenant, none of the fabric's own marks
(`downTag`, `externalTag`) and neither `NO_EXPORT` nor `NO_ADVERTISE`, and no AS of the fabric (they
all are 4200000000 or more) is on its AS path. Anything else about it is free: its other
communities, its AS path, its MED and its origin type. -/
def InOrder (S : List Nat) (r : Route) : Prop :=
  ForTenants S r ∧
  (communitiesOf r).contains downTag = false ∧ (communitiesOf r).contains externalTag = false ∧
  (communitiesOf r).contains Bgp.noExport = false ∧
  (communitiesOf r).contains Bgp.noAdvertise = false ∧
  ∀ s ∈ r.asPath, ∀ a ∈ s.asns, a < 4200000000

/-- **The setting.** What router `i` receives from outside at an update, when the WAN announces the
prefix `p` for the tenants `S` at every core outside `W`:

* anything a neighbor can announce (`announcement`), for any prefix;
* every announcement of `p` is in order and for the tenants `S` (`InOrder`);
* a core outside `W` receives an announcement of `p` from its WAN neighbor. A core in `W` may
  receive one or not.

The announcements may differ at every update and from core to core. A router takes only the
announcements of the neighbors it has a session with (`externalPeers`). -/
def Announced (N : Network) (p : Prefix) (S : List Nat) (W : List (Fin N.size))
    (i : Fin N.size) (x : Input) : Prop :=
  (∀ a ∈ x, ∃ network asPath communities med origin,
    a.2 = announcement a.1 network asPath communities med origin) ∧
  (∀ a ∈ x, a.2.network = p → InOrder S a.2) ∧
  (IsCore N i → i ∉ W →
    ∃ a ∈ x, a.2.network = p ∧ ∃ e ∈ N.routers[i].externalPeers, e.1 = a.1)

/-! ## The routes -/

/-- A router in state `x` selected `r` as a best BGP route for the prefix `d`. -/
def Selects (x : RouterState) (d : Prefix) (r : Route) : Prop := r ∈ x.bgpBest ∧ r.network = d

end FatTree
