import LeanBatfish

/-!
# Vocabulary of the properties

The properties in this folder are about the routing systems of fat trees with 4 and 20 pods
(`README.md` describes them). The network with 4 pods is `FatTree.Paths.K4.network`, defined in
`paths/k4/Model.lean`, and likewise for the others. Every network starts from empty tables
(`network.init`). The definitions here are stated for any network `N`, and the challenges
instantiate them with one of the networks.

A fat tree has three tiers of routers, named by their hostnames: edge (top-of-rack) routers
`edge<p>_<x>`, aggregation routers `aggr<p>_<i>` and cores `core<c>`. Links go between
adjacent tiers only. Every router runs eBGP, each in its own AS, with one session per link.

Every core also has a BGP neighbor outside the network, a WAN router. The properties are about a
prefix that these neighbors announce. The prefix, the AS paths, and everything else in the
announcements are unknown, but for the class the AS paths are in (`Announced`), and the
announcements may change at every update.

A property is stated as `EventuallyStable` (`LeanBatfish.Theory.System`): under every fair schedule,
and whatever the routers receive from outside within the setting, there is a time after which
the requirement holds forever.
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

end

/-! ## Communities -/

/-- The community of routes that have gone down a link, `65000:1`. -/
def downTag : Community := .standard (UInt32.ofNat (65000 * 65536 + 1))

/-- The community of routes learned from the WAN, `65003:1`. -/
def externalTag : Community := .standard (UInt32.ofNat (65003 * 65536 + 1))

/-- The communities of route `r`. -/
def communitiesOf (r : Route) : CommunitySet := (r.bgp.map (·.communities)).getD {}

/-! ## Classes of AS paths -/

/-- The regular expression of class `t` of AS paths, on Batfish's rendering of the path (the ASes in
decimal, separated by spaces: `AsPath.render`):

1. originated by a customer of region A (ASes 64600 to 64649);
2. originated by a customer of region B (ASes 64700 to 64799);
3. through one of the transit providers 3356 and 1299;
4. through the provider 6461;
5. through the research network 11537, which is not the origin;
6. through the scrubbing service: 65301, then 65302;
7. originated by an AS connected to the partner 65200;
8. through 65400, prepended. -/
def classRegex : Nat → String
  | 1 => " 646[0-4][0-9]$"
  | 2 => " 647[0-9][0-9]$"
  | 3 => " (3356|1299)( |$)"
  | 4 => " 6461( |$)"
  | 5 => " 11537 "
  | 6 => " 65301 65302( |$)"
  | 7 => " 65200 [0-9]+$"
  | _ => " 65400 65400( |$)"

/-- The AS path of route `r` is in class `t`: the class's regular expression finds a match in its
rendering. -/
def InClass (t : Nat) (r : Route) : Prop := regexFind (classRegex t) r.asPath.render = .ok true

/-- Of the 8 classes, the AS path of route `r` is in class `t` and in no other. -/
def OfClass (t : Nat) (r : Route) : Prop := ∀ u, 1 ≤ u → u ≤ 8 → (InClass u r ↔ u = t)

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

/-- An announcement of class `t` that a neighbor may make in good order: its AS path is a sequence of
ASes that starts with the WAN's own, 64500, with no AS of the fabric (they all are 4200000000 or
more), and is in class `t` only; and it carries none of the fabric's own marks (`downTag`,
`externalTag`) and neither `NO_EXPORT` nor `NO_ADVERTISE`. Anything else about it is free: the ASes on
its path and their number, its other communities, its MED and its origin type. -/
def InOrder (t : Nat) (r : Route) : Prop :=
  OfClass t r ∧
  (∃ asns : List Nat, r.asPath = ((64500 :: asns).map AsSet.single).toArray ∧
    ∀ a ∈ asns, 0 < a ∧ a < 4200000000) ∧
  (communitiesOf r).contains downTag = false ∧ (communitiesOf r).contains externalTag = false ∧
  (communitiesOf r).contains Bgp.noExport = false ∧
  (communitiesOf r).contains Bgp.noAdvertise = false

/-- **The setting.** What router `i` receives from outside at an update, when the WAN announces the
prefix `p` with AS paths of class `t` at every core:

* anything a neighbor can announce (`announcement`), for any prefix;
* every announcement of `p` is in order and of class `t` (`InOrder`);
* a core receives an announcement of `p` from its WAN neighbor.

The announcements may differ at every update and from core to core. A router takes only the
announcements of the neighbors it has a session with (`externalPeers`). -/
def Announced (N : Network) (p : Prefix) (t : Nat) (i : Fin N.size) (x : Input) : Prop :=
  (∀ a ∈ x, ∃ network asPath communities med origin,
    a.2 = announcement a.1 network asPath communities med origin) ∧
  (∀ a ∈ x, a.2.network = p → InOrder t a.2) ∧
  (IsCore N i → ∃ a ∈ x, a.2.network = p ∧ ∃ e ∈ N.routers[i].externalPeers, e.1 = a.1)

/-! ## The routes -/

/-- A router in state `x` selected `r` as a best BGP route for the prefix `d`. -/
def Selects (x : RouterState) (d : Prefix) (r : Route) : Prop := r ∈ x.bgpBest ∧ r.network = d

end FatTree
