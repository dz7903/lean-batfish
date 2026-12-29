import LeanBatfish

/-!
# Vocabulary of the properties

The property in this folder is about the routing systems of a company's networks with 4 and 12 regions
(`README.md` describes them). The network with 4 regions is `Company.Regions.K4.network`, defined in
`regions/k4/Model.lean`, and likewise for the other. Every network starts from empty tables
(`network.init`). The definitions here are stated for any network `N`, and the challenges
instantiate them with one of the networks.

A network has four tiers of routers, named by their hostnames: internet gateways `gw<i>`, and in each region `r`
hubs `hub<r>_<i>`, distribution routers `dist<r>_<i>` and branch routers `br<r>_<i>`. Links go between
adjacent tiers only. Every router runs eBGP, each in its own AS, with one session per link.

Every gateway also has a BGP neighbor outside the network, a WAN router. The property is about a
prefix that these neighbors announce. The prefix, the AS paths, and everything else in the
announcements are unknown, but for the class the AS paths are in (`Announced`), and the
announcements may change at every update.

A property is stated as `EventuallyStable` (`LeanBatfish.Theory.System`): under every fair schedule,
and whatever the routers receive from outside within the setting, there is a time after which
the requirement holds forever.
-/

namespace Company

open LeanBatfish LeanBatfish.Model

section
variable (N : Network)

/-! ## Routers and tiers -/

/-- The hostname of router `i`. -/
def hostOf (i : Fin N.size) : String := N.routers[i].config.hostname

/-- The tier of a router, by its hostname: 0 for branch routers, 1 for distribution routers, 2 for hubs and
3 for gateways. -/
def tier (host : String) : Option Nat :=
  if host.startsWith "br" then some 0
  else if host.startsWith "dist" then some 1
  else if host.startsWith "hub" then some 2
  else if host.startsWith "gw" then some 3
  else none

/-- Router `i` is a branch router. -/
def IsBranch (i : Fin N.size) : Prop := tier (hostOf N i) = some 0

/-- Router `i` is a gateway. -/
def IsGateway (i : Fin N.size) : Prop := tier (hostOf N i) = some 3

/-- Routers `i` and `j` are linked: `i` has a BGP session with `j`. Every link carries one session. -/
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

1. learned from one of the providers 174 and 3257 next to the WAN's AS, 64500;
2. short: at most two ASes after the WAN's;
3. originated by an AS whose number has six digits or more;
4. through 2914 and 6939, one after the other, in either order;
5. originated by one of the ASes 64512 to 64767;
6. through 7018, which is not the origin. -/
def classRegex : Nat → String
  | 1 => "(^| )64500 (174|3257)( |$)"
  | 2 => "(^| )64500( [0-9]+)?( [0-9]+)?$"
  | 3 => " [0-9][0-9][0-9][0-9][0-9][0-9]+$"
  | 4 => " (2914 6939|6939 2914)( |$)"
  | 5 => " (6451[2-9]|645[2-9][0-9]|646[0-9][0-9]|647[0-5][0-9]|6476[0-7])$"
  | _ => " 7018 [0-9]"

/-- The AS path of route `r` is in class `t`: the class's regular expression finds a match in its
rendering. -/
def InClass (t : Nat) (r : Route) : Prop := regexFind (classRegex t) r.asPath.render = .ok true

/-- Of the 6 classes, the AS path of route `r` is in class `t` and in no other. -/
def OfClass (t : Nat) (r : Route) : Prop := ∀ u, 1 ≤ u → u ≤ 6 → (InClass u r ↔ u = t)

/-! ## What the routers receive from outside -/

/-- A route as the BGP neighbor at `peer` announces it. A neighbor chooses the network, the
AS path, the communities, the MED and the origin type. The next hop is the neighbor's own
address, and the attributes that are not passed between ASes keep their defaults. -/
def announcement (peer : Ip) (network : Prefix) (asPath : AsPath) (communities : CommunitySet)
    (med : Nat) (origin : OriginType) : Route :=
  { network, nextHop := .ip peer, protocol := .bgp, admin := 20, metric := med, tag := -1
    bgp := some { asPath, communities, originType := origin, originatorIp := peer
                  receivedFrom := .ip peer } }

/-- The address blocks the network uses: offices, loopbacks, links and WAN links. -/
def ownBlocks : List Prefix :=
  [.make (.ofOctets 10 0 0 0) ⟨8, by decide⟩, .make (.ofOctets 172 16 0 0) ⟨12, by decide⟩,
   .make (.ofOctets 100 64 0 0) ⟨10, by decide⟩, .make (.ofOctets 198 18 0 0) ⟨15, by decide⟩]

/-- Prefix `p` is not one of the network's own: no block of the network contains it. -/
def External (p : Prefix) : Prop := ∀ q ∈ ownBlocks, q.containsPrefix p = false

/-- An announcement of class `t` that a neighbor may make in good order: its AS path is a sequence of
ASes that starts with the WAN's own, 64500, with no AS of the network (they all are 4200000000 or
more), and is in class `t` only; and it carries none of the network's own marks (`downTag`,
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
prefix `p` with AS paths of class `t` at every gateway:

* anything a neighbor can announce (`announcement`), for any prefix;
* every announcement of `p` is in order and of class `t` (`InOrder`);
* a gateway receives an announcement of `p` from its WAN neighbor.

The announcements may differ at every update and from gateway to gateway. A router takes only the
announcements of the neighbors it has a session with (`externalPeers`). -/
def Announced (N : Network) (p : Prefix) (t : Nat) (i : Fin N.size) (x : Input) : Prop :=
  (∀ a ∈ x, ∃ network asPath communities med origin,
    a.2 = announcement a.1 network asPath communities med origin) ∧
  (∀ a ∈ x, a.2.network = p → InOrder t a.2) ∧
  (IsGateway N i → ∃ a ∈ x, a.2.network = p ∧ ∃ e ∈ N.routers[i].externalPeers, e.1 = a.1)

/-! ## The routes -/

/-- A router in state `x` selected `r` as a best BGP route for the prefix `d`. -/
def Selects (x : RouterState) (d : Prefix) (r : Route) : Prop := r ∈ x.bgpBest ∧ r.network = d

end Company
