import experiments.fattree.spec.Properties.External
import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.runs.trial.Xfer

/-!
# Checks computed on the fat tree with 20 pods

The facts about the configurations the proof needs, as boolean checks: the policies are in the
fragment of `Sim.lean`, the routers have no other source of routes for an external prefix, and
what a representative route of each pattern becomes over each link (`linkSafe N`, `linkLive N`,
`wanOk N`). Everything about the tenants `S` is checked for each of the 72 lists `S` of one or two
tenants (`allS`).
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model FatTree

-- The checks are about a network `N`, evaluated on the fat tree.
variable (N : Network)

/-- The communities the policies look at, and those that block exports. -/
def Mc : List Community :=
  [downTag, externalTag, tenantTag 1, tenantTag 2, tenantTag 3, tenantTag 4, tenantTag 5,
   tenantTag 6, tenantTag 7, tenantTag 8, Bgp.noExport, Bgp.noAdvertise]

/-- The lists of one or two tenants. -/
def allS : List (List Nat) :=
  (List.range 8).map (fun a => [a + 1]) ++
    (List.range 8).flatMap fun a => (List.range 8).map fun b => [a + 1, b + 1]

/-- The communities of the tenants `S`. -/
def tenantComms (S : List Nat) : Array Community :=
  ((List.range 8).filter fun i => decide (i + 1 ∈ S)).toArray.map fun i => tenantTag (i + 1)

/-- The tier of router `v`: 0 edge, 1 aggregation, 2 core. -/
def tierOf (v : Nat) : Nat :=
  match tier (N.routers[v]!.config.hostname) with
  | some t => t
  | none => 3

/-- The communities, among `Mc`, of the routes for the prefix at router `v`. -/
def pat (S : List Nat) (v : Nat) : Array Community :=
  if tierOf N v = 2 then #[externalTag] ++ tenantComms S else #[downTag, externalTag] ++ tenantComms S

/-- The network of the representative routes, outside the fabric. -/
def p0 : Prefix := .make (.ofOctets 8 8 8 0) ⟨24, by decide⟩

/-- A representative route with the communities `cs`. -/
def repRoute (cs : Array Community) : Route :=
  { network := p0, nextHop := .discard, protocol := .bgp, admin := 20
    bgp := some { communities := .ofArray cs } }

/-- The representative announcement of the WAN neighbor at `ip`. -/
def wanRep (S : List Nat) (ip : Ip) : Route :=
  announcement ip p0 #[] (.ofArray (tenantComms S)) 0 .igp

/-- Route `z` has the pattern of router `v`. -/
def patOk (S : List Nat) (v : Nat) (z : Route) : Bool :=
  z.bgp.isSome && !z.generated &&
    Mc.all fun c => z.communities.contains c == (CommunitySet.ofArray (pat N S v)).contains c

/-- What a router may send over link `l` into router `v`, in the representative route. -/
def overLink (S : List Nat) (v : Nat) (l : BgpLink) : EvalM (Option Route) :=
  match Bgp.exportRoute N.routers[l.sender]!.config l.session.reverse
      (repRoute (pat N S l.sender)) with
  | .ok (some e) => Bgp.importRoute N.routers[v]!.config l.session e
  | .ok none => .ok none
  | .error e => .error e

/-- What router `v` takes over link `l` keeps its pattern; cores take nothing, aggregation
routers only from cores. -/
def linkSafe (S : List Nat) (v : Nat) (l : BgpLink) : Bool :=
  match overLink N S v l with
  | .ok (some z) => patOk N S v z && tierOf N v != 2 &&
      (tierOf N v != 1 || (tierOf N l.sender == 2 && decide (4200100000 ≤ l.session.remoteAs)))
  | _ => true

/-- AS numbers of aggregation and edge routers. -/
def lowAs (a : Nat) : Bool := decide (4200000000 ≤ a) && decide (a < 4200100000)

/-- Router `v` takes a route over link `l`, down from a core to an aggregation router or from an
aggregation router to an edge router. -/
def linkLive (S : List Nat) (v : Nat) (l : BgpLink) : Bool :=
  ((tierOf N v == 1 && tierOf N l.sender == 2) || (tierOf N v == 0 && tierOf N l.sender == 1)) &&
  lowAs l.session.localAs && l.session.localAs != l.session.remoteAs &&
  match overLink N S v l with
  | .ok (some z) => z.nextHop == .ip l.session.remoteIp
  | _ => false

/-- A core takes the WAN's announcement from each of its WAN neighbors. -/
def wanOk (S : List Nat) (v : Nat) : Bool :=
  N.routers[v]!.externalPeers.all fun (ip, s) =>
    match Bgp.importRoute N.routers[v]!.config s (wanRep S ip) with
    | .ok (some z) => patOk N S v z && z.nextHop == .ip ip
    | _ => false

/-- Every edge router has a live link from an aggregation router with a live link from a core. -/
def chainOk (S : List Nat) (v : Nat) : Bool :=
  N.routers[v]!.bgpLinks.any fun l =>
    linkLive N S v l && N.routers[l.sender]!.bgpLinks.any fun l' => linkLive N S l.sender l'

/-- The patterns say what the requirement asks. -/
def patSane (S : List Nat) (cs : Array Community) : Bool :=
  (CommunitySet.ofArray cs).contains externalTag &&
    (List.range 8).all fun i => (CommunitySet.ofArray cs).contains (tenantTag (i + 1)) == decide (i + 1 ∈ S)

/-- The representative announcement has the communities of an announcement in order. -/
def wanSane (S : List Nat) : Bool :=
  let c := CommunitySet.ofArray (tenantComms S)
  !c.contains downTag && !c.contains externalTag && !c.contains Bgp.noExport &&
    !c.contains Bgp.noAdvertise &&
    (List.range 8).all fun i => c.contains (tenantTag (i + 1)) == decide (i + 1 ∈ S)

/-- Everything about the tenants `S`. -/
def sOk (S : List Nat) : Bool :=
  patSane S (#[externalTag] ++ tenantComms S) && patSane S (#[downTag, externalTag] ++ tenantComms S) &&
  wanSane S &&
  (List.range N.size).all fun v =>
    N.routers[v]!.bgpLinks.all (linkSafe N S v) &&
    (tierOf N v != 2 || wanOk N S v) &&
    (tierOf N v != 0 || chainOk N S v)

/-! ## Checks on each router -/

/-- The next hops a router's sessions use. -/
def nhIps (v : Nat) : List Ip :=
  N.routers[v]!.bgpLinks.toList.map (·.session.remoteIp) ++ N.routers[v]!.externalPeers.toList.map (·.1)

/-- Each next hop is covered by a base route of the router. -/
def connOk (v : Nat) : Bool :=
  (nhIps N v).all fun ip => N.routers[v]!.base.any fun y =>
    !y.nonRouting && (List.finRange 33).any fun len => y.network == Prefix.make ip len

/-- A route-filter line only permits prefixes inside the block `blk`. -/
def insideB (line : RouteFilterLine) (blk : Prefix) : Bool :=
  decide (blk.len.val ≤ line.lengthRange.lo) &&
    (line.ipWildcard.wildcardMask &&& netmask blk.len) == 0 &&
    (line.ipWildcard.ip.bits &&& netmask blk.len) == blk.addr.bits

/-- The route-filter lists of router `v` only permit prefixes of the fabric, and not `p0`. -/
def rflOk (v : Nat) : Bool :=
  N.routers[v]!.config.routeFilterLists.toList.all fun (_, l) =>
    !l.permits p0 && l.lines.all fun line => line.action != .permit || fabricBlocks.any (insideB line)

/-- The base routes of router `v` are for prefixes of the fabric. -/
def baseOk (v : Nat) : Bool :=
  N.routers[v]!.base.all fun y => fabricBlocks.any fun b => b.containsPrefix y.network

/-- A session of router `v`, with the router at its other end. -/
def linkOk (v : Nat) (l : BgpLink) : Bool :=
  decide (l.sender < N.size) && l.sender != v && l.session.isEbgp &&
  l.session.localAs != l.session.remoteAs &&
  !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
  l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut == .always &&
  l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
  polOk Mc N.routers[l.sender]!.config l.session.reverse.localEnd.af.exportPolicy &&
  impOk Mc N.routers[v]!.config l.session &&
  N.routers[l.sender]!.bgp.isSome && !Policy.useOutputAttributesFor N.routers[l.sender]!.config

/-- Everything about router `v`. -/
def routerOk (v : Nat) : Bool :=
  let r := N.routers[v]!
  r.index == v && r.announcements.isEmpty && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone &&
  (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
  !Policy.useOutputAttributesFor r.config && baseOk N v && rflOk N v && connOk N v &&
  (tierOf N v == 2 || r.externalPeers.isEmpty) &&
  r.externalPeers.all (fun e => impOk Mc r.config e.2 && decide (4200000000 ≤ e.2.localAs)) &&
  r.bgpLinks.all (linkOk N v) && fwdRouterB r

/-- Everything about the routers. -/
def routersOk : Bool := (List.range N.size).all (routerOk N)

end FatTree.Trial
