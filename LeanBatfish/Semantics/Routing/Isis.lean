import LeanBatfish.Semantics.Routing.Static

/-!
# IS-IS

Like OSPF, Batfish computes IS-IS as a distance-vector exchange between adjacent processes
(`VirtualRouter.propagateIsisRoutes`), one per level. Each process keeps a table per level
holding, for every prefix, the routes of the lowest administrative distance and then the
lowest metric:

* a process originates a route for each address of each of its interfaces enabled at the
  level, with the interface's metric (0 for passive interfaces);
* a level-1-2 process also originates a level-1 default route for its level-1 neighbors
  (the *attached* bit), and sends its level-1 routes to its level-2 neighbors as level-2
  routes;
* routes that the export policy accepts from the main RIB are redistributed as external
  routes, at level 1 if the process runs level 1 and at level 2 otherwise;
* a route crossing an adjacency gets the metric of the receiving interface added and the
  sender's address as next hop.

The routes a process offers the main RIB are, for each prefix, the most preferred of both
levels (by administrative distance, then level 1 before level 2, then metric), without
non-routing ones and, unless the process runs only level 1, without attached default
routes.
-/

namespace LeanBatfish.Isis

/-- `IsisRoute.DEFAULT_METRIC`. -/
def defaultMetric : Nat := 10

/-- `RoutingProtocol.getDefaultAdministrativeCost` for the IS-IS protocols. -/
def adminCost (c : Configuration) (proto : RoutingProtocol) : EvalM Nat :=
  let juniper := c.configurationFormat ∈ ["JUNIPER", "JUNIPER_SWITCH", "FLAT_JUNIPER"]
  let cisco := c.configurationFormat ∈ ["ARISTA", "CISCO_IOS", "CISCO_IOS_XR", "CISCO_NX"]
  match proto with
  | .isisL1 => if juniper then pure 15 else if cisco then pure 115 else unknown
  | .isisL2 => if juniper then pure 18 else if cisco then pure 115 else unknown
  | .isisEl1 => if juniper then pure 160 else if cisco then pure 115 else unknown
  | .isisEl2 => if juniper then pure 165 else if cisco then pure 115 else unknown
  | _ => throw s!"{repr proto} is not an IS-IS protocol"
where
  unknown := throw s!"IS-IS administrative distances for {c.configurationFormat} are not modeled"

/-- The administrative distance of each IS-IS protocol on a router. -/
def admins (c : Configuration) : EvalM (RoutingProtocol → Nat) := do
  let l1 ← adminCost c .isisL1
  let l2 ← adminCost c .isisL2
  let e1 ← adminCost c .isisEl1
  let e2 ← adminCost c .isisEl2
  return fun
    | .isisL1 => l1
    | .isisL2 => l2
    | .isisEl1 => e1
    | _ => e2

def protocolOf : IsisLevel → RoutingProtocol
  | .level1 => .isisL1
  | .level2 => .isisL2

/-- An adjacency, as used to send routes at one level from a sender to a receiver: both
interfaces are enabled at the level in active mode (`IsisEdge`, `queueOutgoingIsisRoutes`). -/
structure Adjacency where
  level : IsisLevel
  /-- The address of the sending interface, the next hop of the routes sent. -/
  senderIp : Ip
  /-- The metric of the receiving interface at the level, added to routes on receipt. -/
  cost : Nat
  deriving Inhabited, Repr

/-- The adjacencies from interface `si` of a process `sp` to interface `ri` of a process
`rp` (`IsisEdge.edgeIfCircuit`): the level must be run by both processes and enabled on both
interfaces, level 1 only within an area, and the system IDs must differ. -/
def adjacencies (sp : IsisProcess) (si : Interface) (rp : IsisProcess) (ri : Interface) :
    Array Adjacency := Id.run do
  let (some ss, some rs, some a) := (si.isis, ri.isis, si.address) | return #[]
  if sp.systemId == rp.systemId then return #[]
  let mut out := #[]
  for level in [IsisLevel.level1, .level2] do
    if level == .level1 && sp.areaId != rp.areaId then continue
    let (some sl, some rl) := (ss.level level, rs.level level) | continue
    if sp.runs level && rp.runs level && sl.active && rl.active then
      out := out.push { level, senderIp := a.ip, cost := rl.cost.getD defaultMetric }
  return out

/-! ## Origination -/

/-- The routes a process originates at `level` for the addresses of its active interfaces
(`generateIsisInterfaceRoutesPerLevel`). -/
def localRoutes (c : Configuration) (vrf : String) (p : IsisProcess) (level : IsisLevel) :
    EvalM (Array Route) := do
  if !p.runs level then return #[]
  let proto := protocolOf level
  let admin ← adminCost c proto
  let mut out := #[]
  for (_, i) in c.interfaces do
    if !i.active || i.vrf != vrf then continue
    let some s := i.isis | continue
    let some l := s.level level | continue
    let metric := if l.active then l.cost.getD defaultMetric else 0
    for a in i.allAddresses do
      out := out.push { network := a.prefix, nextHop := .ip a.ip, protocol := proto, admin, metric }
  return out

/-- The attached default route of a level-1-2 process (`initIsisExports`). -/
def attachedDefault (c : Configuration) (p : IsisProcess) : EvalM (Array Route) := do
  if !(p.level1 && p.level2) then return #[]
  return #[{ network := ⟨⟨0⟩, 0⟩, nextHop := .discard, protocol := .isisL1
             admin := ← adminCost c .isisL1, metric := 0, isisAttach := true }]

/-- The external route a process originates from a main-RIB route, if its export policy
accepts it (`exportNonIsisRouteToIsis`). It is non-routing until a neighbor receives it. -/
def redistribute (c : Configuration) (p : IsisProcess) (exportPolicy : RoutingPolicy)
    (r : Route) : EvalM (Option Route) := do
  if r.protocol ∈ [.isisL1, .isisL2, .isisEl1, .isisEl2] then return none
  let proto : RoutingProtocol := if p.level1 then .isisEl1 else .isisEl2
  let ctx : Policy.Context := {
    config := c, original := r, useOutputAttributes := Policy.useOutputAttributesFor c
    outputKind := .other }
  let start : Route := { network := r.network, nextHop := .discard, protocol := proto
                         admin := ← adminCost c proto, metric := r.metric, tag := r.tag
                         nonRouting := true }
  let o ← Policy.process ctx exportPolicy start
  return if o.accepted then some { o.output with network := r.network } else none

/-! ## Sending routes -/

/-- A level-1 route made a level-2 route, by a level-1-2 process whose administrative
distances are `admin` (`convertRouteLevel1ToLevel2`). -/
def upgrade (admin : RoutingProtocol → Nat) (r : Route) : Route :=
  let proto : RoutingProtocol := if r.protocol == .isisEl1 then .isisEl2 else .isisL2
  { r with protocol := proto, admin := admin proto }

/-- What a process sends at `level`: its table at that level and, from a level-1-2 process at
level 2, its level-1 routes made level-2 routes, except the attached default route. -/
def sent (admin : RoutingProtocol → Nat) (p : IsisProcess) (level : IsisLevel)
    (l1 l2 : Array Route) : Array Route :=
  match level with
  | .level1 => l1
  | .level2 =>
    if p.level1 && p.level2 then l2 ++ (l1.filter (!·.isisAttach)).map (upgrade admin) else l2

/-- A route as the receiver, whose administrative distances are `admin`, gets it over an
adjacency. -/
def receive (admin : RoutingProtocol → Nat) (adj : Adjacency) (r : Route) : Route :=
  { r with admin := admin r.protocol, metric := r.metric + adj.cost, nextHop := .ip adj.senderIp
           nonRouting := false }

/-! ## Tables -/

/-- For each prefix, the routes of the least administrative distance and then metric,
without duplicates. -/
def best (rs : Array Route) : Array Route := bestBy (fun r => (r.admin, r.metric)) rs

/-- The level-2 table of a level-1-2 process. Batfish stages received level-2 routes
together with the process's own level-1 routes made level-2: a received route that is
worse than such a route for its prefix never reaches the table. -/
def level2Table (admin : RoutingProtocol → Nat) (p : IsisProcess) (own received l1 : Array Route) :
    Array Route :=
  if p.level1 && p.level2 then
    let staged := best (received ++ (l1.filter (!·.isisAttach)).map (upgrade admin))
    best (own ++ received.filter staged.contains)
  else best (own ++ received)

/-- The routes a process offers the main RIB (`IsisRib`). -/
def mainRibRoutes (p : IsisProcess) (l1 l2 : Array Route) : Array Route :=
  let rank (r : Route) := (r.admin, if r.protocol == .isisL1 || r.protocol == .isisEl1 then 1 else 2,
    r.metric)
  let le (a b : Nat × Nat × Nat) := a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 ||
    (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)))
  let cands := (l1 ++ l2).filter fun r => !(r.isisAttach && p.level2)
  let kept := cands.filter fun r => cands.all fun x => x.network != r.network || le (rank r) (rank x)
  kept.filter (!·.nonRouting)

end LeanBatfish.Isis
