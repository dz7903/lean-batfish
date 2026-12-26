import experiments.fattree.spec.exits.k40.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib

/-!
# Topology of the 40-pod fat tree, for the CB-graph

Tiers of the routers, the BGP links of the fabric, and the tenants each link is closed to.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph LeanBatfish.Smt

/-- The tier of router `i` (0 edge, 1 aggregation, 2 core, 3 none), by hostname. -/
def tierN (i : Nat) : Nat :=
  if h : i < network.size then ((FatTree.tier network.routers[i].config.hostname).getD 3) else 3

/-- The configuration of router `i`, as the link tables read it. -/
def cfgOf (i : Nat) : Configuration := Staged.configAt snapshot i

/-- The BGP links of the network: sender, receiver, session seen from the receiver. -/
def allLinks : List (Nat × Nat × Bgp.Session) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.map fun l => (l.sender, r.index, l.session)

/-- A link goes down the fabric: core to aggregation, aggregation to edge. -/
def isDown (u v : Nat) : Bool := (tierN u == 2 && tierN v == 1) || (tierN u == 1 && tierN v == 0)

/-- A probe: a route for one tenant as it stands at a core (from the WAN) or below. -/
def probe (fromCore : Bool) (t : Nat) : Route :=
  let cs := CommunitySet.ofArray
    (#[FatTree.externalTag, FatTree.tenantTag t] ++ (if fromCore then #[] else #[FatTree.downTag]))
  { network := Prefix.make (Ip.ofOctets 8 8 8 0) ⟨24, by decide⟩
    nextHop := .ip (Ip.ofOctets 198 18 0 1), protocol := .bgp, admin := 20
    bgp := some { communities := cs } }

/-- The tenants a link is closed to, found by probing (only a label: the solver proves what is
asked of the link with it). -/
def closedOf (u v : Nat) (s : Bgp.Session) : List Nat :=
  (List.range 8).map (· + 1) |>.filter fun t =>
    match Smt.transfer (cfgOf u) (cfgOf v) s (probe (tierN u == 2) t) with
    | .ok (some _) => false
    | _ => true

end FatTree.Exits.K40.Trial

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model

/-- The down links into each router: sender and the tenants the link is closed to. -/
def incomingOf (v : Nat) : List (Nat × List Nat) :=
  if h : v < network.size then
    (network.routers[v].bgpLinks.toList.filter fun l => isDown l.sender v).map fun l =>
      (l.sender, closedOf l.sender v l.session)
  else []

end FatTree.Exits.K40.Trial
