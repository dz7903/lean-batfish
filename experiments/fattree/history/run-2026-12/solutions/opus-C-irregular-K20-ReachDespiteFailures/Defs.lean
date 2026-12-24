import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib

/-!
# Interfaces of the fat tree with 20 pods, policy `irregular`, for the destination

The routes each router may hold for the destination `dst` (`edge0_0`'s server subnet), as
predicates on their attributes, by the router's role.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The block: the destination prefix. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- The roles of the routers for the destination. -/
inductive Role where
  | origin | edge | aggr0 | aggr | core
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .origin
  else if h.startsWith "edge" then .edge
  else if h.startsWith "aggr0_" then .aggr0
  else if h.startsWith "aggr" then .aggr
  else .core

/-- The role of router `i`. -/
def role (i : Nat) : Role := roleOfHost (network.routers[i]!).config.hostname

/-- Community `65000:1`: the route went down a link. -/
def down : Community := .standard 4259840001

/-- AS paths of aggregation routers of pod 0: `edge0_0`'s AS. -/
def reA0 : Regex := re% "^4200000200$"
/-- AS paths of cores: through an aggregation router of pod 0 (perhaps prepended). -/
def reC : Regex := re% "^(420000010[0-9] )+4200000200$"
/-- AS paths of other aggregation routers: then through a core. -/
def reA : Regex := re% "^42001000[0-9][0-9] (420000010[0-9] )+4200000200$"

/-- The interface of a role: the routes for the destination a router of the role may hold. -/
def P : Role → Route → Prop
  | .origin, r => r.generated = false ∧ r.asPath.render = "" ∧
      r.communities.contains down = false ∧ r.communities.contains Bgp.noExport = false ∧
      r.communities.contains Bgp.noAdvertise = false
  | .edge, r => r.bgp.isSome = true ∧ r.generated = false
  | .aggr0, r => r.bgp.isSome = true ∧ r.generated = false ∧ r.nonRouting = false ∧ reA0.find r.asPath.render = true ∧
      r.communities.contains down = false ∧ r.communities.contains Bgp.noExport = false ∧
      r.communities.contains Bgp.noAdvertise = false
  | .core, r => r.bgp.isSome = true ∧ r.generated = false ∧ r.nonRouting = false ∧ reC.find r.asPath.render = true ∧
      r.communities.contains down = false ∧ r.communities.contains Bgp.noExport = false ∧
      r.communities.contains Bgp.noAdvertise = false
  | .aggr, r => r.bgp.isSome = true ∧ r.generated = false ∧ r.nonRouting = false ∧ reA.find r.asPath.render = true ∧
      r.communities.contains down = true ∧ r.communities.contains Bgp.noExport = false ∧
      r.communities.contains Bgp.noAdvertise = false

/-- What a router of the role may receive from its neighbors: nothing for `edge0_0`. -/
def PIn : Role → Route → Prop
  | .origin, _ => False
  | q, r => P q r

/-- All BGP links of the network, labeled by the roles of sender and receiver. -/
def allLinks : List (LinkSpec (Role × Role × Bool)) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    let bgp : LinkSpec (Role × Role × Bool) :=
      { sender := l.sender, receiver := r.index, session := l.session
        label := (role l.sender, role r.index, false) }
    if role l.sender == .origin then
      [bgp, { bgp with main := true, label := (role l.sender, role r.index, true) }]
    else [bgp]

/-- What each link keeps: a route of the sender's interface arrives within the receiver's. -/
def keepTable : LinkTable (Role × Role × Bool) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := allLinks
  Pre lab r := P lab.1 r ∧ (lab.2.2 = false → r.bgp.isSome = true)
  Post lab _ o := ∀ z, o = some z → PIn lab.2.1 z
  Err _ _ := True


/-- The links on which the CB-graph needs a route to get through. -/
def delivers : Role → Role → Bool
  | .origin, .aggr0 | .aggr0, .core | .aggr0, .edge | .core, .aggr | .aggr, .edge => true
  | _, _ => false

def deliverLinks : List (LinkSpec (Role × Role × Bool)) :=
  allLinks.filter fun l => !l.main && delivers l.label.1 l.label.2.1

/-- What each such link delivers: a route of the sender's interface gets through, with the
sender's address as next hop. -/
def deliverTable : LinkTable (Role × Role × Bool) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := deliverLinks
  Pre lab r := P lab.1 r ∧ r.bgp.isSome = true
  Post _ ip o := ∃ z, o = some z ∧ z.nextHop = .ip ip
  Err _ _ := False

end FatTree.Irregular.K20.Sol
