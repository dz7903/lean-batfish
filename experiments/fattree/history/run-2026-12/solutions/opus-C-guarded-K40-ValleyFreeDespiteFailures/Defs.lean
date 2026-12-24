import LeanBatfishLib
import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Spec

/-!
# Interfaces and link tables of the fat tree with 40 pods, policy `guarded`

Routers have roles, by hostname: `edge0_0`, the origin of the destination (0); the aggregation
routers of pod 0 (1); the cores (2); the aggregation routers of the other pods (3); the other
edge routers of pod 0 (4); the edge routers of the other pods (5).

The interface `P role` says which routes for the destination a router of the role may hold:
the AS path, through its rendering and a regex, and the community `65000:1` (`DOWN`), which
marks the routes that went down a link.
-/

namespace VF40

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The community `65000:1`. -/
def DOWN : Community := .standard 4259840001

/-- At a core: from an aggregation router of pod 0 (the drained `aggr0_1` prepends its AS three
times more). -/
def reCore : Regex :=
  re% "^(42000001[01][0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- At an aggregation router of pod `p ≥ 1`: from a core. -/
def reAggrP : Regex :=
  re% "^4200100[0-3][0-9][0-9] (42000001[01][0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- At an edge router of pod 0 other than `edge0_0`: from an aggregation router of pod 0. -/
def reEdge0 : Regex :=
  re% "^(42000001[01][0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- At an edge router of pod `p ≥ 1`: from an aggregation router of its pod. -/
def reEdgeP : Regex :=
  re% "^42000(0[1-9]|[1-3][0-9])1[01][0-9] 4200100[0-3][0-9][0-9] (42000001[01][0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- The route carries neither of the well-known communities that stop its export. -/
def Advertisable (r : Route) : Prop :=
  r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false

/-- The interface of each role. -/
def P : Nat → Route → Prop
  | 0, r => r.asPath.render = "" ∧ r.communities.contains DOWN = false ∧ r.generated = false ∧
      Advertisable r
  | 1, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ r.asPath.render = "4200000200" ∧
      r.communities.contains DOWN = false ∧ Advertisable r
  | 2, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ Regex.find reCore r.asPath.render = true ∧
      r.communities.contains DOWN = false ∧ Advertisable r
  | 3, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ Regex.find reAggrP r.asPath.render = true ∧
      r.communities.contains DOWN = true ∧ Advertisable r
  | 4, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ Regex.find reEdge0 r.asPath.render = true ∧
      Advertisable r
  | _, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ Regex.find reEdgeP r.asPath.render = true ∧
      Advertisable r


/-- What a link may deliver to a router of the role: `edge0_0` takes nothing for the
destination. -/
def PostP : Nat → Route → Prop
  | 0, _ => False
  | d, r => P d r

/-- The role of a router, by hostname. -/
def roleOf (h : String) : Nat :=
  if h == "edge0_0" then 0 else if h.startsWith "aggr0_" then 1 else if h.startsWith "core" then 2
  else if h.startsWith "aggr" then 3 else if h.startsWith "edge0_" then 4 else 5

abbrev N : Network := FatTree.Guarded.K40.network

/-- The roles of the routers. -/
def roles : Array Nat := N.routers.map fun r => roleOf r.config.hostname

/-- The role of router `i`. -/
def role (i : Nat) : Nat := roles[i]!

/-- The interface of router `i`. -/
def PI (i : Nat) (r : Route) : Prop := P (role i) r

/-- What a sender's route may be over a link: its interface, and whether it is a BGP route
(for the transfer of the routes of the BGP RIB) or not (for the direct export of a main-RIB
route, which only `edge0_0` holds in the block). -/
def Pre : Nat × Nat × Bool → Route → Prop
  | (s, _, false), r => P s r ∧ r.bgp.isSome = true
  | (s, _, true), r => P s r ∧ r.bgp = none

/-- The link specification of the session `l` of router `r`. -/
def specOf (r : Router) (l : BgpLink) (main : Bool) : LinkSpec (Nat × Nat × Bool) :=
  { sender := l.sender, receiver := r.index, session := l.session, main
    label := (role l.sender, role r.index, main) }

/-- Every BGP link of the network, and the main-RIB exports of `edge0_0`. -/
def keepLinks : List (LinkSpec (Nat × Nat × Bool)) :=
  N.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    if role l.sender == 0 then [specOf r l false, specOf r l true] else [specOf r l false]

/-- The links keep every router within its interface. -/
def keepTable : LinkTable (Nat × Nat × Bool) where
  net := some FatTree.dst
  cfg := configAt FatTree.Guarded.K40.snapshot
  links := keepLinks
  Pre l r := Pre l r
  Post l _ o := ∀ z, o = some z → PostP l.2.1 z
  Err _ _ := True

/-- The role pairs whose links deliver the destination: up from `edge0_0` to the cores, and
down from them. -/
def delivers (s d : Nat) : Bool :=
  (s == 0 && d == 1) || (s == 1 && d == 2) || (s == 2 && d == 3) || (s == 1 && d == 4) ||
    (s == 3 && d == 5)

def deliverLinks : List (LinkSpec (Nat × Nat)) :=
  N.routers.toList.flatMap fun r => (r.bgpLinks.toList.filter fun l =>
    delivers (role l.sender) (role r.index)).map fun l =>
      { sender := l.sender, receiver := r.index, session := l.session
        label := (role l.sender, role r.index) }

/-- These links deliver a route of the sender's interface, with the sender as next hop. -/
def deliverTable : LinkTable (Nat × Nat) where
  net := some FatTree.dst
  cfg := configAt FatTree.Guarded.K40.snapshot
  links := deliverLinks
  Pre l r := P l.1 r ∧ r.bgp.isSome = true
  Post _ ip o := ∃ z, o = some z ∧ z.nextHop = .ip ip
  Err _ _ := False

end VF40
