import LeanBatfishLib
import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.Reach

/-!
# Interfaces and links of the proof

The routers by tier, the routes each tier may hold for the destination (predicates on the
route's attributes), and the table of the BGP links with what is asked of each.
-/

namespace FatTree.Irregular.K12.Sol

open Lean LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The community `65000:1`, which marks routes that went down a link. -/
def down : Community := .standard 4259840001

/-- The tiers of the proof. -/
inductive Tier
  /-- `edge0_0`, which originates the destination. -/
  | e00
  /-- The aggregation routers of pod 0. -/
  | a0
  | core
  /-- The aggregation routers of the other pods. -/
  | ap
  /-- The other edge routers. -/
  | edge
  deriving DecidableEq, Repr, ToExpr, Inhabited

/-- The tier of router `i`, by its hostname. -/
def tierOf (i : Nat) : Tier :=
  let h := (network.routers[i]?.map (·.config.hostname)).getD ""
  if h == "edge0_0" then .e00
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "core" then .core
  else if h.startsWith "aggr" then .ap
  else .edge

/-- Paths at the cores: through an aggregation router of pod 0, from `edge0_0`. -/
def reCore : Regex :=
  re% "^(420000010[0-5]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- Paths at the aggregation routers of the other pods: then through a core. -/
def reAp : Regex :=
  re% "^42001000[0-3][0-9] (420000010[0-5]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- The routes a router of each tier may hold for the destination. -/
def PT : Tier → Route → Prop
  | .e00, r => r.generated = false ∧ ∀ a, r.bgp = some a → a.asPath.render = "" ∧
      a.communities.contains down = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false
  | .a0, r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.asPath.render = "4200000200" ∧
      a.communities.contains down = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false
  | .core, r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ reCore.find a.asPath.render = true ∧
      a.communities.contains down = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false
  | .ap, r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ reAp.find a.asPath.render = true ∧
      a.communities.contains down = true ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false
  | .edge, r => r.generated = false ∧ ∃ a, r.bgp = some a

/-- What is asked of a link: the tiers of its sender and receiver, and whether it must
deliver a route. -/
structure Label where
  src : Tier
  dst : Tier
  deliver : Bool
  deriving DecidableEq, Repr, ToExpr, Inhabited

/-- The links over which a route must get through. -/
def delivers : Tier → Tier → Bool
  | .e00, .a0 | .a0, .core | .a0, .edge | .core, .ap | .ap, .edge => true
  | _, _ => false

def labelOf (u v : Nat) : Label :=
  { src := tierOf u, dst := tierOf v, deliver := delivers (tierOf u) (tierOf v) }

/-- What a link may deliver to a router of each tier: what the tier may hold, and nothing to
`edge0_0`, which takes no route for its own prefix. -/
def PR : Tier → Route → Prop
  | .e00, _ => False
  | .a0, r => PT .a0 r
  | .core, r => PT .core r
  | .ap, r => PT .ap r
  | .edge, r => PT .edge r

/-- What the transfer over a link gives. -/
def Post (l : Label) (ip : Ip) : Option Route → Prop :=
  if l.deliver then fun o => ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ PR l.dst z
  else fun o => ∀ z, o = some z → PR l.dst z

def Err (l : Label) : String → Prop := fun _ => l.deliver = false

/-- Every BGP link, and for links from `edge0_0` also the direct export of a main-RIB route. -/
def links : List (LinkSpec Label) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    let s : LinkSpec Label :=
      { sender := l.sender, receiver := r.index, session := l.session, label := labelOf l.sender r.index }
    if tierOf l.sender == .e00 then [s, { s with main := true, label := { s.label with deliver := false } }]
    else [s]

/-- The empty AS path has no AS. -/
theorem containsAs_nil (a : Nat) : Bgp.AsPath.containsAs (#[] : AsPath) a = false := by
  simp [Bgp.AsPath.containsAs]

def table : LinkTable Label where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := links
  Pre l r := if l.deliver then PT l.src r ∧ ∃ a, r.bgp = some a else PT l.src r
  Post := Post
  Err := Err

end FatTree.Irregular.K12.Sol

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Staged

/-- The links from `edge0_0`, whose conditions are proved without abstracting identifiers. -/
def tableE : LinkTable Label := { table with links := links.filter (·.label.src == .e00) }

/-- The other links. -/
def tableR : LinkTable Label := { table with links := links.filter (·.label.src != .e00) }

end FatTree.Irregular.K12.Sol
