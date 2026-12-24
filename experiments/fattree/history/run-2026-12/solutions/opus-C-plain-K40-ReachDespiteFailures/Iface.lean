import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Interfaces of the fat trees under the policy `plain`, for the destination `dst`

Every router has a *role*, from its hostname: `edge0_0` (the origin), the aggregation routers
of pod 0, the other edge routers of pod 0, the cores, the aggregation routers of the other pods
and their edge routers. `dist` is the role's distance from the origin, in links. A route a
router of role `ρ` holds for `dst` (other than at the origin) is a learned BGP route whose AS
path holds the origin's AS, at least `dist ρ` long, and, when exactly that long, of the shape
`shape ρ` (a shortest path of the fat tree). The origin holds routes with empty AS paths only.
-/

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

inductive Role where
  | origin | aggr0 | edge0 | core | aggrP | edgeP
  deriving DecidableEq, Repr, Inhabited, Hashable, Lean.ToExpr

def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .origin
  else if h.startsWith "aggr0_" then .aggr0
  else if h.startsWith "edge0_" then .edge0
  else if h.startsWith "core" then .core
  else if h.startsWith "aggr" then .aggrP
  else .edgeP

def Role.dist : Role → Nat
  | .origin => 0 | .aggr0 => 1 | .edge0 => 2 | .core => 2 | .aggrP => 3 | .edgeP => 4

/-- The shortest paths of each role, rendered. -/
def reAggr0 : Regex := re% "^4200000200$"
def reTwo : Regex := re% "^42000001[0-9][0-9] 4200000200$"
def reAggrP : Regex := re% "^4200100[0-9][0-9][0-9] 42000001[0-9][0-9] 4200000200$"
def reEdgeP : Regex :=
  re% "^42000[0-9][0-9]1[0-9][0-9] 4200100[0-9][0-9][0-9] 42000001[0-9][0-9] 4200000200$"

def Role.shape : Role → Regex
  | .origin => reAggr0 | .aggr0 => reAggr0 | .edge0 => reTwo | .core => reTwo
  | .aggrP => reAggrP | .edgeP => reEdgeP

/-- The BGP attributes of a learned route at a router of role `ρ`, other than the origin. -/
def AttrOk (ρ : Role) (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
  a.weight = 0 ∧ a.localPreference = 100 ∧ a.originMechanism = .learned ∧
  Bgp.AsPath.containsAs a.asPath 4200000200 = true ∧ ρ.dist ≤ a.asPath.length ∧
  (a.asPath.length = ρ.dist → Regex.find ρ.shape a.asPath.render = true)

/-- The BGP attributes of a route at the origin. -/
def OriginOk (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
  a.asPath.length = 0 ∧ a.asPath.render = ""

/-- **The interface of role `ρ`**: the routes for `dst` a router of role `ρ` may hold. -/
def Iface (ρ : Role) (r : Route) : Prop :=
  match ρ with
  | .origin => r.generated = false ∧ ∀ a, r.bgp = some a → OriginOk a
  | ρ => r.protocol = .bgp ∧ r.generated = false ∧ ∃ a, r.bgp = some a ∧ AttrOk ρ a

/-- A shortest route of role `ρ`. -/
def Short (ρ : Role) (r : Route) : Prop :=
  match ρ with
  | .origin => True
  | ρ => ∃ a, r.bgp = some a ∧ a.asPath.length = ρ.dist

end FatTree.PlainProof

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- What is asked of a link: that it keeps the interfaces (for BGP routes, and from the origin
also for main-RIB routes), that a shortest route gets through, and that what gets through is
a shortest route of the receiver. -/
inductive Kind where
  | keep | keepMain | through | deliver
  deriving DecidableEq, Repr, Inhabited, Hashable, Lean.ToExpr

abbrev Label := Kind × Role × Role

def Pre : Label → Route → Prop
  | (.keep, .origin, _) => fun r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ OriginOk a
  | (.keep, ru, _) => Iface ru
  | (.keepMain, _, _) => fun r => r.bgp = none ∧ r.generated = false
  | (_, .origin, _) => fun r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ OriginOk a
  | (_, ru, _) => fun r => Iface ru r ∧ Short ru r

def Post : Label → Ip → Option Route → Prop
  | (.through, _, _) => fun _ o => ∃ z, o = some z
  | (.deliver, _, rv) => fun ip o => ∀ z, o = some z → Iface rv z ∧ Short rv z ∧
      z.nextHop = .ip ip ∧ z.bgp.map (·.receivedFrom) = some (.ip ip)
  | (.keepMain, _, rv) => fun ip o => ∀ z, o = some z → Iface rv z ∧ Short rv z ∧
      z.bgp.map (·.receivedFrom) = some (.ip ip)
  | (_, _, rv) => fun ip o => ∀ z, o = some z → Iface rv z ∧
      z.bgp.map (·.receivedFrom) = some (.ip ip)

def Err : Label → String → Prop
  | (.through, _, _) => fun _ => False
  | _ => fun _ => True

/-- The links of a network with their labels: every link keeps the interfaces; the links from
the origin also for main-RIB routes; the links that go one step further from the origin
let shortest routes through and deliver them. -/
def linkSpecs (N : Network) : List (LinkSpec Label) :=
  N.routers.toList.flatMap fun v =>
    let rv := roleOfHost v.config.hostname
    v.bgpLinks.toList.flatMap fun l =>
      let ru := roleOfHost (N.routers[l.sender]!.config.hostname)
      let base : LinkSpec Label := { sender := l.sender, receiver := v.index, session := l.session,
                                     label := (.keep, ru, rv) }
      [base] ++ (if ru == .origin then [{ base with main := true, label := (.keepMain, ru, rv) }]
        else []) ++
      (if rv.dist == ru.dist + 1 then
        [{ base with label := (.through, ru, rv) }, { base with label := (.deliver, ru, rv) }]
       else [])

/-- The links of `linkSpecs N` whose kind passes `sel`. -/
def table (N : Network) (s : Snapshot) (sel : Kind → Bool) : LinkTable Label where
  net := some dst
  cfg := configAt s
  links := (linkSpecs N).filter (sel ·.label.1)
  Pre := Pre
  Post := Post
  Err := Err

def throughOnly (k : Kind) : Bool := k == .through
def notThrough (k : Kind) : Bool := k != .through

end FatTree.PlainProof
