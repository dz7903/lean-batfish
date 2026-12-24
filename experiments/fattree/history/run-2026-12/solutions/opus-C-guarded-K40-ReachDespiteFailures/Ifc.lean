
import experiments.fattree.spec.Spec
import LeanBatfishLib

namespace FatTree.Trial
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

inductive Role | e0 | a0 | c | a | e
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .e0
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "core" then .c
  else if h.startsWith "aggr" then .a
  else .e

def roleOf (N : Network) (i : Nat) : Role :=
  match N.routers[i]? with
  | some r => roleOfHost r.config.hostname
  | none => .e

def DOWN : Community := .standard 4259840001

def reC : Regex := re% "^42000001[0-9][0-9]( 42000001[0-9][0-9])* 4200000200$"
def reA : Regex := re% "^42001[0-9][0-9][0-9][0-9][0-9]( 42000001[0-9][0-9])+ 4200000200$"

/-- The route carries neither `NO_ADVERTISE` nor `NO_EXPORT`. -/
def NoStop (r : Route) : Prop :=
  r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false

def Iface : Role → Route → Prop
  | .e0, r => r.generated = false ∧ r.metric = 0 ∧
      match r.bgp with
      | none => r.protocol = .connected
      | some a => r.protocol = .bgp ∧ a.receivedFrom = .self ∧ a.asPath.render = "" ∧
          a.communities.contains DOWN = false ∧ NoStop r
  | .a0, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ r.admin = 20 ∧ r.metric = 0 ∧
      r.asPath.render = "4200000200" ∧ r.communities.contains DOWN = false ∧ NoStop r
  | .c, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ r.admin = 20 ∧ r.metric = 0 ∧
      reC.find r.asPath.render = true ∧ r.communities.contains DOWN = false ∧ NoStop r
  | .a, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ r.admin = 20 ∧ r.metric = 0 ∧
      reA.find r.asPath.render = true ∧ r.communities.contains DOWN = true ∧ NoStop r
  | .e, r => r.isBgpRoute = true

/-- What is asked of the routes a link starts from: the sender's interface; of `edge0_0`, the
routes of its BGP RIB for a link's BGP part, the others for its main-RIB part. -/
def PreF : Role × Role × Bool → Route → Prop
  | (.e0, _, false), r => Iface .e0 r ∧ r.bgp.isSome = true
  | (.e0, _, true), r => Iface .e0 r ∧ r.bgp.isNone = true
  | (a, _, _), r => Iface a r

/-- The label of the link from `u` to `v`. -/
def labelOf (N : Network) (u v : Nat) (main : Bool) : Role × Role × Bool :=
  (roleOf N u, roleOf N v, main)

/-- Every BGP link of the network, with its main-RIB part for links from `edge0_0`. -/
def linksOf (N : Network) : List (LinkSpec (Role × Role × Bool)) :=
  N.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    { sender := l.sender, receiver := r.index, session := l.session,
      label := labelOf N l.sender r.index false } ::
    (if roleOf N l.sender == .e0 then
      [{ sender := l.sender, receiver := r.index, session := l.session, main := true,
         label := labelOf N l.sender r.index true }] else [])

def cfgOf (N : Network) (u : Nat) : Configuration := (N.routers[u]?.map (·.config)).getD default

/-- The links that keep routes within the interfaces. -/
def fitsTable (N : Network) : LinkTable (Role × Role × Bool) where
  net := some dst
  cfg := cfgOf N
  links := linksOf N
  Pre lab r := PreF lab r
  Post lab _ o := ∀ z, o = some z → Iface lab.2.1 z
  Err _ _ := True

/-- The kinds of links along which a route to the destination travels. -/
def chainLabel : Role × Role × Bool → Bool
  | (.e0, .a0, false) | (.a0, .c, false) | (.c, .a, false) | (.a0, .e, false)
  | (.a, .e, false) => true
  | _ => false

/-- The links that deliver a route. -/
def deliverTable (N : Network) : LinkTable (Role × Role × Bool) where
  net := some dst
  cfg := cfgOf N
  links := (linksOf N).filter (chainLabel ·.label)
  Pre lab r := PreF lab r
  Post lab ip o := ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ Iface lab.2.1 z
  Err _ _ := False

end FatTree.Trial
