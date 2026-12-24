import Lean
import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# Definitions: kinds of routers, interfaces, converged predicates, link tables
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- Kinds of routers, by their place relative to the origin `edge0_0`. `e0m` labels the links
over which `edge0_0` exports a route of its main RIB directly. -/
inductive Kind
  | e0 | e0x | a0 | c | ap | ep | other | e0m
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The kind of a hostname. -/
def kindOf (h : String) : Kind :=
  if h == "edge0_0" then .e0
  else if h.startsWith "edge0_" then .e0x
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "core" then .c
  else if h.startsWith "aggr" then .ap
  else if h.startsWith "edge" then .ep
  else .other

/-- The kind of router `i`. -/
def kind (i : Nat) : Kind := kindOf (snapshot.configs[i]!).hostname

/-- Distances from `edge0_0`. -/
def Kind.d : Kind → Nat
  | .e0 => 0 | .a0 => 1 | .e0x => 2 | .c => 2 | .ap => 3 | .ep => 4 | .other => 0 | .e0m => 0

/-- The renderings of the shortest paths at each kind of router. -/
def reA0 : Regex := re% "^4200000200$"
def reE0x : Regex := re% "^420000010[0-5] 4200000200$"
def reC : Regex := re% "^420000010[0-5] 4200000200$"
def reAp : Regex := re% "^42001000([0-2][0-9]|3[0-5]) 420000010[0-5] 4200000200$"
def reEp : Regex :=
  re% "^42000(0[1-9]|1[01])10[0-5] 42001000([0-2][0-9]|3[0-5]) 420000010[0-5] 4200000200$"

/-- The interface of a router that learns the destination. -/
def PIn (d : Nat) (re : Regex) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ r.protocol = .bgp ∧ r.generated = false ∧ r.nonRouting = false ∧
    a.weight = 0 ∧ a.localPreference = 100 ∧ a.originMechanism = .learned ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    Bgp.AsPath.containsAs a.asPath 4200000200 = true ∧ d ≤ a.asPath.length ∧
    (a.asPath.length = d → Regex.find re a.asPath.render = true)

/-- The interface of `edge0_0`. -/
def PE0 (r : Route) : Prop :=
  r.generated = false ∧ ∀ a, r.bgp = some a → a.asPath.render = "" ∧ a.asPath.length = 0 ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The interfaces, by kind. -/
def Pk : Kind → Route → Prop
  | .e0 => PE0
  | .a0 => PIn 1 reA0
  | .e0x => PIn 2 reE0x
  | .c => PIn 2 reC
  | .ap => PIn 3 reAp
  | .ep => PIn 4 reEp
  | .other => fun _ => True
  | .e0m => fun _ => True

/-- What the link conditions assume of the sender's route: its interface, and for `edge0_0` whether
the route has BGP attributes (over BGP) or none (exported from the main RIB). -/
def PreK : Kind → Route → Prop
  | .e0 => fun r => ∃ a, r.bgp = some a ∧ r.generated = false ∧ a.asPath.render = "" ∧
      a.asPath.length = 0 ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false
  | .e0m => fun r => r.generated = false ∧ r.bgp = none
  | k => Pk k

/-- What a link delivers to a receiver of kind `k`, kept within its interface. -/
def PostK : Kind → Ip → Option Route → Prop
  | .e0, _, o => o = none
  | k, ip, o => ∀ z, o = some z → Pk k z ∧ ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip

/-- What a link delivers: within the receiver's interface, and of length 1 from `edge0_0`. -/
def PostL : Kind → Kind → Ip → Option Route → Prop
  | .e0, k, ip, o | .e0m, k, ip, o =>
    PostK k ip o ∧ ∀ z, o = some z → ∃ a, z.bgp = some a ∧ a.asPath.length = 1
  | _, k, ip, o => PostK k ip o

/-- The links of the network, with (sender kind, receiver kind) as label. -/
def keepLinks : List (LinkSpec (Kind × Kind)) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    [{ sender := l.sender, receiver := r.index, session := l.session
       label := (kind l.sender, kind r.index) }] ++
      (if kind l.sender == .e0 then
        [{ sender := l.sender, receiver := r.index, session := l.session, main := true
           label := (.e0m, kind r.index) }]
       else [])

def keepTable : LinkTable (Kind × Kind) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := keepLinks
  Pre lab r := PreK lab.1 r
  Post lab ip o := PostL lab.1 lab.2 ip o
  Err _ _ := True

/-- A route of kind `k` of the shortest length. -/
def SK (k : Kind) (r : Route) : Prop :=
  Pk k r ∧ ∃ a, r.bgp = some a ∧ a.asPath.length = k.d

/-- Tokens of AS numbers. -/
def tokAggrP : Regex := re% "42000(0[1-9]|1[01])10[0-5]"
def tokEdgeP : Regex := re% "42000(0[1-9]|1[01])20[0-5]"

/-- A shortest route at a core, whose path has no AS of the next tier down outside pod 0. -/
def SKc (r : Route) : Prop :=
  SK .c r ∧ Regex.find tokAggrP r.asPath.render = false

/-- A shortest route at an aggregation router outside pod 0, whose path has no AS of the next tier down outside pod 0. -/
def SKap (r : Route) : Prop :=
  SK .ap r ∧ Regex.find tokEdgeP r.asPath.render = false

/-- What a delivery link assumes of the sender's selected route. -/
def DPre : Kind → Route → Prop
  | .e0 => PreK .e0
  | .c => SKc
  | .ap => SKap
  | k => SK k

/-- What a delivery link delivers: a shortest route, with the sender's address as next hop. -/
def DPost (k : Kind) (ip : Ip) (o : Option Route) : Prop :=
  ∃ z, o = some z ∧ SK k z ∧ z.nextHop = .ip ip ∧ ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip

/-- The links of the CB-graph: one hop further from `edge0_0`. -/
def isStep : Kind × Kind → Bool
  | (.e0, .a0) | (.a0, .e0x) | (.a0, .c) | (.c, .ap) | (.ap, .ep) => true
  | _ => false

def delivLinks : List (LinkSpec (Kind × Kind)) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.filterMap fun l =>
    if isStep (kind l.sender, kind r.index) then
      some { sender := l.sender, receiver := r.index, session := l.session
             label := (kind l.sender, kind r.index) }
    else none

/-- The delivery conditions, in two parts that suit different solvers: what is delivered, if
anything, is a shortest route (`delivTable`); something is delivered (`sentTable`). -/
def delivTable : LinkTable (Kind × Kind) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := delivLinks
  Pre lab r := DPre lab.1 r
  Post lab ip o := o = none ∨ DPost lab.2 ip o
  Err _ _ := False

def sentTable : LinkTable (Kind × Kind) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := delivLinks
  Pre lab r := DPre lab.1 r
  Post _ _ o := ∃ z, o = some z
  Err _ _ := False

end FatTree.Plain.K12.Sol
