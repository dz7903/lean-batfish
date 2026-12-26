import LeanBatfishLib
import experiments.fattree.spec.tenants.k4.Model
import experiments.fattree.spec.Properties.Reach

/-!
# Interfaces and links for one destination of the 4-pod fat tree

For the server subnet `d` of the edge router `edge<p>_<x>` (the *origin*), every router gets a
*role*, and the routes it may hold for `d` are a predicate of its role on the route's attributes
(`PR`): the AS path through its rendering (a regex), the tenant communities (exactly those of the
origin) and the down community `65000:1`.

The BGP links of the network form a `LinkTable` whose labels are the roles of the two ends, and
whether the CB-graph needs the link to deliver a route (`deliver`).
-/

namespace FatTree.Tenants.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The role of a router for one destination. -/
inductive Role where
  /-- The edge router whose server subnet is the destination. -/
  | origin
  /-- The aggregation router `i` of the origin's pod. -/
  | up (i : Nat)
  /-- A core of group `i` (linked to the aggregation routers `i`). -/
  | core (i : Nat)
  /-- The aggregation router `j` of another pod. -/
  | down (j : Nat)
  /-- Another edge router of the origin's pod. -/
  | sib
  /-- An edge router of another pod. -/
  | far
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The label of a link: the roles of its sender and receiver, whether the CB-graph needs it to
deliver a route, and whether it is about main-RIB routes exported directly. -/
structure Lab where
  s : Role
  r : Role
  deliver : Bool
  main : Bool
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- What a proof for one destination is about. -/
structure Dest where
  p : Nat
  x : Nat
  /-- The tenants of the origin. -/
  ta : Nat
  tb : Nat
  /-- The AS of the origin, and of the aggregation routers of its pod. -/
  asE : Nat
  asA0 : Nat
  asA1 : Nat
  /-- The ASes that the paths of the routes of a role do not contain. -/
  lUp : List Nat
  lCore : List Nat
  lDown : List Nat
  reUp : Regex
  reCore0 : Regex
  reCore1 : Regex
  reDown0 : Regex
  reDown1 : Regex
  reSib : Regex
  reFar : Regex

def Dest.d (D : Dest) : Prefix := FatTree.serverSubnet D.p D.x

/-- The index of the origin among the routers. -/
def Dest.origin (D : Dest) : Nat := 12 + 2 * D.p + D.x

/-- The down community `65000:1`. -/
def down : Community := .standard 4259840001

/-- The route carries the communities of the origin's tenants, and no other tenant's. -/
def tenOk (D : Dest) (cs : CommunitySet) : Prop :=
  cs.contains (.standard 4266393601) = (1 == D.ta || 1 == D.tb) ∧
  cs.contains (.standard 4266393602) = (2 == D.ta || 2 == D.tb) ∧
  cs.contains (.standard 4266393603) = (3 == D.ta || 3 == D.tb) ∧
  cs.contains (.standard 4266393604) = (4 == D.ta || 4 == D.tb) ∧
  cs.contains (.standard 4266393605) = (5 == D.ta || 5 == D.tb) ∧
  cs.contains (.standard 4266393606) = (6 == D.ta || 6 == D.tb) ∧
  cs.contains (.standard 4266393607) = (7 == D.ta || 7 == D.tb) ∧
  cs.contains (.standard 4266393608) = (8 == D.ta || 8 == D.tb)

/-- No tenant community. -/
def noTen (cs : CommunitySet) : Prop :=
  cs.contains (.standard 4266393601) = false ∧ cs.contains (.standard 4266393602) = false ∧ cs.contains (.standard 4266393603) = false ∧
  cs.contains (.standard 4266393604) = false ∧ cs.contains (.standard 4266393605) = false ∧ cs.contains (.standard 4266393606) = false ∧
  cs.contains (.standard 4266393607) = false ∧ cs.contains (.standard 4266393608) = false

/-- The communities that stop a route from being exported are absent. -/
def Exportable (cs : CommunitySet) : Prop :=
  cs.contains Bgp.noAdvertise = false ∧ cs.contains Bgp.noExport = false

/-- The path contains none of the ASes `L`. -/
def NotIn (p : AsPath) : List Nat → Prop
  | [] => True
  | x :: L => Bgp.AsPath.containsAs p x = false ∧ NotIn p L

/-- A learned route of the interface: a BGP route whose path matches `re`, with the origin's
tenants, and the down community or not. -/
def Learned (D : Dest) (re : Regex) (dn : Bool) (L : List Nat) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ r.generated = false ∧ Regex.find re a.asPath.render = true ∧
    tenOk D a.communities ∧ a.communities.contains down = dn ∧ Exportable a.communities ∧
    Bgp.AsPath.containsAs a.asPath D.asE = true ∧ NotIn a.asPath L

/-- The BGP routes of a role's interface. -/
def PB (D : Dest) : Role → Route → Prop
  | .origin => fun r => ∃ a, r.bgp = some a ∧ r.generated = false ∧ a.asPath.render = "" ∧
      noTen a.communities ∧ a.communities.contains down = false ∧ Exportable a.communities
  | .up _ => Learned D D.reUp false D.lUp
  | .core i => fun r => Learned D (if i = 0 then D.reCore0 else D.reCore1) false D.lCore r ∧
      ∃ a, r.bgp = some a ∧ Bgp.AsPath.containsAs a.asPath (if i = 0 then D.asA0 else D.asA1) = true
  | .down j => Learned D (if j = 0 then D.reDown0 else D.reDown1) true D.lDown
  | .sib => Learned D D.reSib true []
  | .far => Learned D D.reFar true []

/-- A connected route, not a BGP route (the origin's route to its servers). -/
def NonBgp (r : Route) : Prop := r.bgp = none ∧ r.generated = false ∧ r.protocol = .connected

/-- The interface of a role. -/
def PR (D : Dest) : Role → Route → Prop
  | .origin => fun r => NonBgp r ∨ PB D .origin r
  | role => PB D role

/-- The role of router `v`. -/
def Dest.role (D : Dest) (v : Nat) : Role :=
  if v = D.origin then .origin
  else if v < 8 then (if v / 2 = D.p then .up (v % 2) else .down (v % 2))
  else if v < 12 then .core ((v - 8) / 2)
  else if (v - 12) / 2 = D.p then .sib else .far

/-- The links closed to some tenants, by the routers at their ends. -/
def closedLinks : List (Nat × Nat × List Nat) :=
  [(0, 13, [8]), (2, 8, [7]), (3, 11, [5, 7]), (4, 17, [8]), (6, 18, [7]), (6, 19, [5, 7]),
   (7, 11, [8]), (2, 9, [5, 7])]

def closedFor (D : Dest) (u v : Nat) : Bool :=
  closedLinks.any fun (a, b, ts) =>
    ((a == u && b == v) || (a == v && b == u)) && (ts.contains D.ta || ts.contains D.tb)

/-- The links of the CB-graph, by roles: from the origin up, down from the cores, and down to
the edge routers. -/
def cbRoles : Role → Role → Bool
  | .origin, .up _ => true
  | .up i, .core j => i == j
  | .core i, .down j => i == j
  | .up _, .sib => true
  | .down _, .far => true
  | _, _ => false

/-- The two links whose import policies the staged resolver does not handle (a community list
of several entries): their conditions are proved by `link_vc` on the interpreter instead. -/
def special : List (Nat × Nat) := [(11, 3), (2, 8)]

def Dest.deliver (D : Dest) (u v : Nat) : Bool :=
  cbRoles (D.role u) (D.role v) && !closedFor D u v && !special.contains (u, v)

def Dest.lab (D : Dest) (u v : Nat) (main : Bool) : Lab :=
  { s := D.role u, r := D.role v, deliver := if main then false else D.deliver u v, main }

/-- The BGP links of the network: every session of every router, and for the origin's sessions
also the export of main-RIB routes. -/
def Dest.links (D : Dest) : List (LinkSpec Lab) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!).bgpLinks.toList.flatMap fun l =>
      (if special.contains (l.sender, v) then [] else
        [{ sender := l.sender, receiver := v, session := l.session, main := false
           label := D.lab l.sender v false }]) ++
      (if l.sender = D.origin then
        [{ sender := l.sender, receiver := v, session := l.session, main := true
           label := D.lab l.sender v true }] else [])

def Pre (D : Dest) (lab : Lab) (r : Route) : Prop :=
  if lab.main then NonBgp r else PB D lab.s r

def Post (D : Dest) (lab : Lab) (ip : Ip) (o : Option Route) : Prop :=
  if lab.deliver then ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ PR D lab.r z
  else ∀ z, o = some z → PR D lab.r z

def Err (lab : Lab) (_ : String) : Prop := lab.deliver = false

def Dest.table (D : Dest) : LinkTable Lab where
  net := some D.d
  cfg u := (network.routers[u]!).config
  links := D.links
  Pre := Pre D
  Post := Post D
  Err := Err

end FatTree.Tenants.K4.Sol
