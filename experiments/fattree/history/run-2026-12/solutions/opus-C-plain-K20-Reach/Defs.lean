import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Interfaces, converged shapes and the table of links

Generic in the snapshot: the fat tree's routers get a role from their hostname.
-/

namespace FatTree.PlainSol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The role of a router, by its distance to `edge0_0` and its tier. -/
inductive Role
  | e00 | aggr0 | edge0 | core | aggrP | edgeP
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def roleOf (h : String) : Role :=
  if h == "edge0_0" then .e00
  else if h.startsWith "aggr0_" then .aggr0
  else if h.startsWith "edge0_" then .edge0
  else if h.startsWith "core" then .core
  else if h.startsWith "aggr" then .aggrP
  else .edgeP

/-- The distance to `edge0_0`. -/
def Role.d : Role → Nat
  | .e00 => 0 | .aggr0 => 1 | .edge0 => 2 | .core => 2 | .aggrP => 3 | .edgeP => 4

def reR1 : Regex := re% "^4200000200$"
def reR2 : Regex := re% "^420000010[0-9] 4200000200$"
def reR3 : Regex := re% "^42001000[0-9][0-9] 420000010[0-9] 4200000200$"
def reR4 : Regex := re% "^42000[0-9][0-9]10[0-9] 42001000[0-9][0-9] 420000010[0-9] 4200000200$"

/-- The AS numbers on the shortest paths of a role. -/
def reA1 : Regex := re% "^4200000200$"
def reA2 : Regex := re% "^(4200000200|420000010[0-9])$"
def reA3 : Regex := re% "^(4200000200|420000010[0-9]|42001000[0-9][0-9])$"
def reA4 : Regex := re% "^(4200000200|420000010[0-9]|42001000[0-9][0-9]|42000[0-9][0-9]10[0-9])$"

/-- The renderings of the shortest paths of a role. -/
def Role.re : Role → Regex
  | .e00 => reR1 | .aggr0 => reR1 | .edge0 => reR2 | .core => reR2 | .aggrP => reR3
  | .edgeP => reR4

def Role.ases : Role → Regex
  | .e00 => reA1 | .aggr0 => reA1 | .edge0 => reA2 | .core => reA2 | .aggrP => reA3
  | .edgeP => reA4

/-- The AS path has `edge0_0`'s AS. Kept opaque to the solver. -/
def Orig (p : AsPath) : Bool := Bgp.AsPath.containsAs p 4200000200

theorem orig_eq (p : AsPath) : Bgp.AsPath.containsAs p 4200000200 = Orig p := rfl

theorem orig_prepend (a : Nat) (p : AsPath) :
    Orig (#[AsSet.single a] ++ p) = (decide (a = 4200000200) || Orig p) :=
  AsPath.containsAs_prepend a 4200000200 p

/-- The attributes of a learned route: eBGP, default preferences, from `edge0_0`. -/
def Learned (r : Route) (a : BgpAttrs) : Prop :=
  r.protocol = .bgp ∧ r.admin = 20 ∧ r.metric = 0 ∧ r.nonRouting = false ∧
    r.generated = false ∧ a.weight = 0 ∧ a.localPreference = 100 ∧
    a.originMechanism = .learned ∧ Orig a.asPath = true ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The routes `edge0_0` holds for the destination: its connected route, or its own. -/
def POrigin (r : Route) : Prop :=
  r.generated = false ∧ r.metric = 0 ∧ ∀ a, r.bgp = some a → a.receivedFrom = .self ∧
    a.asPath.length = 0 ∧ a.asPath.render = "" ∧ (∀ n, Bgp.AsPath.containsAs a.asPath n = false) ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The interface of a role: the routes for the destination a router of the role may hold. -/
def P : Role → Route → Prop
  | .e00, r => POrigin r
  | ρ, r => ∃ a, r.bgp = some a ∧ Learned r a ∧ ρ.d ≤ a.asPath.length ∧
      (a.asPath.length = ρ.d → ρ.re.find a.asPath.render = true)

/-- The converged shape of a role: a route along a shortest path. -/
def Conv : Role → Route → Prop
  | .e00, r => ∃ a, r.bgp = some a ∧ r.generated = false ∧ a.receivedFrom = .self ∧
      a.asPath.length = 0 ∧ a.asPath.render = "" ∧
      (∀ n, Bgp.AsPath.containsAs a.asPath n = false) ∧ r.metric = 0 ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false
  | ρ, r => ∃ a, r.bgp = some a ∧ Learned r a ∧ a.asPath.length = ρ.d ∧
      ρ.re.find a.asPath.render = true

/-- Received from address `ip`, with next hop `ip`. -/
def From (ip : Ip) (z : Route) : Prop :=
  z.nextHop = .ip ip ∧ ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip

inductive Kind
  | keep | deliver | keepMain
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

structure Lbl where
  recv : Role
  send : Role
  kind : Kind
  /-- The receiver's AS, for the conditions that deliver a route. -/
  asn : Nat := 0
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def Pre (l : Lbl) (r : Route) : Prop :=
  match l.kind with
  | .keep => P l.send r ∧ ∃ a, r.bgp = some a
  | .deliver => Conv l.send r
  | .keepMain => P l.send r ∧ r.bgp = none ∧ r.generated = false

def Post (l : Lbl) (ip : Ip) (o : Option Route) : Prop :=
  match l.kind with
  | .keep => ∀ z, o = some z → P l.recv z ∧ From ip z
  | .deliver => ∃ z, o = some z ∧ Conv l.recv z ∧ From ip z
  | .keepMain => ∀ z, o = some z → P l.recv z ∧ Conv l.recv z ∧ From ip z

def Err (l : Lbl) (_ : String) : Prop :=
  match l.kind with
  | .deliver => False
  | _ => True

section
variable (N : Network)

def host (i : Nat) : String := (N.routers[i]?.map (·.config.hostname)).getD ""

def role (i : Nat) : Role := roleOf (host N i)

/-- The local AS of router `i`. -/
def asOf (i : Nat) : Nat :=
  ((N.routers[i]?.bind (·.bgpLinks[0]?)).map (·.session.localAs)).getD 0

/-- The conditions asked of the link from `l.sender` to `v`. -/
def specsOf (v : Nat) (l : BgpLink) : List (LinkSpec Lbl) :=
  let rv := role N v
  let ru := role N l.sender
  [{ sender := l.sender, receiver := v, session := l.session, label := ⟨rv, ru, .keep, 0⟩ }] ++
  (if ru.d + 1 = rv.d then
    [{ sender := l.sender, receiver := v, session := l.session, label := ⟨rv, ru, .deliver, asOf N v⟩ }]
   else []) ++
  (if ru = .e00 then
    [{ sender := l.sender, receiver := v, session := l.session, main := true,
       label := ⟨rv, ru, .keepMain, 0⟩ }]
   else [])

def linksOf : List (LinkSpec Lbl) :=
  (List.range N.size).flatMap fun v =>
    ((N.routers[v]?.map (·.bgpLinks)).getD #[]).toList.flatMap fun l => specsOf N v l

def table (s : Snapshot) : LinkTable Lbl where
  net := some dst
  cfg := configAt s
  links := linksOf N
  Pre := Pre
  Post := Post
  Err := Err

end

end FatTree.PlainSol
