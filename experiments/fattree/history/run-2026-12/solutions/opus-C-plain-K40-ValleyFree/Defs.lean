import LeanBatfishLib.Smt.Staged.ClassesTactic
import LeanBatfishLib.Smt.Selection
import experiments.fattree.spec.Spec

/-!
# Interfaces of the fat tree under `plain`, for the destination `edge0_0`'s subnet

Routers fall in six kinds by their hostnames: `edge0_0` (the origin), the other edge routers
of pod 0, the aggregation routers of pod 0, the cores, the aggregation routers of the other
pods, and the edge routers of the other pods. The routes a router may hold for the
destination are a short, exact shape (the shortest path, of length `d`), or any path of length
at least `d + 2`.
-/

namespace FatTree.PlainVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

inductive Kind where
  | e0 | ex | a0 | c | ap | ep
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The kind of a router, by its hostname. -/
def kindOf (h : String) : Kind :=
  if h == "edge0_0" then .e0
  else if h.startsWith "edge0_" then .ex
  else if h.startsWith "edge" then .ep
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "aggr" then .ap
  else .c

/-- The ASes of the aggregation routers of pod 0. -/
def reA0 : Regex := re% "^42000001[01][0-9]$"
/-- Shapes of the shortest paths. -/
def reS1 : Regex := re% "^4200000200$"
def reS2 : Regex := re% "^42000001[01][0-9] 4200000200$"
def reS3 : Regex := re% "^4200100[0-3][0-9][0-9] 42000001[01][0-9] 4200000200$"
def reS4 : Regex := re% "^42000(0[1-9]|[1-3][0-9])1[01][0-9] 4200100[0-3][0-9][0-9] 42000001[01][0-9] 4200000200$"

/-- What every route for the destination at a router other than the origin satisfies. -/
def Base (r : Route) : Prop :=
  r.protocol = .bgp ∧ r.nonRouting = false ∧ r.generated = false ∧
  ∃ a, r.bgp = some a ∧ a.weight = 0 ∧ a.localPreference = 100 ∧
    a.originMechanism = .learned ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The routes of the origin: its own, with an empty AS path, or a route of its main RIB that is
not a BGP route. -/
def OriginRoute (r : Route) : Prop :=
  r.generated = false ∧ (r.bgp = none ∨ ∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧
    a.asPath.length = 0 ∧ a.communities.contains Bgp.noAdvertise = false ∧
    a.communities.contains Bgp.noExport = false ∧ a.receivedFrom = .self)

/-- The shortest routes of a kind. -/
def Short : Kind → Route → Prop
  | .e0, r => OriginRoute r
  | .a0, r => Base r ∧ Regex.find reS1 r.asPath.render = true ∧ r.asPath.length = 1
  | .ex, r => Base r ∧ Regex.find reS2 r.asPath.render = true ∧ r.asPath.length = 2
  | .c, r => Base r ∧ Regex.find reS2 r.asPath.render = true ∧ r.asPath.length = 2
  | .ap, r => Base r ∧ Regex.find reS3 r.asPath.render = true ∧ r.asPath.length = 3
  | .ep, r => Base r ∧ Regex.find reS4 r.asPath.render = true ∧ r.asPath.length = 4

/-- The routes a router of a kind may hold for the destination. -/
def Intf : Kind → Route → Prop
  | .e0, r => OriginRoute r
  | .a0, r => Base r ∧ Bgp.AsPath.containsAs r.asPath 4200000200 = true ∧ (Regex.find reS1 r.asPath.render = true ∧ r.asPath.length = 1 ∨ r.asPath.length ≥ 3)
  | .ex, r => Base r ∧ Bgp.AsPath.containsAs r.asPath 4200000200 = true ∧ (Regex.find reS2 r.asPath.render = true ∧ r.asPath.length = 2 ∨ r.asPath.length ≥ 4)
  | .c, r => Base r ∧ Bgp.AsPath.containsAs r.asPath 4200000200 = true ∧ (Regex.find reS2 r.asPath.render = true ∧ r.asPath.length = 2 ∨ r.asPath.length ≥ 4)
  | .ap, r => Base r ∧ Bgp.AsPath.containsAs r.asPath 4200000200 = true ∧ (Regex.find reS3 r.asPath.render = true ∧ r.asPath.length = 3 ∨ r.asPath.length ≥ 5)
  | .ep, r => Base r ∧ Bgp.AsPath.containsAs r.asPath 4200000200 = true ∧ (Regex.find reS4 r.asPath.render = true ∧ r.asPath.length = 4 ∨ r.asPath.length ≥ 6)

/-- Where a route came from. -/
def fromIp (r : Route) (ip : Ip) : Prop := ∃ a, r.bgp = some a ∧ a.receivedFrom = .ip ip

/-- Labels of links: the kinds of the sender and the receiver, and whether the condition is the
invariant's (`false`) or the delivery of a shortest route (`true`). -/
structure Label where
  src : Kind
  dst : Kind
  deliver : Bool
  main : Bool := false
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def Pre (l : Label) (r : Route) : Prop :=
  (if l.main then True else r.bgp.isSome = true) ∧ (if l.deliver then Short l.src r else Intf l.src r)

def Post (l : Label) (ip : Ip) (o : Option Route) : Prop :=
  if l.deliver then ∃ z, o = some z ∧ Short l.dst z ∧ fromIp z ip ∧ z.nextHop = .ip ip ∧
    z.network = FatTree.dst
  else ∀ z, o = some z → Intf l.dst z ∧ fromIp z ip

def Err (l : Label) (_ : String) : Prop := l.deliver = false

end FatTree.PlainVF

namespace FatTree.PlainVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The kind of router `i` of `N`. -/
def kindAt (N : Network) (i : Nat) : Kind := kindOf (N.routers[i]!).config.hostname

/-- The kind of the routers a router of a kind gets its shortest routes from. -/
def parentKind : Kind → Kind
  | .e0 => .e0
  | .a0 => .e0
  | .ex => .a0
  | .c => .a0
  | .ap => .c
  | .ep => .ap

/-- The links of `N` with the invariant's conditions. -/
def invLinks (N : Network) : List (LinkSpec Label) :=
  (List.range N.size).flatMap fun v =>
    (N.routers[v]!).bgpLinks.toList.flatMap fun l =>
      let lab : Label := ⟨kindAt N l.sender, kindAt N v, false, false⟩
      { sender := l.sender, receiver := v, session := l.session, label := lab } ::
        (if kindAt N l.sender == .e0 then
          [{ sender := l.sender, receiver := v, session := l.session, main := true,
             label := { lab with main := true } }]
        else [])

/-- The link on which router `v` gets its shortest routes. -/
def parentLink (N : Network) (v : Nat) : Option BgpLink :=
  (N.routers[v]!).bgpLinks.find? fun l => kindAt N l.sender == parentKind (kindAt N v)

/-- The links of `N` that deliver shortest routes. -/
def delLinks (N : Network) : List (LinkSpec Label) :=
  (List.range N.size).flatMap fun v =>
    if kindAt N v == .e0 then [] else
    match parentLink N v with
    | none => []
    | some l =>
      let lab : Label := ⟨kindAt N l.sender, kindAt N v, true, false⟩
      { sender := l.sender, receiver := v, session := l.session, label := lab } ::
        (if kindAt N l.sender == .e0 then
          [{ sender := l.sender, receiver := v, session := l.session, main := true,
             label := { lab with main := true } }]
        else [])

def table (N : Network) : LinkTable Label where
  net := some FatTree.dst
  cfg u := (N.routers[u]!).config
  links := invLinks N ++ delLinks N
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.PlainVF

namespace FatTree.PlainVF
open LeanBatfish
theorem containsAs_nil (a : Nat) : Bgp.AsPath.containsAs #[] a = false := by
  simp [Bgp.AsPath.containsAs]
end FatTree.PlainVF
