import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib
import experiments.fattree.runs.trial.Closed
import experiments.fattree.runs.trial.Glue

/-!
# Interfaces and link tables for the 20-pod fat tree

The routes each tier may hold for the external prefix, as predicates on attributes, and the
tables of links whose verification conditions `link_classes` proves.
-/

namespace FatTree.Exits.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree

/-- `externalTag` (65003:1), `downTag` (65000:1) and the tenants' communities, as the literals the
residuals of the links mention. -/
def cExt : Community := .standard 4260036609
def cDown : Community := .standard 4259840001
def cTen : Nat → Community
  | 1 => .standard 4266393601
  | 2 => .standard 4266393602
  | 3 => .standard 4266393603
  | 4 => .standard 4266393604
  | 5 => .standard 4266393605
  | 6 => .standard 4266393606
  | 7 => .standard 4266393607
  | 8 => .standard 4266393608
  | _ => .standard 0

theorem cExt_eq : externalTag = cExt := by decide
theorem cDown_eq : downTag = cDown := by decide
theorem cTen_eq : ∀ t, 1 ≤ t → t ≤ 8 → tenantTag t = cTen t := by
  intro t h1 h8
  have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- An AS of the fabric (`4200000000` to `4200199999`), anywhere in a rendered AS path. -/
def reFab : Regex := re% "4200[01][0-9]{5}"

/-- The AS of an edge router (`42000pp2xx`), anywhere in a rendered AS path. -/
def reEdge : Regex := re% "42000[0-9][0-9]2[0-9][0-9]"

/-- What a core may hold for the prefix: from the WAN, marked external, not down, and no AS of
the fabric on its path. -/
def ACore (r : Route) : Prop :=
  r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.communities.contains cExt = true ∧
    a.communities.contains cDown = false ∧ a.communities.contains Bgp.noExport = false ∧
    a.communities.contains Bgp.noAdvertise = false ∧ Regex.find reFab a.asPath.render = false

/-- What an aggregation router may hold: from a core, external and down, no edge AS on its
path. -/
def AAggr (r : Route) : Prop :=
  r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.communities.contains cExt = true ∧
    a.communities.contains cDown = true ∧ a.communities.contains Bgp.noExport = false ∧
    a.communities.contains Bgp.noAdvertise = false ∧ Regex.find reEdge a.asPath.render = false

/-- What an edge router may hold: external and down. -/
def AEdge (r : Route) : Prop :=
  r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.communities.contains cExt = true ∧
    a.communities.contains cDown = true

/-- Whether route `r` carries the community of tenant `t` (`b`). -/
def Ten (t : Nat) (b : Bool) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ a.communities.contains (cTen t) = b

/-- The kinds of links: core to aggregation, aggregation to edge, and the two up-links. -/
inductive Kind | ca | ae | ac | ea
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The labels: the invariant of the tier's attributes, the keeping of a tenant's community,
and the delivery over a link closed to the tenants `c`. -/
inductive Lbl
  | inv (k : Kind) (g : Nat)
  | ten (k : Kind) (t : Nat) (b : Bool)
  | del (k : Kind) (c : List Nat) (g : Nat)
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def SrcA : Kind → Route → Prop
  | .ca => ACore
  | .ae => AAggr
  | .ac => AAggr
  | .ea => AEdge

def Pre : Lbl → Route → Prop
  | .inv k _, r => SrcA k r
  | .ten _ t b, r => Ten t b r
  | .del k c _, r => SrcA k r ∧ ∀ t ∈ c, Ten t false r

def Post : Lbl → Ip → Option Route → Prop
  | .inv .ca _, _, o => ∀ z, o = some z → AAggr z
  | .inv .ae _, _, o => ∀ z, o = some z → AEdge z
  | .inv .ac _, _, o => ∀ z, o = some z → False
  | .inv .ea _, _, o => ∀ z, o = some z → False
  | .ten _ t b, _, o => ∀ z, o = some z → Ten t b z
  | .del _ _ _, ip, o => ∃ z, o = some z ∧ z.nextHop = .ip ip

def Err : Lbl → String → Prop
  | .del _ _ _, _ => False
  | _, _ => True

/-- The tier of router `i` of `N` by its hostname: 0 edge, 1 aggregation, 2 core. -/
def tierIn (N : Network) (i : Nat) : Nat :=
  (tier ((N.routers[i]?.map (·.config.hostname)).getD "")).getD 9

/-- The attributes of router `i`'s tier. -/
def AOfIn (N : Network) (i : Nat) : Route → Prop :=
  match tierIn N i with
  | 2 => ACore
  | 1 => AAggr
  | _ => AEdge

/-- The interface of router `i`: its tier's attributes, and the communities of the tenants
`S` and of no other tenant. -/
def PIn (N : Network) (S : List Nat) (i : Nat) (r : Route) : Prop :=
  AOfIn N i r ∧ ∀ t, 1 ≤ t → t ≤ 8 → Ten t (decide (t ∈ S)) r

def tierOf (i : Nat) : Nat := tierIn network i

def closedOf (u v : Nat) : List Nat :=
  ((closedLinks.find? fun (a, b, _) => a == u && b == v).map (·.2.2)).getD []

def isDownIn (N : Network) (u v : Nat) : Bool :=
  (tierIn N u == 2 && tierIn N v == 1) || (tierIn N u == 1 && tierIn N v == 0)

def kindIn (N : Network) (u v : Nat) : Kind :=
  match tierIn N u, tierIn N v with
  | 2, 1 => .ca
  | 1, 0 => .ae
  | 1, 2 => .ac
  | _, _ => .ea

/-- The links of `N`, each with the labels `lbls` gives it. (`N` is an argument, so that
evaluating a table builds the network once.) -/
def specsWith (N : Network) (lbls : Network → Nat → Nat → List Lbl) : List (LinkSpec Lbl) :=
  (List.range N.size).flatMap fun v =>
    ((N.routers[v]?.map (·.bgpLinks.toList)).getD []).flatMap fun l =>
      (lbls N l.sender v).map fun lb =>
        { sender := l.sender, receiver := v, session := l.session, label := lb }

def mkTable (links : List (LinkSpec Lbl)) : LinkTable Lbl where
  net := none
  cfg := configAt snapshot
  links := links
  Pre := Pre
  Post := Post
  Err := Err

/-- The attributes of each tier. -/
def tInv : LinkTable Lbl := mkTable (specsWith network fun N u v => [.inv (kindIn N u v) (v % 10)])

/-- The attributes, by kind of link (smaller tables for `link_classes`). -/
def tInvCA : LinkTable Lbl := mkTable (specsWith network fun N u v =>
  if kindIn N u v == .ca then [.inv .ca (v % 10)] else [])
def tInvAE : LinkTable Lbl := mkTable (specsWith network fun N u v =>
  if kindIn N u v == .ae then [.inv .ae (v % 10)] else [])
def tInvUp : LinkTable Lbl := mkTable (specsWith network fun N u v =>
  if isDownIn N u v then [] else [.inv (kindIn N u v) 0])

/-- Delivery over the down-links. -/
def tDel : LinkTable Lbl := mkTable (specsWith network fun N u v =>
  if isDownIn N u v then [.del (kindIn N u v) (closedOf u v) (v % 10)] else [])

/-- The community of tenant `t` kept, or not added, over the down-links. -/
def tTen (t : Nat) : LinkTable Lbl := mkTable (specsWith network fun N u v =>
  if isDownIn N u v then [.ten (kindIn N u v) t true, .ten (kindIn N u v) t false] else [])

def tTen1 := tTen 1
def tTen2 := tTen 2
def tTen3 := tTen 3
def tTen4 := tTen 4
def tTen5 := tTen 5
def tTen6 := tTen 6
def tTen7 := tTen 7
def tTen8 := tTen 8

end FatTree.Exits.K20.Sol
