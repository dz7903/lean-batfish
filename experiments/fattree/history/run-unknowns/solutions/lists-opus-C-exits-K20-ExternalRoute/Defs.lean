import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib

/-!
# Definitions of the proof (20 pods)

The tiers of the routers, the symbolic interfaces of the routes for the external prefix, and
the tables of BGP links whose verification conditions `link_classes` proves.

The interfaces do not mention the tenants `S` of the theorem: a link's conditions are stated
for each tenant `t` and membership `c` of its community separately (`keep d t c`), so that
the conditions of all `S` follow from the same 16 labels.
-/

namespace FatTree.Exits.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-! ## Tiers -/

/-- The tier of router `i`: 0 edge, 1 aggregation, 2 core (3 for none). -/
def tierOf (i : Nat) : Nat :=
  match tier (network.routers[i]!.config.hostname) with
  | some k => k
  | none => 3

/-! ## Interfaces -/

/-- The communities the interfaces name, as literals: tenants, `downTag`, `externalTag`. -/
def tc : Nat → Community
  | 1 => .standard 4266393601
  | 2 => .standard 4266393602
  | 3 => .standard 4266393603
  | 4 => .standard 4266393604
  | 5 => .standard 4266393605
  | 6 => .standard 4266393606
  | 7 => .standard 4266393607
  | 8 => .standard 4266393608
  | _ => .standard 0

def downC : Community := .standard 4259840001
def noExpC : Community := .standard 4294967041
def noAdvC : Community := .standard 4294967042
theorem noExpC_eq : noExpC = Bgp.noExport := by decide
theorem noAdvC_eq : noAdvC = Bgp.noAdvertise := by decide
def extC : Community := .standard 4260036609

theorem downC_eq : downC = downTag := by decide
theorem extC_eq : extC = externalTag := by decide
theorem tc_eq {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) : tc t = tenantTag t := by
  match t, h1, h8 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ => decide

/-- The tenant tags of `K` are not among the communities `cs`. -/
def NoTen : List Nat → CommunitySet → Prop
  | [], _ => True
  | t :: K, cs => cs.contains (tc t) = false ∧ NoTen K cs

/-- A route learned from the WAN: a BGP route that is not generated, routing, carries
`externalTag` and neither `NO_EXPORT` nor `NO_ADVERTISE`, and carries `downTag` exactly
when `down`. -/
def BaseI (down : Bool) (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = false ∧
  ∃ a, r.bgp = some a ∧ a.communities.contains extC = true ∧
    a.communities.contains downC = down ∧ a.communities.contains noExpC = false ∧
    a.communities.contains noAdvC = false

/-- The community of tenant `t` is on route `r` exactly when `c`. -/
def TenI (t : Nat) (c : Bool) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ a.communities.contains (tc t) = c

/-- Route `r` carries none of the tenant tags of `K`. -/
def NoTenI (K : List Nat) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ NoTen K a.communities

/-- Route `r` carries neither `NO_EXPORT` nor `NO_ADVERTISE`, as pre-export names them. -/
def NoExpI (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ a.communities.contains Bgp.noExport = false ∧
    a.communities.contains Bgp.noAdvertise = false

/-- None of the ASes of `L` is on the path `p`. -/
def NoAS : List Nat → AsPath → Prop
  | [], _ => True
  | x :: L, p => Bgp.AsPath.containsAs p x = false ∧ NoAS L p

/-- None of the ASes of `L` is on route `r`'s AS path. -/
def NoASI (L : List Nat) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ NoAS L a.asPath

/-! ## Labels of links -/

inductive Lbl where
  /-- A route that went down does not go up. -/
  | up
  /-- Down a link, the route stays external, goes down, and keeps tenant `t`'s membership. -/
  | keep (d : Bool) (t : Nat) (c : Bool)
  /-- Down a link, a route without the tenants `K` is delivered, with the sender's address as
  next hop. -/
  | deliver (d : Bool) (K : List Nat) (A : Nat)
  /-- From a core down a link, a route without the ASes `L` (the edge routers') on its path stays
  so. -/
  | asKeep (L : List Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

def LPre : Lbl → Route → Prop
  | .up, r => BaseI true r
  | .keep d t c, r => BaseI d r ∧ TenI t c r
  | .deliver d K A, r => BaseI d r ∧ NoTenI K r ∧ NoASI [A] r ∧ NoExpI r
  | .asKeep L, r => BaseI false r ∧ NoASI L r

def LPost : Lbl → Ip → Option Route → Prop
  | .up, _, o => o = none
  | .keep _ t c, _, o => ∀ z, o = some z → BaseI true z ∧ TenI t c z
  | .deliver _ _ _, ip, o => ∃ z, o = some z ∧ z.nextHop = .ip ip
  | .asKeep L, _, o => ∀ z, o = some z → NoASI L z

def LErr : Lbl → String → Prop
  | .deliver _ _ _, _ => False
  | _, _ => True

/-! ## The links -/

/-- The BGP links of the network: sender, receiver, session seen from the receiver. -/
def allLinks : List (Nat × Nat × Bgp.Session) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!.bgpLinks.toList.map fun l => (l.sender, v, l.session))

/-- Links that go down a tier. -/
def downLinks : List (Nat × Nat × Bgp.Session) :=
  allLinks.filter fun x => tierOf x.1 == tierOf x.2.1 + 1

/-- Links that go up a tier. -/
def upLinks : List (Nat × Nat × Bgp.Session) :=
  allLinks.filter fun x => tierOf x.1 + 1 == tierOf x.2.1

/-- The sender's routes carry `downTag` unless it is a core. -/
def downOf (u : Nat) : Bool := tierOf u != 2

/-! ## The tenants a link tests -/

def ctestComms : CTest → List Community
  | .has c => [c]
  | .and a b => ctestComms a ++ ctestComms b
  | .or a b => ctestComms a ++ ctestComms b
  | .not a => ctestComms a
  | .ite c t f => ctestComms c ++ ctestComms t ++ ctestComms f
  | _ => []

def condComms : Cond → List Community
  | .comm _ _ t => ctestComms t
  | _ => []

def treeComms : Tree Bool → List Community
  | .ite c t f => condComms c ++ treeComms t ++ treeComms f
  | .act _ k => treeComms k
  | _ => []

/-- The tenants whose communities the policies of a link test. -/
def tenK (x : Nat × Nat × Bgp.Session) : List Nat :=
  let L := resolveLink none (configAt snapshot x.1) (configAt snapshot x.2.1) x.2.2
  let cs := treeComms L.exp ++ (L.impPolicy.map treeComms).getD []
  (List.range' 1 8).filter fun t => cs.contains (tenantTag t)

theorem tenK_range {x : Nat × Nat × Bgp.Session} {t : Nat} (h : t ∈ tenK x) : 1 ≤ t ∧ t ≤ 8 := by
  unfold tenK at h
  have := (List.mem_filter.mp h).1
  simp only [List.mem_range'] at this
  omega

/-! ## Tables -/

def upTable : LinkTable Lbl where
  net := none
  cfg := configAt snapshot
  links := upLinks.map fun x => { sender := x.1, receiver := x.2.1, session := x.2.2, label := .up }
  Pre := LPre
  Post := LPost
  Err := LErr

def keepTable (t : Nat) : LinkTable Lbl where
  net := none
  cfg := configAt snapshot
  links := downLinks.flatMap fun x => [true, false].map fun c =>
    { sender := x.1, receiver := x.2.1, session := x.2.2, label := .keep (downOf x.1) t c }
  Pre := LPre
  Post := LPost
  Err := LErr

def deliverTable : LinkTable Lbl where
  net := none
  cfg := configAt snapshot
  links := downLinks.map fun x =>
    { sender := x.1, receiver := x.2.1, session := x.2.2, label := .deliver (downOf x.1) (tenK x) x.2.2.localAs }
  Pre := LPre
  Post := LPost
  Err := LErr

/-- The ASes of the aggregation routers and of the edge routers, as their sessions down from a
core or an aggregation router have them. -/
def aggrASes : List Nat :=
  ((downLinks.filter fun x => tierOf x.1 == 2).map (·.2.2.localAs)).eraseDups
def edgeASes : List Nat :=
  ((downLinks.filter fun x => tierOf x.1 == 1).map (·.2.2.localAs)).eraseDups

/-- The links down from the cores. -/
def coreDownLinks : List (Nat × Nat × Bgp.Session) := downLinks.filter fun x => tierOf x.1 == 2

def asTable : LinkTable Lbl where
  net := none
  cfg := configAt snapshot
  links := coreDownLinks.map fun x =>
    { sender := x.1, receiver := x.2.1, session := x.2.2, label := .asKeep edgeASes }
  Pre := LPre
  Post := LPost
  Err := LErr

def keepTable1 : LinkTable Lbl := keepTable 1
def keepTable2 : LinkTable Lbl := keepTable 2
def keepTable3 : LinkTable Lbl := keepTable 3
def keepTable4 : LinkTable Lbl := keepTable 4
def keepTable5 : LinkTable Lbl := keepTable 5
def keepTable6 : LinkTable Lbl := keepTable 6
def keepTable7 : LinkTable Lbl := keepTable 7
def keepTable8 : LinkTable Lbl := keepTable 8

end FatTree.Exits.K20.Proof
