import LeanBatfishLib

/-!
# Symbolic interfaces of the fat trees, and the links' verification conditions

The routes a router may hold for a destination `d` (see `NOTES.md`), as predicates on the
route's attributes, written so that **one verification condition per link serves every
destination**: the tenant set of the destination enters only through the atoms `Allowed t p`
("tenant `t` may be on routes for prefix `p`"), which the solver treats as Boolean variables.

* `TOkA a p`: every tenant community `65100:t` on the route is allowed for its prefix;
* edge routers: the route went down (`65000:1`), or the edge's own tenants are allowed for the
  prefix (so what the edge sends up, tagged with its tenants, stays `TOkA`);
* aggregation routers: weight 0, and either not down with local preference ≥ 150 (from an edge)
  or down with local preference ≤ 120 (from a core);
* cores: not down.

`table` lists the BGP links of a network that the staged resolver supports, each with a label
`(kind, t₁, t₂)`: the kind of link (0 edge→aggregation with the edge's tenants `t₁ t₂`,
1 aggregation→edge, 2 aggregation→core, 3 core→aggregation). The labels are hints computed from
the links' residuals; the conditions proved for them do not depend on their correctness.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- `65000:1`, the community of routes that went down a link. -/
def DOWN : Community := .standard 4259840001

/-- The community of tenant `t`, `65100:t`. -/
def tenantComm (t : Nat) : Community := .standard (UInt32.ofNat (65100 * 65536 + t))

/-- The tenants of the destination of prefix `p`: given by `tenantsOf`, set when the interfaces
are instantiated for a network. For the solver, an atom. -/
def Allowed (tenantsOf : Prefix → List Nat) (t : Nat) (p : Prefix) : Prop := t ∈ tenantsOf p

section
variable (A : Nat → Prefix → Prop)

/-- Every tenant community on the route is allowed for the prefix. -/
def TOkA (a : BgpAttrs) (p : Prefix) : Prop :=
  (a.communities.contains (.standard 4266393601) = true → A 1 p) ∧
  (a.communities.contains (.standard 4266393602) = true → A 2 p) ∧
  (a.communities.contains (.standard 4266393603) = true → A 3 p) ∧
  (a.communities.contains (.standard 4266393604) = true → A 4 p) ∧
  (a.communities.contains (.standard 4266393605) = true → A 5 p) ∧
  (a.communities.contains (.standard 4266393606) = true → A 6 p) ∧
  (a.communities.contains (.standard 4266393607) = true → A 7 p) ∧
  (a.communities.contains (.standard 4266393608) = true → A 8 p)

/-- The interface of an edge router whose servers belong to tenants `t₁` and `t₂`. -/
def EdgeIf (t₁ t₂ : Nat) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ TOkA A a r.network ∧
    (a.communities.contains DOWN = true ∨ (A t₁ r.network ∧ A t₂ r.network))

/-- The interface of an aggregation router. -/
def AggrIf (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ TOkA A a r.network ∧ a.weight = 0 ∧
    ((a.communities.contains DOWN = false ∧ a.localPreference ≥ 150) ∨
     (a.communities.contains DOWN = true ∧ a.localPreference ≤ 120))

/-- The interface of a core. -/
def CoreIf (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ TOkA A a r.network ∧ a.communities.contains DOWN = false

/-- What a link delivers to an edge router: a route that went down. -/
def DownIf (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ TOkA A a r.network ∧ a.communities.contains DOWN = true

/-- What a core sends to an aggregation router: down, with weight 0 and local preference
at most 120. -/
def FromCoreIf (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ TOkA A a r.network ∧ a.weight = 0 ∧
    a.communities.contains DOWN = true ∧ a.localPreference ≤ 120

/-- The precondition of a link of kind `k`: the sender's interface. -/
def PreK : Nat × Nat × Nat → Route → Prop
  | (0, t₁, t₂) => EdgeIf A t₁ t₂
  | (1, _) => AggrIf A
  | (2, _) => AggrIf A
  | _ => CoreIf A

/-- The postcondition of a link of kind `k`, on the route the receiver imports: within the
receiver's interface. -/
def PostK : Nat × Nat × Nat → Route → Prop
  | (0, _) => AggrIf A
  | (1, _) => DownIf A
  | (2, _) => CoreIf A
  | _ => FromCoreIf A

end

/-! ## Labels, from the residuals -/

/-- The tenant numbers among communities. -/
def tenantsIn (cs : Array Community) : List Nat :=
  (cs.toList.filterMap fun c => match c with
    | .standard v => if 4266393601 ≤ v.toNat ∧ v.toNat ≤ 4266393608 then some (v.toNat - 4266393600)
      else none
    | _ => none).eraseDups

def csetTenants : CSet → List Nat
  | .lit cs => tenantsIn cs
  | .cons a b => csetTenants a ++ csetTenants b
  | .union a => csetTenants a
  | _ => []

/-- The tenants a residual program tags routes with. -/
def treeTenants {α : Type} : Tree α → List Nat
  | .ite _ t f => treeTenants t ++ treeTenants f
  | .act (.setComm _ cs) k => csetTenants cs ++ treeTenants k
  | .act _ k => treeTenants k
  | _ => []

/-- The kind of a link from the hostnames of its ends. -/
def kindOf (s r : String) : Nat :=
  if s.startsWith "edge" then 0 else if r.startsWith "edge" then 1
  else if r.startsWith "core" then 2 else 3

/-- The label of a link: its kind, and for an edge's uplink the tenants it tags. -/
def labelOf (L : LinkRes) (s r : String) : Nat × Nat × Nat :=
  let k := kindOf s r
  if k = 0 then
    match (treeTenants L.exp ++ (L.impPolicy.map treeTenants).getD []).eraseDups with
    | [t] => (0, t, t)
    | t₁ :: t₂ :: _ => (0, t₁, t₂)
    | [] => (0, 0, 0)
  else (k, 0, 0)

/-- The BGP links of network `N` (configurations `cfg`) that the staged resolver supports, with
their labels. -/
def supportedLinks (N : Network) (cfg : Nat → Configuration) : List (LinkSpec (Nat × Nat × Nat)) :=
  N.routers.toList.flatMap fun r => r.bgpLinks.toList.filterMap fun l =>
    let L := resolveLink none (cfg l.sender) (cfg r.index) l.session
    if L.supported then
      some { sender := l.sender, receiver := r.index, session := l.session,
             label := labelOf L (cfg l.sender).hostname (cfg r.index).hostname }
    else none

/-- The links' conditions: the transfer keeps a route of the sender's interface within the
receiver's, and never fails. -/
def keepsTable (N : Network) (cfg : Nat → Configuration) (tenantsOf : Prefix → List Nat) :
    LinkTable (Nat × Nat × Nat) where
  net := none
  cfg := cfg
  links := supportedLinks N cfg
  Pre := PreK (Allowed tenantsOf)
  Post := fun k _ o => ∀ z, o = some z → PostK (Allowed tenantsOf) k z
  Err := fun _ _ => False


/-! ## Delivery -/

def ctestTenants : CTest → List Nat
  | .has c => tenantsIn #[c]
  | .and a b | .or a b => ctestTenants a ++ ctestTenants b
  | .not a => ctestTenants a
  | .ite a b c => ctestTenants a ++ ctestTenants b ++ ctestTenants c
  | _ => []

/-- The tenants a residual program tests: those the link is closed to. -/
def treeTested {α : Type} : Tree α → List Nat
  | .ite (.comm _ _ t) a b => ctestTenants t ++ treeTested a ++ treeTested b
  | .ite _ a b => treeTested a ++ treeTested b
  | .act _ k => treeTested k
  | _ => []

/-- The tenants link `L` is closed to (a hint). -/
def closedOf (L : LinkRes) : List Nat :=
  (treeTested L.exp ++ (L.impPolicy.map treeTested).getD []).eraseDups

/-- None of the tenants `C` is allowed for the prefix. -/
def Avoids (A : Nat → Prefix → Prop) : List Nat → Prefix → Prop
  | [], _ => True
  | t :: ts, p => ¬ A t p ∧ Avoids A ts p

/-- The precondition of delivery over a link of kind `k` closed to `C`: the sender's interface,
not down where the link goes up, and none of `C` allowed for the prefix. -/
def DelPre (A : Nat → Prefix → Prop) : (Nat × Nat × Nat) × List Nat → Route → Prop
  | ((0, t₁, t₂), C) => fun r => EdgeIf A t₁ t₂ r ∧ Avoids A C r.network ∧
      ∃ a, r.bgp = some a ∧ a.communities.contains DOWN = false
  | ((2, _), C) => fun r => AggrIf A r ∧ Avoids A C r.network ∧
      ∃ a, r.bgp = some a ∧ a.communities.contains DOWN = false
  | (k, C) => fun r => PreK A k r ∧ Avoids A C r.network

/-- The BGP links the resolver supports, labelled with their kind and closed tenants. -/
def deliverLinks (N : Network) (cfg : Nat → Configuration) :
    List (LinkSpec ((Nat × Nat × Nat) × List Nat)) :=
  N.routers.toList.flatMap fun r => r.bgpLinks.toList.filterMap fun l =>
    let L := resolveLink none (cfg l.sender) (cfg r.index) l.session
    if L.supported then
      some { sender := l.sender, receiver := r.index, session := l.session,
             label := (labelOf L (cfg l.sender).hostname (cfg r.index).hostname, closedOf L) }
    else none

/-- The links' delivery conditions: a route of the sender's interface that avoids the tenants
the link is closed to (and is not down, going up) arrives, with the sender's address as next
hop. **Not provable as stated**: the receiver drops a route whose AS path has its own AS, and a
label-free precondition cannot say that the path avoids the receiver's AS (an identifier of
the class); the routes may also carry `no-export`/`no-advertise` (to add). See `NOTES.md`. -/
def deliverTable (N : Network) (cfg : Nat → Configuration) (tenantsOf : Prefix → List Nat) :
    LinkTable ((Nat × Nat × Nat) × List Nat) where
  net := none
  cfg := cfg
  links := deliverLinks N cfg
  Pre := DelPre (Allowed tenantsOf)
  Post := fun _ ip o => ∃ z, o = some z ∧ z.nextHop = .ip ip
  Err := fun _ _ => False

end FatTree.Trial

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- `keepsTable` restricted to the links of one kind (to split the work on large networks). -/
def keepsTableOf (N : Network) (cfg : Nat → Configuration) (tenantsOf : Prefix → List Nat)
    (kind : Nat) : LinkTable (Nat × Nat × Nat) :=
  { keepsTable N cfg tenantsOf with
    links := (supportedLinks N cfg).filter (·.label.1 == kind) }

end FatTree.Trial

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- `keepsTableOf` restricted further to the links whose receiver is `j` modulo `m`. -/
def keepsTableChunk (N : Network) (cfg : Nat → Configuration) (tenantsOf : Prefix → List Nat)
    (kind m j : Nat) : LinkTable (Nat × Nat × Nat) :=
  { keepsTable N cfg tenantsOf with
    links := (supportedLinks N cfg).filter fun l => l.label.1 == kind && l.receiver % m == j }

end FatTree.Trial
