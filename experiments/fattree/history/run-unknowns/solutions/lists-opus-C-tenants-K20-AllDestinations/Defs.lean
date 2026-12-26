import experiments.fattree.runs.trial.PathFacts

/-!
# Interfaces of the routes for a server subnet, by tier

The routes a router may hold for the server subnet of an edge router, as predicates on a
route's attributes: its communities, local preference, weight, origin and the rendering of its
AS path. They do not depend on which edge router the destination belongs to: what a route's
prefix says about its tenants and its owner (`Allowed`, `OwnerIs`, `OwnerInPod`) stays opaque
to the solver, and is decided for each destination by computation on prefixes.
-/

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model

/-- `65000:1`: the route went down a link. -/
def cDown : Community := .standard 4259840001

/-- `65100:t`: the route is for tenant `t`. -/
def cT : Nat → Community
  | 1 => .standard 4266393601 | 2 => .standard 4266393602 | 3 => .standard 4266393603
  | 4 => .standard 4266393604 | 5 => .standard 4266393605 | 6 => .standard 4266393606
  | 7 => .standard 4266393607 | 8 => .standard 4266393608 | _ => .standard 4266393600

/-- A route for prefix `n` may carry tenant `t`'s community: `n` is the server subnet of an edge
router that tags its routes for `t`. Opaque to the solver. -/
def Allowed (t : Nat) (n : Prefix) : Prop :=
  ∃ k, k < 200 ∧ t ∈ edgeTenantsTable[k]! ∧ n = serverSubnet (k / 10) (k % 10)

/-- The tenant communities of a route are allowed for its prefix, and it may be exported. -/
def TenOK (cs : CommunitySet) (n : Prefix) : Prop :=
  (cs.contains (cT 1) = true → Allowed 1 n) ∧ (cs.contains (cT 2) = true → Allowed 2 n) ∧
  (cs.contains (cT 3) = true → Allowed 3 n) ∧ (cs.contains (cT 4) = true → Allowed 4 n) ∧
  (cs.contains (cT 5) = true → Allowed 5 n) ∧ (cs.contains (cT 6) = true → Allowed 6 n) ∧
  (cs.contains (cT 7) = true → Allowed 7 n) ∧ (cs.contains (cT 8) = true → Allowed 8 n) ∧
  cs.contains Bgp.noAdvertise = false ∧ cs.contains Bgp.noExport = false

/-- The tenants `U` are allowed for prefix `n`. -/
def OwnE : List Nat → Prefix → Prop
  | [], _ => True
  | t :: U, n => Allowed t n ∧ OwnE U n

/-- The route carries none of the tenants `C`. -/
def Avoid : List Nat → CommunitySet → Prop
  | [], _ => True
  | t :: C, cs => cs.contains (cT t) = false ∧ Avoid C cs

/-- BGP attributes held by `edge<p>_<x>`, which tags with tenants `U`: a route from above went
down, and one that did not is its own. -/
def AE (p x : Nat) (U : List Nat) (n : Prefix) (a : BgpAttrs) : Prop :=
  TenOK a.communities n ∧
  (a.communities.contains cDown = true → a.weight = 0 ∧ a.originMechanism = .learned) ∧
  (a.communities.contains cDown = false → a.weight = 32768 ∧ OwnE U n ∧ OwnerIs p x n ∧
    OwnerAS (edgeAS p x) n ∧ AggrOKs p n ∧ NoAS a.asPath ∧ NoAggrOf p a.asPath)

/-- BGP attributes an edge router receives. -/
def AEdown (n : Prefix) (a : BgpAttrs) : Prop :=
  TenOK a.communities n ∧ a.communities.contains cDown = true ∧ a.weight = 0 ∧
    a.originMechanism = .learned

/-- BGP attributes held by an aggregation router of pod `q`: from below (from the owner, an
edge router of its pod) with a high preference, or from above with a low one. -/
def AA (q : Nat) (n : Prefix) (a : BgpAttrs) : Prop :=
  TenOK a.communities n ∧ a.weight = 0 ∧ a.originMechanism = .learned ∧
  (a.communities.contains cDown = true → a.localPreference ≤ 120) ∧
  (a.communities.contains cDown = false → 150 ≤ a.localPreference ∧ OnlyEdges a.asPath ∧
    AggrOKs q n) ∧
  EdgeOwn a.asPath n

/-- BGP attributes held by a core `core<c>` with `c / 10 = i`: from an aggregation router and
the owner, of one pod. -/
def AC (n : Prefix) (a : BgpAttrs) : Prop :=
  TenOK a.communities n ∧ CoreOwn a.asPath n

/-- A sender: tier (0 edge, 1 aggregation, 2 core), pod, index (of an edge router; `c / 10` for `core<c>`), and an edge router's tenants. -/
abbrev SLabel := Nat × Nat × Nat × List Nat
/-- A receiver: tier, pod, index. -/
abbrev RLabel := Nat × Nat × Nat

/-- The attributes a sender holds. -/
def SAttr : SLabel → Prefix → BgpAttrs → Prop
  | (0, p, x, U) => AE p x U
  | (1, q, _, _) => AA q
  | _ => AC

/-- The attributes a receiver gets. -/
def RAttr : RLabel → Prefix → BgpAttrs → Prop
  | (0, _, _) => AEdown
  | (1, q, _) => AA q
  | _ => AC

/-- A BGP route whose attributes satisfy `A`. -/
def BgpP (A : Prefix → BgpAttrs → Prop) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ r.generated = false ∧ A r.network a

/-- The label of a link of the table of interfaces. -/
abbrev KLabel := SLabel × RLabel

def KPre (l : KLabel) (r : Route) : Prop := BgpP (SAttr l.1) r

/-- What a route from an edge router is: not from above. -/
def FromEdge : Nat → Route → Prop
  | 0, z => z.communities.contains cDown = false
  | _, _ => True

/-- BGP attributes an aggregation router receives from a core. -/
def AAdown (n : Prefix) (a : BgpAttrs) : Prop :=
  TenOK a.communities n ∧ a.weight = 0 ∧ a.originMechanism = .learned ∧
  a.communities.contains cDown = true ∧ a.localPreference ≤ 120 ∧ EdgeOwn a.asPath n

/-- The attributes a receiver gets over a link. -/
def RAttrK : KLabel → Prefix → BgpAttrs → Prop
  | ((2, _, _, _), (1, _, _)) => AAdown
  | (_, r) => RAttr r

def KPost (l : KLabel) (ip : Ip) (o : Option Route) : Prop :=
  ∀ z, o = some z → BgpP (RAttrK l) z ∧ (z.bgp.map (·.receivedFrom)) = some (.ip ip) ∧
    FromEdge l.1.1 z

/-- The label of a link of the table of deliveries: the link's, and the tenants it is closed to. -/
abbrev DLabel := KLabel × List Nat

/-- What the sender's route must be for the link to deliver it, besides its interface: it went
up only (on a link up), and the receiver is not on its path. -/
def Deliverable : KLabel → Route → Prop
  | ((0, _, _, _), _), r => r.communities.contains cDown = false
  | ((1, _, _, _), (2, _, _)), r => r.communities.contains cDown = false
  | ((2, _, _, _), (1, q, i)), r => ¬ AggrOK (aggrAS q i) r.network
  | ((1, _, _, _), (0, q, y)), r => ¬ OwnerAS (edgeAS q y) r.network
  | _, _ => True

def DPre (l : DLabel) (r : Route) : Prop :=
  KPre l.1 r ∧ Avoid l.2 r.communities ∧ Deliverable l.1 r

def DPost (l : DLabel) (ip : Ip) (o : Option Route) : Prop :=
  ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ FromEdge l.1.1.1 z

end FatTree.Tenants.K20.Sol
