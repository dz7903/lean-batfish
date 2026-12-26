import Crush.Frontend.Tactic
import experiments.fattree.spec.exits.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib

/-!
# Interfaces and link tables for the fat tree with 4 pods
-/

namespace FatTree.Exits.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The tier of router `u`: 0 edge, 1 aggregation, 2 core (by index). -/
def tierOf (u : Nat) : Nat := if u < 8 then 1 else if u < 12 then 2 else 0

/-- The AS numbers of the edge routers of pod `q`. -/
def edgeAses (q : Nat) : List Nat := [4200000200 + 1000 * q, 4200000201 + 1000 * q]

/-- The AS numbers of the aggregation and edge routers. -/
def lowAses : List Nat :=
  [0, 1, 2, 3].flatMap fun q => [4200000100 + 1000 * q, 4200000101 + 1000 * q] ++ edgeAses q

/-- None of the ASes `l` is on the path of `r`. -/
def NoAs (l : List Nat) (r : Route) : Prop :=
  ∀ a ∈ l, Bgp.AsPath.containsAs (r.bgp.getD {}).asPath a = false

/-- What every route for the prefix at any router satisfies, apart from its tenants. -/
def Base (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = false ∧
  (communitiesOf r).contains externalTag = true ∧
  (communitiesOf r).contains Bgp.noAdvertise = false ∧
  (communitiesOf r).contains Bgp.noExport = false

/-- The interface of router `u`, apart from tenants (S-free). -/
def C (u : Nat) (r : Route) : Prop :=
  Base r ∧
  (if u < 8 then (communitiesOf r).contains downTag = true ∧ NoAs (edgeAses (u / 2)) r
   else if u < 12 then NoAs lowAses r
   else (communitiesOf r).contains downTag = true)

/-- The tenants a link is closed to (from receiver `v`'s and sender `u`'s view). -/
def closed (u v : Nat) : List Nat :=
  if (u == 1 && v == 11) || (u == 11 && v == 1) then [2, 7]
  else if (u == 2 && v == 9) || (u == 9 && v == 2) || (u == 4 && v == 9) || (u == 9 && v == 4)
  then [7] else []

inductive Kind
  | common
  | ten (t : Nat) (b : Bool)
  | deliver
  deriving DecidableEq, Lean.ToExpr, Repr

structure Lbl where
  kind : Kind
  u : Nat
  v : Nat
  deriving DecidableEq, Lean.ToExpr, Repr

def Pre (l : Lbl) (r : Route) : Prop :=
  match l.kind with
  | .common => C l.u r
  | .ten t b => C l.u r ∧ (communitiesOf r).contains (tenantTag t) = b
  | .deliver => C l.u r ∧ ∀ t ∈ closed l.u l.v, (communitiesOf r).contains (tenantTag t) = false

def Post (l : Lbl) (ip : Ip) (o : Option Route) : Prop :=
  match l.kind with
  | .common => ∀ z, o = some z → C l.v z
  | .ten t b => ∀ z, o = some z → (communitiesOf z).contains (tenantTag t) = b
  | .deliver => ∃ z, o = some z ∧ z.nextHop = .ip ip

def Err (l : Lbl) (_ : String) : Prop :=
  match l.kind with
  | .deliver => False
  | _ => True

/-- The BGP links of the network: sender, receiver, session. -/
def bgpLinks : List (Nat × Nat × Bgp.Session) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.map fun l => (l.sender, r.index, l.session)

def kinds (u v : Nat) : List Kind :=
  [.common] ++ ([1, 2, 3, 4, 5, 6, 7, 8].flatMap fun t => [.ten t true, .ten t false]) ++
    (if tierOf v < tierOf u then [.deliver] else [])

def table : LinkTable Lbl where
  net := none
  cfg := configAt snapshot
  links := bgpLinks.flatMap fun (u, v, s) =>
    (kinds u v).map fun k => { sender := u, receiver := v, session := s, label := ⟨k, u, v⟩ }
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Exits.K4.Sol
