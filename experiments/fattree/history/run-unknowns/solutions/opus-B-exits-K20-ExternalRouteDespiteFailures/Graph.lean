import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib
import experiments.fattree.runs.trial.Links

/-!
# The CB-graph's shape, computed

Tiers, the links that go down the fat tree, the representative routes on which the policies
of a link are run, and which down-links are open for the tenants `S`.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

abbrev n : Nat := network.size

def routerAt (N : Network) (i : Fin N.size) : Router := N.routers[i]

/-- The predicates of a router: `conn` (its main RIB resolves its neighbors' addresses) and
`route` (it selects an active route for the prefix). -/
inductive P
  | conn
  | route
  deriving DecidableEq, Repr

/-- The tier of a router: 0 edge, 1 aggregation, 2 core, 3 other. -/
def tierOf (i : Fin n) : Nat := (tier (hostOf network i)).getD 3

/-- The tier of an AS number of the fabric. -/
def asTier (a : Nat) : Nat :=
  if a ≥ 4200100000 then 2 else if (a - 4200000000) % 1000 ≥ 200 then 0 else 1

/-- AS `a` is the AS of a router of tier at most `t`. -/
def asBlocked (t a : Nat) : Bool := decide (4200000000 ≤ a) && decide (asTier a ≤ t)

/-- The membership of `Kc` in a good route for the tenants `S` at tier `t`. -/
def kap (S : List Nat) (t : Nat) (c : Community) : Bool :=
  (S.map tenantTag).contains c || c == externalTag || (c == downTag && decide (t < 2))

/-- Membership agrees on `Kc`. -/
def agreeK (κ1 κ2 : Community → Bool) : Bool := Kc.all fun c => κ1 c == κ2 c

/-- What crosses the session `l` of router `j`, from a good route of its sender at tier `t`. -/
def crossAbs (S : List Nat) (t : Nat) (j : Fin n) (l : BgpLink) : Option (Option (Community → Bool)) :=
  match network.routers[l.sender]? with
  | none => none
  | some k => absCross k.config (routerAt network j).config l.session.reverse.localEnd.af.exportPolicy
      l.session.localEnd.af.importPolicy (kap S t)

/-- The link from `k` to `j` goes down. -/
def isDown (k j : Fin n) : Bool := tierOf k == tierOf j + 1 && tierOf k ≤ 2

/-- The BGP links of the network: (sender, receiver, session). -/
def links : List (Fin n × Fin n × BgpLink) :=
  (List.finRange n).flatMap fun j => (routerAt network j).bgpLinks.toList.filterMap fun l =>
    if h : l.sender < n then some (⟨l.sender, h⟩, j, l) else none

/-- The down-links open for the tenants `S`: the representative route crosses them. -/
def openLinks (S : List Nat) : List (Fin n × Fin n) :=
  (links.filter fun (k, j, l) => isDown k j && (match crossAbs S (tierOf k) j l with
    | some (some _) => true
    | _ => false)).map
    fun (k, j, _) => (k, j)

def isCoreB (i : Fin n) : Bool := tierOf i == 2
def isEdgeB (i : Fin n) : Bool := tierOf i == 0

/-! ## The CB-graph's roots and edges -/

def roots (W : List (Fin n)) : List (Root n P) :=
  (List.finRange n).map (fun v => { router := v, own := [], concl := .conn }) ++
  ((List.finRange n).filter fun c => isCoreB c && !W.contains c).map
    fun c => { router := c, own := [.conn], concl := .route }

def edgesOf (L : List (Fin n × Fin n)) : List (Edge n P) :=
  L.map fun (k, j) => { src := k, prem := .route, dst := j, own := [.conn], concl := .route }

/-! ## Certificates: disjoint paths core → aggregation → edge -/

/-- For edge router `e`, one path through each aggregation router that has one. -/
def certOf (L : List (Fin n × Fin n)) (e : Fin n) : List (Fin n × Fin n) :=
  (L.filter fun (_, j) => j == e).filterMap fun (a, _) =>
    (L.find? fun (c, a') => a' == a && isCoreB c).map fun (c, _) => (c, a)

/-- The routers of the paths are distinct, and distinct from `e`. -/
def distinctPaths (e : Fin n) : List (Fin n × Fin n) → Bool
  | [] => true
  | (c, a) :: rest => c != e && a != e && c != a &&
      rest.all (fun (c', a') => c != c' && c != a' && a != c' && a != a') && distinctPaths e rest

def certOk (L : List (Fin n × Fin n)) (e : Fin n) (cert : List (Fin n × Fin n)) : Bool :=
  decide (4 ≤ cert.length) && distinctPaths e cert &&
    cert.all fun (c, a) => isCoreB c && L.contains (c, a) && L.contains (a, e)

/-- The tenant lists the theorem allows. -/
def allS : List (List Nat) :=
  ((List.range 8).map fun a => [a + 1]) ++
  ((List.range 8).flatMap fun a => (List.range 8).map fun b => [a + 1, b + 1])

end FatTree.Exits.K20.Trial

namespace FatTree.Exits.K20.Trial

/-- Every edge router has a certificate in the open links `L`. -/
def certsFor (L : List (Fin n × Fin n)) : Bool :=
  (List.finRange n).all fun e => !isEdgeB e || certOk L e (certOf L e)

def allCerts : Bool := allS.all fun S => certsFor (openLinks S)

end FatTree.Exits.K20.Trial
