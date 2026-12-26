import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Data
import LeanBatfishLib
import Lean

/-!
# Interfaces and tables of links

The routes each router may hold for the prefix, as predicates on their attributes, and the
tables of links whose verification conditions the SMT solver proves (`link_classes`).

Routers are numbered as in the snapshot: aggregation routers `0 ≤ i < 200`, cores
`200 ≤ i < 300`, edge routers `300 ≤ i < 500`.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The community of tenant `t`, `65100:<t>`, as the residuals write it. -/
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

/-- The AS numbers of the edge routers. -/
def edgeASes : List Nat := [4200000200, 4200000201, 4200000202, 4200000203, 4200000204, 4200000205, 4200000206, 4200000207, 4200000208, 4200000209, 4200001200, 4200001201, 4200001202, 4200001203, 4200001204, 4200001205, 4200001206, 4200001207, 4200001208, 4200001209, 4200002200, 4200002201, 4200002202, 4200002203, 4200002204, 4200002205, 4200002206, 4200002207, 4200002208, 4200002209, 4200003200, 4200003201, 4200003202, 4200003203, 4200003204, 4200003205, 4200003206, 4200003207, 4200003208, 4200003209, 4200004200, 4200004201, 4200004202, 4200004203, 4200004204, 4200004205, 4200004206, 4200004207, 4200004208, 4200004209, 4200005200, 4200005201, 4200005202, 4200005203, 4200005204, 4200005205, 4200005206, 4200005207, 4200005208, 4200005209, 4200006200, 4200006201, 4200006202, 4200006203, 4200006204, 4200006205, 4200006206, 4200006207, 4200006208, 4200006209, 4200007200, 4200007201, 4200007202, 4200007203, 4200007204, 4200007205, 4200007206, 4200007207, 4200007208, 4200007209, 4200008200, 4200008201, 4200008202, 4200008203, 4200008204, 4200008205, 4200008206, 4200008207, 4200008208, 4200008209, 4200009200, 4200009201, 4200009202, 4200009203, 4200009204, 4200009205, 4200009206, 4200009207, 4200009208, 4200009209, 4200010200, 4200010201, 4200010202, 4200010203, 4200010204, 4200010205, 4200010206, 4200010207, 4200010208, 4200010209, 4200011200, 4200011201, 4200011202, 4200011203, 4200011204, 4200011205, 4200011206, 4200011207, 4200011208, 4200011209, 4200012200, 4200012201, 4200012202, 4200012203, 4200012204, 4200012205, 4200012206, 4200012207, 4200012208, 4200012209, 4200013200, 4200013201, 4200013202, 4200013203, 4200013204, 4200013205, 4200013206, 4200013207, 4200013208, 4200013209, 4200014200, 4200014201, 4200014202, 4200014203, 4200014204, 4200014205, 4200014206, 4200014207, 4200014208, 4200014209, 4200015200, 4200015201, 4200015202, 4200015203, 4200015204, 4200015205, 4200015206, 4200015207, 4200015208, 4200015209, 4200016200, 4200016201, 4200016202, 4200016203, 4200016204, 4200016205, 4200016206, 4200016207, 4200016208, 4200016209, 4200017200, 4200017201, 4200017202, 4200017203, 4200017204, 4200017205, 4200017206, 4200017207, 4200017208, 4200017209, 4200018200, 4200018201, 4200018202, 4200018203, 4200018204, 4200018205, 4200018206, 4200018207, 4200018208, 4200018209, 4200019200, 4200019201, 4200019202, 4200019203, 4200019204, 4200019205, 4200019206, 4200019207, 4200019208, 4200019209]

/-- A BGP route, not generated, routing, whose attributes satisfy `Q`. -/
def Rt (Q : BgpAttrs → Prop) (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ Q a

/-- The attributes of a core's route for the prefix: from the WAN (`65003:1`), not gone down,
exportable, and no edge router's AS on its path. -/
def CoreA (a : BgpAttrs) : Prop :=
  a.communities.contains (.standard 4260036609) = true ∧
  a.communities.contains (.standard 4259840001) = false ∧
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
  ∀ e ∈ edgeASes, Bgp.AsPath.containsAs a.asPath e = false

/-- The same without the path. -/
def CoreB (a : BgpAttrs) : Prop :=
  a.communities.contains (.standard 4260036609) = true ∧
  a.communities.contains (.standard 4259840001) = false ∧
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- An aggregation router's route: from the WAN, gone down (`65000:1`), exportable. -/
def AggrB (a : BgpAttrs) : Prop :=
  a.communities.contains (.standard 4260036609) = true ∧
  a.communities.contains (.standard 4259840001) = true ∧
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The same, with no edge router's AS on its path. -/
def AggrA (a : BgpAttrs) : Prop :=
  AggrB a ∧ ∀ e ∈ edgeASes, Bgp.AsPath.containsAs a.asPath e = false

/-- An edge router's route: from the WAN, gone down. -/
def EdgeA (a : BgpAttrs) : Prop :=
  a.communities.contains (.standard 4260036609) = true ∧
  a.communities.contains (.standard 4259840001) = true

/-- The labels of the links' conditions.
* `bits core t b`: a downward link (from a core if `core`, else from an aggregation router)
  keeps routes in the receiver's interface, and keeps whether they carry tenant `t`'s community;
* `del core closed ras`: a downward link delivers a route that carries none of the tenants
  `closed` and whose path does not hold the receiver's AS `ras`;
* `up`: an upward link sends nothing that has gone down. -/
inductive Lbl where
  | bits (core : Bool) (t : Nat) (b : Bool)
  | path
  | del (core : Bool) (closed : List Nat) (ras : Nat)
  | up
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def Pre : Lbl → Route → Prop
  | .bits true t b, r => Rt (fun a => CoreB a ∧ a.communities.contains (cTen t) = b) r
  | .path, r => Rt CoreA r
  | .bits false t b, r => Rt (fun a => AggrB a ∧ a.communities.contains (cTen t) = b) r
  | .del true cl ras, r => Rt (fun a => CoreB a ∧ (∀ t ∈ cl, a.communities.contains (cTen t) = false) ∧
      Bgp.AsPath.containsAs a.asPath ras = false) r
  | .del false cl ras, r => Rt (fun a => AggrB a ∧ (∀ t ∈ cl, a.communities.contains (cTen t) = false) ∧
      Bgp.AsPath.containsAs a.asPath ras = false) r
  | .up, r => Rt (fun a => a.communities.contains (.standard 4259840001) = true) r

def Post : Lbl → Ip → Option Route → Prop
  | .bits true t b, _, o => ∀ z, o = some z → Rt (fun a => AggrB a ∧ a.communities.contains (cTen t) = b) z
  | .path, _, o => ∀ z, o = some z → Rt (fun a => ∀ e ∈ edgeASes, Bgp.AsPath.containsAs a.asPath e = false) z
  | .bits false t b, _, o => ∀ z, o = some z → Rt (fun a => EdgeA a ∧ a.communities.contains (cTen t) = b) z
  | .del _ _ _, ip, o => ∃ z, o = some z ∧ z.nextHop = .ip ip
  | .up, _, o => ∀ z, o = some z → False

def Err : Lbl → String → Prop
  | .del _ _ _, _ => False
  | _, _ => True

/-! ## The links -/

/-- The tier of router `i`: 0 edge, 1 aggregation, 2 core. -/
def role (i : Nat) : Nat := if i < 200 then 1 else if i < 300 then 2 else 0

/-- The link from `u` to `v` goes down. -/
def isDown (u v : Nat) : Bool := (role u == 2 && role v == 1) || (role u == 1 && role v == 0)

def hostAt (i : Nat) : String := (snapshot.configs[i]!).hostname

/-- The tenants the link from `u` to `v` is closed to (data, `Data.lean`). -/
def closedOf (u v : Nat) : List Nat :=
  ((closedData.find? fun x => x.1 == hostAt u && x.2.1 == hostAt v).map (·.2.2)).getD []

/-- The labels of the link from `l.sender` to `v`. -/
def labelsOf (v : Nat) (l : BgpLink) : List Lbl :=
  if isDown l.sender v then
    let c := role l.sender == 2
    ((List.range 8).flatMap fun i => [Lbl.bits c (i + 1) true, Lbl.bits c (i + 1) false]) ++
      (if c then [Lbl.path] else []) ++
      [Lbl.del c (closedOf l.sender v) l.session.localAs]
  else [Lbl.up]

/-- The links whose labels satisfy `keep`. -/
def specs (keep : Lbl → Bool) : List (LinkSpec Lbl) :=
  (List.range 500).flatMap fun v => (network.routers[v]!.bgpLinks.toList.flatMap fun l =>
    (labelsOf v l).filterMap fun lb =>
      if keep lb then some { sender := l.sender, receiver := v, session := l.session, label := lb }
      else none)

def keepBits (t : Nat) (b : Bool) : Lbl → Bool
  | .bits _ t' b' => t' == t && b' == b
  | _ => false

def keepPath : Lbl → Bool
  | .path => true
  | _ => false

def keepDel : Lbl → Bool
  | .del _ _ _ => true
  | _ => false

def keepUp : Lbl → Bool
  | .up => true
  | _ => false

end FatTree.Exits.K20.Trial
