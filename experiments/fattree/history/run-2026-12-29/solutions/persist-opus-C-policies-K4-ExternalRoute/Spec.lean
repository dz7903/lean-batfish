import Crush.Frontend.Tactic
import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib.Smt.Reach
import LeanBatfishLib.Smt.Regexes

/-!
# The interfaces of the network with 4 regions

Routers by tier (`tierOf`): branch routers 0, distribution routers 1, hubs 2, gateways 3. A route for the
prefix comes from the WAN to a gateway and goes down, tier by tier. What a router holds:

* its AS path is the ASes of the routers above it, one per tier, then the WAN's path (`64500` and ASes
  below 4200000000);
* it carries `externalTag` and, below the gateways, `downTag`; neither `NO_EXPORT` nor `NO_ADVERTISE`.

The destination class, the AS-path classes and the services are facets, kept by every link.
-/

namespace Company.Policies.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The tier of router `i` of the network (its index: branch routers first, then distribution routers,
gateways and hubs). -/
def tierOf (i : Nat) : Nat := if i < 16 then 0 else if i < 28 then 1 else if i < 32 then 3 else 2

def gwAs : Re := .concat (.str "420010000") (Re.digits 0 3)
def hubAs : Re := .concat (.str "420000") (.concat (Re.digits 0 3) (.concat (.str "10") (Re.digits 0 1)))
def distAs : Re := .concat (.str "420000") (.concat (Re.digits 0 3) (.concat (.str "20") (Re.digits 0 2)))
/-- The WAN's part of a path. -/
def wanPath : Re := Re.path (.str "64500") (Re.lessThan 4200000000)

/-- The renderings of the AS paths a router of tier `k` holds. -/
def pathRe : Nat → Re
  | 3 => wanPath
  | 2 => .concat gwAs (.concat (.str " ") wanPath)
  | 1 => .concat hubAs (.concat (.str " ") (.concat gwAs (.concat (.str " ") wanPath)))
  | _ => .concat distAs (.concat (.str " ") (.concat hubAs (.concat (.str " ")
      (.concat gwAs (.concat (.str " ") wanPath)))))

/-- What a router of tier `k` holds. -/
def Itf : Nat → Route → Prop
  | 3, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ InRe (AsPath.render r.asPath) (pathRe 3).lang ∧
      (communitiesOf r).contains externalTag = true ∧ (communitiesOf r).contains downTag = false ∧
      (communitiesOf r).contains Bgp.noExport = false ∧ (communitiesOf r).contains Bgp.noAdvertise = false
  | k, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ InRe (AsPath.render r.asPath) (pathRe k).lang ∧
      (communitiesOf r).contains externalTag = true ∧ (communitiesOf r).contains downTag = true ∧
      (communitiesOf r).contains Bgp.noExport = false ∧ (communitiesOf r).contains Bgp.noAdvertise = false

/-- The regexes of the classes of AS paths (`classRegex`), parsed. -/
def classRe1 : Regex := re% "(^| )64500 (174|3257)( |$)"
def classRe2 : Regex := re% " [0-9][0-9][0-9][0-9][0-9][0-9]+$"
def classRe3 : Regex := re% " (2914 6939|6939 2914)( |$)"
def classRe4 : Regex := re% " 7018 [0-9]"

/-- In destination class `d`. -/
def InDestR (d : Nat) (r : Route) : Prop :=
  (destBlock d).containsPrefix r.network = true ∧ (destLengths d).1 ≤ r.network.len.val ∧
    r.network.len.val ≤ (destLengths d).2

/-- Facets: `d` (1-4) the destination class; `10 + t` in AS-path class `t`, `20 + t` not; `30 + s` for
service `s`, `40 + s` not. -/
def Facet : Nat → Route → Prop
  | 1, r => InDestR 1 r
  | 2, r => InDestR 2 r
  | 3, r => InDestR 3 r
  | 4, r => InDestR 4 r
  | 11, r => classRe1.find (AsPath.render r.asPath) = true
  | 12, r => classRe2.find (AsPath.render r.asPath) = true
  | 13, r => classRe3.find (AsPath.render r.asPath) = true
  | 14, r => classRe4.find (AsPath.render r.asPath) = true
  | 21, r => classRe1.find (AsPath.render r.asPath) = false
  | 22, r => classRe2.find (AsPath.render r.asPath) = false
  | 23, r => classRe3.find (AsPath.render r.asPath) = false
  | 24, r => classRe4.find (AsPath.render r.asPath) = false
  | 31, r => (communitiesOf r).contains (serviceTag 1) = true
  | 32, r => (communitiesOf r).contains (serviceTag 2) = true
  | 33, r => (communitiesOf r).contains (serviceTag 3) = true
  | 41, r => (communitiesOf r).contains (serviceTag 1) = false
  | 42, r => (communitiesOf r).contains (serviceTag 2) = false
  | 43, r => (communitiesOf r).contains (serviceTag 3) = false
  | _, _ => True
abbrev Case := Nat × Nat × Nat

def caseList : List Case :=
  (List.range 4).flatMap fun d => (List.range 4).flatMap fun t => (List.range 3).map fun s => (d + 1, t + 1, s + 1)

def facetsOf : Case → List Nat
  | (d, t, s) => [d, 10 + t] ++ ([1, 2, 3, 4].filter (· != t)).map (20 + ·) ++ [30 + s] ++
      ([1, 2, 3].filter (· != s)).map (40 + ·)

/-- An announcement of the WAN. -/
def Ann (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧
  InRe (AsPath.render r.asPath) wanPath.lang ∧
  (communitiesOf r).contains externalTag = false ∧
  (communitiesOf r).contains downTag = false ∧
  (communitiesOf r).contains Bgp.noExport = false ∧
  (communitiesOf r).contains Bgp.noAdvertise = false

def AnnIn (c : Case) (r : Route) : Prop := Ann r ∧ AllOf Facet (facetsOf c) r


/-! ## The links open to each case

For each link going down, the kinds of traffic it is closed to, read off its route maps: `(a, x, b, y)` is
attribute `a` equal to `x` and, unless `b = 3`, attribute `b` equal to `y` (attribute 0 the destination class,
1 the AS-path class, 2 the service). The solver checks every claim made from it. -/
def kindsTable : List (Nat × Nat × List (Nat × Nat × Nat × Nat)) := [
  (16, 0, [(1, 1, 3, 0), (0, 4, 2, 1)]),
  (17, 0, [(0, 2, 1, 3), (0, 3, 2, 2)]),
  (18, 0, [(0, 2, 2, 1), (1, 1, 2, 1)]),
  (16, 1, [(0, 3, 2, 1), (1, 2, 2, 3)]),
  (17, 1, [(2, 2, 3, 0), (0, 1, 2, 1)]),
  (18, 1, [(0, 4, 3, 0), (1, 3, 2, 1)]),
  (17, 2, [(1, 3, 3, 0), (1, 2, 2, 3)]),
  (18, 2, [(1, 1, 3, 0)]),
  (16, 3, [(1, 2, 2, 3), (1, 4, 2, 2)]),
  (17, 3, [(0, 1, 1, 1), (0, 4, 1, 3)]),
  (20, 4, [(0, 1, 2, 3), (0, 3, 2, 1)]),
  (21, 4, [(0, 2, 3, 0)]),
  (19, 5, [(2, 2, 3, 0), (1, 3, 2, 3)]),
  (20, 5, [(0, 3, 2, 3), (1, 4, 2, 2)]),
  (21, 5, [(0, 1, 1, 3), (1, 4, 2, 1)]),
  (19, 6, [(2, 2, 3, 0), (0, 2, 1, 3)]),
  (20, 6, [(1, 2, 3, 0), (0, 1, 1, 1)]),
  (21, 6, [(0, 4, 1, 1), (1, 3, 2, 2)]),
  (19, 7, [(2, 1, 3, 0), (0, 3, 1, 2)]),
  (20, 7, [(0, 1, 1, 1), (1, 3, 2, 3)]),
  (21, 7, [(2, 2, 3, 0)]),
  (22, 8, [(2, 2, 3, 0), (0, 1, 1, 1)]),
  (23, 8, [(0, 1, 1, 4), (0, 2, 1, 4)]),
  (24, 8, [(0, 1, 1, 1), (1, 2, 2, 2)]),
  (22, 9, [(0, 3, 1, 3), (1, 2, 2, 3)]),
  (23, 9, [(1, 2, 2, 3), (1, 4, 2, 2)]),
  (24, 9, [(1, 4, 3, 0)]),
  (23, 10, [(1, 1, 3, 0)]),
  (24, 10, [(0, 2, 1, 2), (0, 3, 1, 4)]),
  (22, 11, [(1, 2, 2, 2), (1, 2, 2, 3)]),
  (23, 11, [(2, 1, 3, 0), (1, 3, 2, 2)]),
  (25, 12, [(0, 2, 1, 4), (0, 4, 1, 4)]),
  (26, 12, [(1, 1, 2, 2), (1, 2, 2, 2)]),
  (27, 12, [(1, 1, 3, 0), (0, 3, 1, 2)]),
  (25, 13, [(1, 4, 2, 1), (1, 4, 2, 3)]),
  (27, 13, [(0, 3, 1, 2), (0, 4, 1, 1)]),
  (25, 14, [(0, 2, 2, 3), (0, 3, 2, 3)]),
  (26, 14, [(0, 4, 3, 0), (0, 3, 1, 1)]),
  (27, 14, [(0, 4, 2, 3), (1, 1, 2, 2)]),
  (25, 15, [(2, 1, 3, 0), (0, 2, 1, 2)]),
  (26, 15, [(0, 1, 2, 3), (1, 4, 2, 3)]),
  (32, 16, [(0, 3, 3, 0), (1, 3, 2, 1)]),
  (33, 16, [(0, 1, 2, 3), (0, 3, 2, 1)]),
  (35, 16, [(0, 4, 3, 0), (0, 1, 2, 3)]),
  (32, 17, [(0, 3, 1, 4), (1, 2, 2, 2)]),
  (33, 17, [(2, 2, 3, 0)]),
  (34, 17, [(0, 1, 2, 3), (0, 2, 2, 3)]),
  (32, 18, [(0, 4, 2, 1), (1, 4, 2, 2)]),
  (33, 18, [(0, 3, 2, 3), (1, 2, 2, 3)]),
  (34, 19, [(1, 3, 3, 0), (1, 1, 2, 1)]),
  (35, 19, [(0, 4, 1, 1), (1, 4, 2, 1)]),
  (36, 19, [(0, 1, 3, 0), (1, 2, 2, 2)]),
  (34, 20, [(0, 1, 2, 1), (0, 1, 2, 3)]),
  (35, 20, [(1, 2, 3, 0)]),
  (36, 20, [(1, 4, 3, 0), (0, 1, 2, 2)]),
  (34, 21, [(2, 3, 3, 0)]),
  (35, 21, [(0, 1, 2, 2), (0, 3, 2, 2)]),
  (36, 22, [(0, 3, 3, 0), (0, 4, 1, 3)]),
  (37, 22, [(0, 4, 3, 0), (1, 2, 2, 3)]),
  (38, 22, [(0, 2, 3, 0), (1, 1, 3, 0)]),
  (36, 23, [(1, 1, 2, 1), (1, 4, 2, 1)]),
  (37, 23, [(0, 2, 2, 2), (1, 4, 2, 3)]),
  (36, 24, [(2, 3, 3, 0)]),
  (37, 24, [(0, 3, 1, 2), (0, 4, 1, 1)]),
  (38, 24, [(0, 3, 1, 1), (1, 2, 2, 2)]),
  (32, 25, [(0, 1, 1, 4), (0, 3, 2, 3)]),
  (38, 25, [(0, 2, 1, 4), (1, 4, 2, 3)]),
  (39, 25, [(0, 1, 1, 1), (0, 4, 2, 2)]),
  (33, 26, [(1, 2, 2, 3), (1, 3, 2, 1)]),
  (38, 26, [(0, 3, 3, 0), (0, 2, 1, 1)]),
  (39, 26, [(0, 1, 3, 0), (0, 2, 2, 2)]),
  (32, 27, [(0, 3, 3, 0), (1, 2, 2, 2)]),
  (38, 27, [(2, 3, 3, 0)]),
  (39, 27, [(0, 2, 1, 2), (1, 1, 2, 2)]),
  (28, 32, [(1, 2, 3, 0), (0, 3, 2, 1)]),
  (29, 32, [(2, 3, 3, 0), (1, 4, 2, 1)]),
  (31, 32, [(2, 2, 3, 0)]),
  (28, 33, [(0, 4, 1, 4), (1, 1, 2, 3)]),
  (30, 33, [(1, 4, 3, 0), (0, 4, 2, 2)]),
  (31, 33, [(0, 3, 3, 0), (1, 1, 3, 0)]),
  (28, 34, [(0, 2, 1, 2), (0, 1, 2, 1)]),
  (29, 34, [(0, 3, 3, 0), (1, 2, 2, 3)]),
  (30, 34, [(1, 4, 3, 0)]),
  (28, 35, [(0, 1, 3, 0)]),
  (30, 35, [(0, 4, 2, 3), (1, 2, 2, 2)]),
  (31, 35, [(2, 1, 3, 0), (0, 4, 2, 3)]),
  (28, 36, [(2, 3, 3, 0), (0, 4, 1, 4)]),
  (29, 36, [(0, 2, 2, 2), (1, 3, 2, 1)]),
  (31, 36, [(2, 2, 3, 0)]),
  (29, 37, [(1, 1, 3, 0), (1, 3, 2, 2)]),
  (30, 37, [(2, 2, 3, 0), (1, 2, 2, 3)]),
  (31, 37, [(2, 3, 3, 0), (0, 2, 1, 2)]),
  (28, 38, [(0, 1, 3, 0)]),
  (29, 38, [(0, 2, 3, 0), (0, 4, 2, 1)]),
  (31, 38, [(1, 4, 3, 0), (0, 1, 2, 1)]),
  (29, 39, [(0, 1, 2, 1), (1, 1, 2, 1)]),
  (30, 39, [(1, 4, 3, 0), (1, 2, 2, 2)]),
  (31, 39, [(0, 3, 2, 3), (1, 1, 2, 2)])
  ]

def attrOf (c : Case) : Nat → Nat
  | 0 => c.1
  | 1 => c.2.1
  | _ => c.2.2

def kindHits (c : Case) (k : Nat × Nat × Nat × Nat) : Bool :=
  attrOf c k.1 == k.2.1 && (k.2.2.1 == 3 || attrOf c k.2.2.1 == k.2.2.2)

def kindsOf (u v : Nat) : Option (List (Nat × Nat × Nat × Nat)) :=
  (kindsTable.find? fun e => e.1 == u && e.2.1 == v).map (·.2.2)

/-- The link from `u` to `v` delivers every route of `u` in case `c`. -/
def deliversF (c : Case) (u v : Nat) : Bool :=
  match kindsOf u v with
  | some ks => ks.all fun k => !kindHits c k
  | none => false

/-- The facet that shows a route not to be of a kind, by its attribute `a` that differs. -/
def facetOf (c : Case) (a x : Nat) : Nat :=
  if a == 0 then c.1 else if a == 1 then 20 + x else 40 + x

def needOf (c : Case) (k : Nat × Nat × Nat × Nat) : Nat :=
  let (a, x, b, y) := k
  if b != 3 && attrOf c b != y then facetOf c b y
  else if a != 0 && attrOf c a != x then facetOf c a x
  else c.1

def needsF (c : Case) (u v : Nat) : List Nat :=
  ((kindsOf u v).getD []).map (needOf c) |>.eraseDups

def spec : ReachSpec Nat Case where
  snapshot := Company.Policies.K4.snapshot
  cases := caseList
  itf _ i := tierOf i
  I := Itf
  M := AnnIn
  delivers := deliversF
  roots i := tierOf i == 3
  silent u v := tierOf u < tierOf v
  J := Facet
  facets := facetsOf
  needs := needsF

def table : LinkTable (ReachLabel Nat Case) := spec.table Company.Policies.K4.network

end Company.Policies.K4.Trial
