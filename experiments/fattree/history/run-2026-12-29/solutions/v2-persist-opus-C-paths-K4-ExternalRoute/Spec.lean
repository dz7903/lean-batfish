import experiments.fattree.spec.paths.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib.Smt.Reach

/-!
# The interfaces of the fat tree with 4 pods, for a prefix the WAN announces

For the class `t` of the announced AS paths (the case), router `i` has the interface `(tierOf i, t)`:

* a core (tier 2) holds what it imported from the WAN: an AS path `64500 ...` of ASes outside the
  fabric, in class `t` only, tagged `65003:1` and not `65000:1`;
* an aggregation router (tier 1): the path of a core then ASes outside the fabric, tagged both;
* an edge router (tier 0): the path of an aggregation router, then of cores and outside ASes.
-/

namespace FatTree.Paths.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-! ## Classes of AS paths, as literal regexes -/

def cls1 : Regex := re% " 646[0-4][0-9]$"
def cls2 : Regex := re% " 647[0-9][0-9]$"
def cls3 : Regex := re% " (3356|1299)( |$)"
def cls4 : Regex := re% " 6461( |$)"
def cls5 : Regex := re% " 11537 "
def cls6 : Regex := re% " 65301 65302( |$)"
def cls7 : Regex := re% " 65200 [0-9]+$"
def cls8 : Regex := re% " 65400 65400( |$)"

/-- The rendering `s` is in class `t` and in no other. -/
def Only (t : Nat) (s : String) : Prop :=
  Regex.find cls1 s = decide (t = 1) ∧ Regex.find cls2 s = decide (t = 2) ∧
  Regex.find cls3 s = decide (t = 3) ∧ Regex.find cls4 s = decide (t = 4) ∧
  Regex.find cls5 s = decide (t = 5) ∧ Regex.find cls6 s = decide (t = 6) ∧
  Regex.find cls7 s = decide (t = 7) ∧ Regex.find cls8 s = decide (t = 8)

/-! ## Shapes of AS paths -/

/-- The ASes outside the fabric. -/
def wanAs : Re := Re.lessThan 4200000000
def coreAs : Re :=
  .union (.str "4200100000") (.union (.str "4200100001") (.union (.str "4200100002") (.str "4200100003")))
def aggrAs : Re :=
  .union (.str "4200000100") (.union (.str "4200000101") (.union (.str "4200001100")
    (.union (.str "4200001101") (.union (.str "4200002100") (.union (.str "4200002101")
    (.union (.str "4200003100") (.str "4200003101")))))))
def corePath : Re := Re.path (.str "64500") wanAs
def aggrPath : Re := Re.path coreAs wanAs
def edgePath : Re := Re.path aggrAs (.union coreAs wanAs)

/-! ## Interfaces -/

/-- The tier of router `i`: the aggregation routers are 0 to 7, the cores 8 to 11, the edge routers
12 to 19. -/
def tierOf (i : Nat) : Nat := if i < 8 then 1 else if i < 12 then 2 else 0

/-- The marks every route for the prefix carries. -/
def Marks (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧
  r.communities.contains FatTree.externalTag = true ∧
  r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false

def Shape : Nat → Route → Prop
  | 2, r => r.communities.contains FatTree.downTag = false ∧ InRe r.asPath.render corePath.lang
  | 1, r => r.communities.contains FatTree.downTag = true ∧ InRe r.asPath.render aggrPath.lang
  | _, r => r.communities.contains FatTree.downTag = true ∧ InRe r.asPath.render edgePath.lang

/-- The interface `(tier, t)`. -/
def I (it : Nat × Nat) (r : Route) : Prop := Marks r ∧ Only it.2 r.asPath.render ∧ Shape it.1 r

def blk1 : Prefix := { addr := ⟨167772160⟩, len := 8 }
def blk2 : Prefix := { addr := ⟨2886729728⟩, len := 12 }
def blk3 : Prefix := { addr := ⟨1681915904⟩, len := 10 }
def blk4 : Prefix := { addr := ⟨3323068416⟩, len := 15 }

/-- What an announcement of the prefix from the WAN satisfies. The bounds on the length of the
prefix, which always hold, tell `link_classes` that the prefix is tested (`testsPrefix`), so that it writes the
tests in bits for the solver. -/
def M (t : Nat) (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧
  InRe r.asPath.render corePath.lang ∧ Only t r.asPath.render ∧
  r.communities.contains FatTree.downTag = false ∧ r.communities.contains FatTree.externalTag = false ∧
  r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
  blk1.containsPrefix r.network = false ∧ blk2.containsPrefix r.network = false ∧
  blk3.containsPrefix r.network = false ∧ blk4.containsPrefix r.network = false ∧
  r.network.len.val ≤ 32 ∧ r.network.len.val < 33

/-- The links (class, sender, receiver) that refuse the class: found by sending one route of each
class down the fat tree. The solver checks that the others deliver. -/
def closed : List (Nat × Nat × Nat) :=
  [(1, 9, 0), (1, 4, 17), (1, 6, 18), (2, 11, 1), (2, 10, 3), (2, 9, 4), (2, 10, 5), (2, 0, 12), (2, 3, 14),
   (3, 8, 6), (3, 10, 7), (3, 5, 16), (4, 8, 0), (4, 11, 5), (4, 1, 12), (4, 0, 13), (4, 3, 15), (5, 8, 4),
   (5, 2, 15), (5, 4, 16), (6, 7, 18), (6, 6, 19), (7, 8, 2), (7, 11, 7), (7, 1, 13), (7, 2, 14), (7, 7, 19),
   (8, 10, 1), (8, 9, 2), (8, 11, 3), (8, 9, 6), (8, 5, 17)]

def spec : ReachSpec (Nat × Nat) Nat where
  snapshot := snapshot
  cases := [1, 2, 3, 4, 5, 6, 7, 8]
  itf t i := (tierOf i, t)
  I := I
  M := M
  delivers t u v := !(closed.contains (t, u, v))
  roots i := 8 ≤ i && i < 12
  silent u v := tierOf u < tierOf v

def table : LinkTable (ReachLabel (Nat × Nat) Nat) := spec.table network

end FatTree.Paths.K4.Sol
