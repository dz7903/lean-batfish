import experiments.fattree.spec.paths.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib.Smt.Reach

/-!
# Interfaces of the fat tree with 4 pods, for a prefix announced by the WAN

Routers 0–7 are the aggregation routers, 8–11 the cores, 12–19 the edge routers
(`hostOf`, checked in `Solution`). A route for the prefix comes from the WAN at a core, which tags
it `65003:1`, goes down to an aggregation router, tagged `65000:1`, then down to an edge router,
and never goes up again (`silent`).

An interface is a tier (0 edge, 1 aggregation, 2 core). It says which marks the route carries, which
ASes of the fabric are not on its AS path (so that the next routers down do not refuse it as a loop),
and that the path starts with the WAN's AS or an AS of the fabric (`firstTok`).

The class of the AS path is kept by every link on its own: the class regexes all start with a space
followed by an AS that is never the first of the path, and the fabric only prepends its own ASes. So
the class is stated as facets, one per regex and answer (`ClassFacet`). A link's delivery relies on
the facets that say the route is in none of the classes the link is closed to (`needs`).
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-! ## The classes, as literal regexes -/

def re1 : Regex := re% " 646[0-4][0-9]$"
def re2 : Regex := re% " 647[0-9][0-9]$"
def re3 : Regex := re% " (3356|1299)( |$)"
def re4 : Regex := re% " 6461( |$)"
def re5 : Regex := re% " 11537 "
def re6 : Regex := re% " 65301 65302( |$)"
def re7 : Regex := re% " 65200 [0-9]+$"
def re8 : Regex := re% " 65400 65400( |$)"

/-- The rendering `s` of an AS path is in class `t` and in no other. -/
def ClassOk (t : Nat) (s : String) : Prop :=
  re1.find s = (t == 1) ∧ re2.find s = (t == 2) ∧ re3.find s = (t == 3) ∧ re4.find s = (t == 4) ∧
  re5.find s = (t == 5) ∧ re6.find s = (t == 6) ∧ re7.find s = (t == 7) ∧ re8.find s = (t == 8)

/-- Facet `q`: the regex of class `q / 2` finds a match in the rendering `s` iff `q` is odd. -/
def ClassFacet (q : Nat) (s : String) : Prop :=
  (if q / 2 = 1 then re1.find s else if q / 2 = 2 then re2.find s else if q / 2 = 3 then re3.find s
   else if q / 2 = 4 then re4.find s else if q / 2 = 5 then re5.find s else if q / 2 = 6 then re6.find s
   else if q / 2 = 7 then re7.find s else re8.find s) = (q % 2 == 1)

/-- The facets of class `t`: in class `t`, in no other. -/
def classFacets (t : Nat) : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8].map fun u => 2 * u + if u = t then 1 else 0

/-! ## AS paths -/

/-- The path starts with the WAN's AS or an AS of the fabric. -/
def firstTok : Regex := re% "^(64500|42[0-9][0-9][0-9][0-9][0-9][0-9][0-9][0-9])( |$)"

/-- The path has no AS sets: none of the characters of their rendering, which some route maps read as
delimiters. -/
def setMark : Regex := re% "[{},()\\[\\]]"

/-- The rendering is well formed: ASes separated by single spaces. -/
def wellFormed : Regex := re% "^[0-9]+( [0-9]+)*$"

/-- The cores' `FABRIC-AS` list: an AS of the fabric. -/
def fabricAs : Regex :=
  re% "(,|\\{|\\}|^|$| )42[0-9][0-9][0-9][0-9][0-9][0-9][0-9][0-9](,|\\{|\\}|^|$| )"

/-- None of the ASes `l` is on the path `p`. -/
def NoneOf (p : AsPath) : List Nat → Prop
  | [] => True
  | a :: l => Bgp.AsPath.containsAs p a = false ∧ NoneOf p l

def coreAses : List Nat := [4200100000, 4200100001, 4200100002, 4200100003]
def aggrAses : List Nat := [4200000100, 4200000101, 4200001100, 4200001101, 4200002100, 4200002101,
  4200003100, 4200003101]
def edgeAses : List Nat := [4200000200, 4200000201, 4200001200, 4200001201, 4200002200, 4200002201,
  4200003200, 4200003201]

/-! ## Communities -/

def downC : Community := .standard 4259840001
def extC : Community := .standard 4260036609

/-! ## Interfaces -/

/-- The interface of a router of tier `tier` (0 edge, 1 aggregation, 2 core). -/
def TierItf (tier : Nat) (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧
  r.communities.contains extC = true ∧
  r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
  firstTok.find r.asPath.render = true ∧ setMark.find r.asPath.render = false ∧ wellFormed.find r.asPath.render = true ∧
  (if tier = 2 then NoneOf r.asPath aggrAses ∧ NoneOf r.asPath edgeAses
   else if tier = 1 then r.communities.contains downC = true ∧ NoneOf r.asPath edgeAses
   else r.communities.contains downC = true)

/-- The fabric's prefix list (the cores' `FABRIC`). -/
def fabricList : RouteFilterList :=
  { name := "FABRIC",
    lines := #[{ action := .permit, ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 },
                 lengthRange := { lo := 8, hi := 32 } },
               { action := .permit, ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 },
                 lengthRange := { lo := 12, hi := 32 } },
               { action := .permit, ipWildcard := { ip := { bits := 1681915904 }, wildcardMask := 4194303 },
                 lengthRange := { lo := 10, hi := 32 } },
               { action := .permit, ipWildcard := { ip := { bits := 3323068416 }, wildcardMask := 131071 },
                 lengthRange := { lo := 15, hi := 32 } }] }

/-- What an announcement of the prefix from the WAN satisfies, for class `t`. -/
def Ann (t : Nat) (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧ r.protocol = .bgp ∧
  fabricList.permits r.network = false ∧
  r.communities.contains downC = false ∧ r.communities.contains extC = false ∧
  r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
  ClassOk t r.asPath.render ∧ firstTok.find r.asPath.render = true ∧
  setMark.find r.asPath.render = false ∧ wellFormed.find r.asPath.render = true ∧
  fabricAs.find r.asPath.render = false ∧
  NoneOf r.asPath coreAses ∧ NoneOf r.asPath aggrAses ∧ NoneOf r.asPath edgeAses

/-- The tier of router `u`. -/
def tierOf (u : Nat) : Nat := if u < 8 then 1 else if u < 12 then 2 else 0

/-- The classes each down link is closed to: core to aggregation router, aggregation router to edge
router, read from the route maps (the solver checks the links that are not). -/
def closed : Nat → Nat → List Nat
  -- cores to aggregation routers
  | 8, 0 => [4] | 9, 0 => [1] | 10, 1 => [8] | 11, 1 => [2]
  | 8, 2 => [7] | 9, 2 => [8] | 10, 3 => [2] | 11, 3 => [8]
  | 8, 4 => [5] | 9, 4 => [2] | 10, 5 => [2] | 11, 5 => [4]
  | 8, 6 => [3] | 9, 6 => [8] | 10, 7 => [3] | 11, 7 => [7]
  -- aggregation routers to edge routers
  | 0, 12 => [2] | 0, 13 => [4] | 1, 12 => [4] | 1, 13 => [7]
  | 2, 14 => [7] | 2, 15 => [5] | 3, 14 => [2] | 3, 15 => [4]
  | 4, 16 => [5] | 4, 17 => [1] | 5, 16 => [3] | 5, 17 => [8]
  | 6, 18 => [1] | 6, 19 => [6] | 7, 18 => [6] | 7, 19 => [7]
  | _, _ => []

/-- Links that go up: nothing of the interfaces goes up, as it all carries `65000:1` by then. -/
def up (u v : Nat) : Bool := tierOf u < tierOf v

def fspec : ReachSpec Nat Nat where
  snapshot := snapshot
  cases := [1, 2, 3, 4, 5, 6, 7, 8]
  itf _ u := tierOf u
  I := TierItf
  M := Ann
  delivers t u v := tierOf v < tierOf u && !(closed u v).contains t
  roots u := tierOf u == 2
  silent := up
  J q r := ClassFacet q r.asPath.render
  facets := classFacets
  needs _ u v := (closed u v).map (2 * ·)

def ftable : LinkTable (ReachLabel Nat Nat) := fspec.table network

/-- The number of a link, to cut the table into parts. -/
def linkNum (l : LinkSpec (ReachLabel Nat Nat)) : Nat :=
  l.sender + (match l.label with
    | .link _ _ needs d => 3 * needs.length + (if d then 7 else 0)
    | .facet _ q => q
    | .silent _ => 0
    | .input c _ _ _ => c)

/-- A part of the table: the links whose number is `j` modulo `n`. -/
def ftablePart (n j : Nat) : LinkTable (ReachLabel Nat Nat) :=
  ftable.part fun l => linkNum l % n == j

end FatTree.Paths.K4.Trial
