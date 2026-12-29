import experiments.fattree.spec.paths.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib

/-!
# Interfaces of the fat tree with 4 pods, for a prefix the WAN announces

One interface per tier and class `t` of AS paths: the route is a BGP route that carries
`externalTag` (and `downTag` below the cores), neither `NO_EXPORT` nor `NO_ADVERTISE`, whose AS
path renders as the fabric ASes of the tiers above, then `64500`, then ASes below `4200000000`,
and is in class `t` and no other (by the regexes of `classRegex`).
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

inductive Tier where
  | core | aggr | edge
  deriving DecidableEq, Repr, Hashable, Lean.ToExpr

structure Itf where
  tier : Tier
  t : Nat
  deriving DecidableEq, Repr, Hashable, Lean.ToExpr

/-- The class regexes of `classRegex`, parsed. -/
def cls1 : Regex := re% " 646[0-4][0-9]$"
def cls2 : Regex := re% " 647[0-9][0-9]$"
def cls3 : Regex := re% " (3356|1299)( |$)"
def cls4 : Regex := re% " 6461( |$)"
def cls5 : Regex := re% " 11537 "
def cls6 : Regex := re% " 65301 65302( |$)"
def cls7 : Regex := re% " 65200 [0-9]+$"
def cls8 : Regex := re% " 65400 65400( |$)"

/-- ASes outside the fabric. -/
def outsideRe : Re := Re.lessThan 4200000000
/-- What the WAN sends: 64500 then ASes outside the fabric. -/
def wanRe : Re := Re.path (.str "64500") outsideRe
/-- The AS of a core, 42001000xx. -/
def coreAsRe : Re := .concat (.str "4200100") (Re.anyDigits 3)
/-- The AS of an aggregation router, 4200ppp1xx. -/
def aggrAsRe : Re := .concat (.str "4200") (.concat (Re.anyDigits 3) (.concat (.str "1") (Re.anyDigits 2)))
def aggrPathRe : Re := .concat coreAsRe (.concat (.str " ") wanRe)
def edgePathRe : Re := .concat aggrAsRe (.concat (.str " ") aggrPathRe)

/-- Of the 8 classes, the rendered path `s` is in `t` only. -/
def ClassOnly (t : Nat) (s : String) : Prop :=
  cls1.find s = (t == 1) ∧ cls2.find s = (t == 2) ∧ cls3.find s = (t == 3) ∧
  cls4.find s = (t == 4) ∧ cls5.find s = (t == 5) ∧ cls6.find s = (t == 6) ∧
  cls7.find s = (t == 7) ∧ cls8.find s = (t == 8)

/-- `65003:1`, `65000:1`, `NO_EXPORT` and `NO_ADVERTISE` as literals, the form the residuals use. -/
def extC : Community := .standard 4260036609
def downC : Community := .standard 4259840001

def Itf.I : Itf → Route → Prop
  | ⟨.core, t⟩, r => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧
      a.communities.contains extC = true ∧
      a.communities.contains Bgp.noExport = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
      InRe a.asPath.render wanRe.lang ∧ ClassOnly t a.asPath.render
  | ⟨.aggr, t⟩, r => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧
      a.communities.contains extC = true ∧ a.communities.contains downC = true ∧
      a.communities.contains Bgp.noExport = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
      InRe a.asPath.render aggrPathRe.lang ∧ ClassOnly t a.asPath.render
  | ⟨.edge, t⟩, r => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧
      a.communities.contains extC = true ∧ a.communities.contains downC = true ∧
      a.communities.contains Bgp.noExport = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
      InRe a.asPath.render edgePathRe.lang ∧ ClassOnly t a.asPath.render

/-- The cores' list of the fabric's prefixes (`FABRIC`), written out. -/
def fabricList : RouteFilterList :=
  { name := "FABRIC",
    lines := #[
      { action := .permit, ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 },
        lengthRange := { lo := 8, hi := 32 } },
      { action := .permit, ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 },
        lengthRange := { lo := 12, hi := 32 } },
      { action := .permit, ipWildcard := { ip := { bits := 1681915904 }, wildcardMask := 4194303 },
        lengthRange := { lo := 10, hi := 32 } },
      { action := .permit, ipWildcard := { ip := { bits := 3323068416 }, wildcardMask := 131071 },
        lengthRange := { lo := 15, hi := 32 } }] }

/-- What the WAN announces of the prefix in class `t`. -/
def M (t : Nat) (r : Route) : Prop :=
  fabricList.permits r.network = false ∧ r.generated = false ∧ r.nonRouting = false ∧
  ∃ a, r.bgp = some a ∧
    a.communities.contains downC = false ∧ a.communities.contains extC = false ∧
    a.communities.contains Bgp.noExport = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
    InRe a.asPath.render wanRe.lang ∧ ClassOnly t a.asPath.render

def tierOf (i : Nat) : Tier :=
  let h := (configAt snapshot i).hostname
  if h.startsWith "core" then .core else if h.startsWith "aggr" then .aggr else .edge

/-- The links (sender, receiver) that deliver in class `t`: the downward links open to `t`. -/
def deliverList : Nat → List (Nat × Nat)
  | 1 => [(8, 0), (10, 1), (11, 1), (9, 2), (8, 2), (10, 3), (11, 3), (8, 4), (9, 4), (11, 5), (10, 5), (9, 6), (8, 6), (11, 7), (10, 7), (0, 12), (1, 12), (1, 13), (0, 13), (3, 14), (2, 14), (3, 15), (2, 15), (4, 16), (5, 16), (5, 17), (7, 18), (7, 19), (6, 19)]
  | 2 => [(9, 0), (8, 0), (10, 1), (9, 2), (8, 2), (11, 3), (8, 4), (11, 5), (9, 6), (8, 6), (11, 7), (10, 7), (1, 12), (1, 13), (0, 13), (2, 14), (3, 15), (2, 15), (4, 16), (5, 16), (4, 17), (5, 17), (7, 18), (6, 18), (7, 19), (6, 19)]
  | 3 => [(9, 0), (8, 0), (10, 1), (11, 1), (9, 2), (8, 2), (10, 3), (11, 3), (8, 4), (9, 4), (11, 5), (10, 5), (9, 6), (11, 7), (0, 12), (1, 12), (1, 13), (0, 13), (3, 14), (2, 14), (3, 15), (2, 15), (4, 16), (4, 17), (5, 17), (7, 18), (6, 18), (7, 19), (6, 19)]
  | 4 => [(9, 0), (10, 1), (11, 1), (9, 2), (8, 2), (10, 3), (11, 3), (8, 4), (9, 4), (10, 5), (9, 6), (8, 6), (11, 7), (10, 7), (0, 12), (1, 13), (3, 14), (2, 14), (2, 15), (4, 16), (5, 16), (4, 17), (5, 17), (7, 18), (6, 18), (7, 19), (6, 19)]
  | 5 => [(9, 0), (8, 0), (10, 1), (11, 1), (9, 2), (8, 2), (10, 3), (11, 3), (9, 4), (11, 5), (10, 5), (9, 6), (8, 6), (11, 7), (10, 7), (0, 12), (1, 12), (1, 13), (0, 13), (3, 14), (2, 14), (3, 15), (5, 16), (4, 17), (5, 17), (7, 18), (6, 18), (7, 19), (6, 19)]
  | 6 => [(9, 0), (8, 0), (10, 1), (11, 1), (9, 2), (8, 2), (10, 3), (11, 3), (8, 4), (9, 4), (11, 5), (10, 5), (9, 6), (8, 6), (11, 7), (10, 7), (0, 12), (1, 12), (1, 13), (0, 13), (3, 14), (2, 14), (3, 15), (2, 15), (4, 16), (5, 16), (4, 17), (5, 17), (6, 18), (7, 19)]
  | 7 => [(9, 0), (8, 0), (10, 1), (11, 1), (9, 2), (10, 3), (11, 3), (8, 4), (9, 4), (11, 5), (10, 5), (9, 6), (8, 6), (10, 7), (0, 12), (1, 12), (0, 13), (3, 14), (3, 15), (2, 15), (4, 16), (5, 16), (4, 17), (5, 17), (7, 18), (6, 18), (6, 19)]
  | _ => [(9, 0), (8, 0), (11, 1), (8, 2), (10, 3), (8, 4), (9, 4), (11, 5), (10, 5), (8, 6), (11, 7), (10, 7), (0, 12), (1, 12), (1, 13), (0, 13), (3, 14), (2, 14), (3, 15), (2, 15), (4, 16), (5, 16), (4, 17), (7, 18), (6, 18), (7, 19), (6, 19)]

def spec : ReachSpec Itf Nat where
  snapshot := snapshot
  cases := [1, 2, 3, 4, 5, 6, 7, 8]
  itf t i := ⟨tierOf i, t⟩
  I := Itf.I
  M := M
  delivers t u v := (deliverList t).contains (u, v)
  roots i := tierOf i == .core

def table : LinkTable (ReachLabel Itf Nat) := spec.table network

/-- The class of the AS paths a link condition is about. -/
def caseOf (l : LinkSpec (ReachLabel Itf Nat)) : Nat :=
  match l.label with
  | .link _ d _ => d.t
  | .input c _ _ => c

/-- The conditions of class `j`, a part of the solver's work. -/
def part (j : Nat) : LinkTable (ReachLabel Itf Nat) := table.part fun l => caseOf l % 9 == j

def part0 := part 0
def part1 := part 1
def part2 := part 2
def part3 := part 3
def part4 := part 4
def part5 := part 5
def part6 := part 6
def part7 := part 7
def part8 := part 8

end FatTree.Paths.K4.Trial
