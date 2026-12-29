import experiments.fattree.spec.regions.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib.Smt.Reach

/-!
# Interfaces for the external prefix (4 regions)

The routes a router may hold for the prefix, by its tier and the class `t` of the announcements:
the AS path is in class `t` and no other, it carries `65003:1` (and `65000:1` below the gateways,
not at them), neither `NO_EXPORT` nor `NO_ADVERTISE`, and its rendering is a run of ASes of the
tiers above, then the path the WAN announced (64500, then ASes outside the network).
-/

namespace Company.Regions.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-! ## Regexes of the classes -/

def R1 : Regex := re% "(^| )64500 (174|3257)( |$)"
def R2 : Regex := re% "(^| )64500( [0-9]+)?( [0-9]+)?$"
def R3 : Regex := re% " [0-9][0-9][0-9][0-9][0-9][0-9]+$"
def R4 : Regex := re% " (2914 6939|6939 2914)( |$)"
def R5 : Regex := re% " (6451[2-9]|645[2-9][0-9]|646[0-9][0-9]|647[0-5][0-9]|6476[0-7])$"
def R6 : Regex := re% " 7018 [0-9]"

/-- The rendering `s` is in class `t` and in no other. -/
def Cls (t : Nat) (s : String) : Prop :=
  R1.find s = (t == 1) ∧ R2.find s = (t == 2) ∧ R3.find s = (t == 3) ∧
  R4.find s = (t == 4) ∧ R5.find s = (t == 5) ∧ R6.find s = (t == 6)

/-! ## Communities -/

def cDown : Community := .standard 4259840001
def cExt : Community := .standard 4260036609
def cNoExport : Community := .standard 4294967041
def cNoAdv : Community := .standard 4294967042

/-! ## AS paths -/

/-- AS numbers outside the network, as decimal strings: no leading zero, and not ten digits starting
with 42 (the network's ASes are 4200000000 and more). Every number in `1 .. 4199999999` is one. -/
def extRe : Re :=
  .union (.concat (.range "1" "9") (.union (.str "") (Re.upToDigits 8)))
    (.union (.concat (.union (.range "1" "3") (.range "5" "9")) (Re.anyDigits 9))
      (.union (.concat (.str "4") (.concat (.union (.range "0" "1") (.range "3" "9")) (Re.anyDigits 8)))
        (.concat (.range "1" "9") (.concat (Re.anyDigits 10) (.star (.range "0" "9"))))))

/-- What the WAN announces: 64500, then ASes outside the network. -/
def wanRe : Re := Re.path (.str "64500") extRe
def gwRe : Re := .concat (.str "420010000") (.range "0" "3")
def hubRe : Re := .concat (.str "420000") (.concat (.range "0" "3") (.concat (.str "10") (.range "0" "1")))
def distRe : Re := .concat (.str "420000") (.concat (.range "0" "3") (.concat (.str "20") (.range "0" "2")))
/-- The ASes of the tiers above tier `k`. -/
def aboveRe : Nat → Re
  | 0 => .union gwRe (.union hubRe distRe)
  | 1 => .union gwRe hubRe
  | 2 => gwRe
  | _ => .none
def path0Re : Re := .concat (.star (.concat (aboveRe 0) (.str " "))) wanRe
def path1Re : Re := .concat (.star (.concat (aboveRe 1) (.str " "))) wanRe
def path2Re : Re := .concat (.star (.concat (aboveRe 2) (.str " "))) wanRe
def pathRe : Nat → Re
  | 0 => path0Re
  | 1 => path1Re
  | 2 => path2Re
  | _ => wanRe

/-! ## Interfaces -/

/-- An interface: a tier (0 branch, 1 distribution, 2 hub, 3 gateway). -/
abbrev Itf := Nat

/-- The tier of router `i`, by its index. -/
def tierOf (i : Nat) : Nat := if i < 16 then 0 else if i < 28 then 1 else if i < 32 then 3 else 2

/-- What a router of tier `k` may hold, but for the class of the path (the facets). -/
def I (k : Itf) (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧
  r.communities.contains cExt = true ∧ r.communities.contains cDown = (k != 3) ∧
  r.communities.contains cNoExport = false ∧ r.communities.contains cNoAdv = false ∧
  InRe r.asPath.render (pathRe k).lang

/-- Facet `2u + b`: the regex of class `u` finds a match in the path's rendering, or not (`b`). -/
def J : Nat → Route → Prop
  | 2, r => R1.find r.asPath.render = false
  | 3, r => R1.find r.asPath.render = true
  | 4, r => R2.find r.asPath.render = false
  | 5, r => R2.find r.asPath.render = true
  | 6, r => R3.find r.asPath.render = false
  | 7, r => R3.find r.asPath.render = true
  | 8, r => R4.find r.asPath.render = false
  | 9, r => R4.find r.asPath.render = true
  | 10, r => R5.find r.asPath.render = false
  | 11, r => R5.find r.asPath.render = true
  | 12, r => R6.find r.asPath.render = false
  | 13, r => R6.find r.asPath.render = true
  | _, _ => True

/-- The facets of class `t`: in class `t` and in no other. -/
def facetsOf (t : Nat) : List Nat :=
  [2 + (if t = 1 then 1 else 0), 4 + (if t = 2 then 1 else 0), 6 + (if t = 3 then 1 else 0),
   8 + (if t = 4 then 1 else 0), 10 + (if t = 5 then 1 else 0), 12 + (if t = 6 then 1 else 0)]

/-- The gateways' list of the network's own prefixes. -/
def ownList : RouteFilterList :=
  { name := "OWN",
    lines := #[
      { action := .permit, ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 },
        lengthRange := { lo := 8, hi := 32 } },
      { action := .permit, ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 },
        lengthRange := { lo := 12, hi := 32 } },
      { action := .permit, ipWildcard := { ip := { bits := 1681915904 }, wildcardMask := 4194303 },
        lengthRange := { lo := 10, hi := 32 } },
      { action := .permit, ipWildcard := { ip := { bits := 3323068416 }, wildcardMask := 131071 },
        lengthRange := { lo := 15, hi := 32 } }] }

def M (t : Nat) (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧ Cls t r.asPath.render ∧ InRe r.asPath.render wanRe.lang ∧
  r.communities.contains cDown = false ∧ r.communities.contains cExt = false ∧
  r.communities.contains cNoExport = false ∧ r.communities.contains cNoAdv = false ∧
  ownList.permits r.network = false

/-- The links that deliver, by class (computed by running the transfer on one path of each class). -/
def deliverList : Nat → List (Nat × Nat)
  | 1 => [(16, 0), (16, 2), (17, 0), (17, 1), (17, 2), (18, 3), (19, 6), (19, 7), (20, 4), (20, 6), (21, 4), (21, 5), (21, 6), (22, 8), (22, 9), (22, 10), (23, 8), (23, 9), (23, 11), (24, 9), (24, 10), (24, 11), (25, 13), (25, 14), (25, 15), (26, 14), (26, 15), (27, 12), (27, 13), (27, 14), (27, 15), (28, 32), (28, 33), (28, 35), (28, 36), (28, 37), (28, 39), (29, 33), (29, 34), (29, 38), (29, 39), (30, 34), (30, 36), (30, 37), (30, 38), (31, 32), (31, 33), (31, 34), (31, 35), (31, 36), (31, 38), (31, 39), (32, 16), (32, 17), (32, 18), (33, 16), (33, 27), (34, 20), (34, 21), (35, 19), (35, 20), (35, 21), (36, 22), (36, 23), (36, 24), (37, 21), (37, 22), (37, 23), (37, 24), (38, 22), (38, 25), (39, 24), (39, 25), (39, 26), (39, 27)]
  | 2 => [(16, 0), (16, 2), (17, 0), (17, 1), (17, 2), (18, 1), (18, 3), (19, 4), (19, 6), (19, 7), (20, 4), (20, 5), (20, 6), (21, 4), (21, 5), (21, 6), (22, 8), (22, 9), (22, 10), (22, 11), (23, 8), (23, 9), (23, 11), (24, 9), (24, 10), (24, 11), (25, 13), (25, 14), (25, 15), (26, 14), (26, 15), (27, 12), (27, 13), (27, 14), (27, 15), (28, 32), (28, 33), (28, 35), (28, 36), (28, 37), (28, 39), (29, 33), (29, 34), (29, 38), (29, 39), (30, 34), (30, 36), (30, 37), (30, 38), (31, 32), (31, 33), (31, 34), (31, 35), (31, 36), (31, 38), (31, 39), (32, 16), (32, 17), (32, 18), (32, 25), (33, 16), (33, 17), (33, 27), (34, 19), (34, 20), (34, 21), (35, 18), (35, 19), (35, 20), (35, 21), (36, 20), (36, 22), (36, 23), (36, 24), (37, 21), (37, 22), (37, 23), (37, 24), (38, 22), (38, 25), (38, 26), (39, 24), (39, 25), (39, 26), (39, 27)]
  | 3 => [(16, 0), (16, 2), (17, 0), (17, 1), (17, 2), (17, 3), (18, 0), (18, 1), (18, 3), (19, 4), (19, 5), (19, 7), (20, 4), (20, 5), (20, 6), (20, 7), (21, 4), (21, 5), (21, 6), (22, 8), (22, 9), (22, 11), (23, 8), (23, 9), (23, 10), (23, 11), (24, 9), (24, 11), (25, 13), (25, 14), (25, 15), (26, 12), (26, 13), (26, 14), (26, 15), (27, 12), (27, 13), (27, 15), (28, 33), (28, 35), (28, 36), (29, 33), (29, 34), (29, 37), (30, 32), (30, 34), (30, 35), (30, 36), (30, 38), (31, 32), (31, 33), (31, 34), (31, 38), (31, 39), (32, 16), (32, 17), (32, 18), (32, 25), (33, 16), (33, 17), (33, 18), (33, 27), (34, 19), (34, 20), (34, 21), (35, 16), (35, 18), (35, 19), (35, 20), (36, 19), (36, 20), (36, 22), (36, 23), (36, 24), (37, 22), (37, 23), (37, 24), (38, 22), (38, 26), (38, 27), (39, 24), (39, 25), (39, 26), (39, 27)]
  | 4 => [(16, 2), (17, 0), (17, 1), (17, 2), (17, 3), (18, 0), (18, 1), (18, 3), (19, 4), (19, 5), (19, 6), (19, 7), (20, 4), (20, 5), (20, 6), (20, 7), (21, 4), (21, 5), (21, 6), (22, 8), (22, 9), (22, 10), (22, 11), (23, 8), (23, 10), (24, 9), (24, 10), (24, 11), (25, 13), (25, 14), (25, 15), (26, 12), (26, 13), (26, 14), (26, 15), (27, 12), (27, 13), (27, 14), (28, 32), (28, 35), (28, 36), (28, 37), (28, 39), (29, 33), (29, 37), (29, 38), (29, 39), (30, 32), (30, 35), (30, 36), (30, 37), (30, 38), (31, 34), (31, 35), (31, 36), (31, 38), (32, 18), (32, 25), (33, 16), (33, 17), (33, 18), (33, 27), (34, 19), (34, 20), (34, 21), (35, 16), (35, 18), (35, 19), (35, 20), (35, 21), (36, 19), (36, 20), (36, 23), (36, 24), (37, 21), (37, 22), (37, 24), (38, 25), (38, 26), (38, 27), (39, 24), (39, 25), (39, 27)]
  | 5 => [(16, 0), (17, 1), (17, 2), (17, 3), (18, 0), (18, 1), (18, 3), (19, 4), (19, 5), (19, 6), (19, 7), (20, 5), (20, 7), (21, 4), (21, 6), (22, 9), (22, 10), (22, 11), (23, 8), (23, 9), (23, 10), (23, 11), (24, 10), (24, 11), (25, 15), (26, 12), (26, 13), (27, 14), (27, 15), (28, 32), (28, 33), (28, 35), (28, 36), (28, 37), (28, 39), (29, 34), (29, 37), (29, 38), (29, 39), (30, 32), (30, 34), (30, 35), (30, 36), (30, 37), (30, 38), (31, 32), (31, 33), (31, 35), (31, 36), (31, 38), (31, 39), (32, 16), (32, 17), (32, 18), (32, 25), (33, 17), (33, 18), (33, 27), (34, 19), (34, 21), (35, 16), (35, 18), (35, 19), (35, 21), (36, 19), (36, 20), (36, 22), (37, 21), (37, 23), (37, 24), (38, 22), (38, 25), (38, 26), (38, 27), (39, 26)]
  | _ => [(16, 0), (16, 2), (17, 0), (17, 3), (18, 0), (18, 1), (19, 4), (19, 5), (19, 6), (20, 4), (20, 5), (20, 6), (20, 7), (21, 5), (22, 8), (22, 10), (22, 11), (23, 9), (23, 10), (23, 11), (24, 9), (24, 10), (25, 13), (25, 14), (26, 12), (26, 13), (26, 14), (26, 15), (27, 12), (27, 13), (27, 14), (27, 15), (28, 32), (28, 33), (28, 37), (28, 39), (29, 33), (29, 34), (29, 37), (29, 38), (29, 39), (30, 32), (30, 34), (30, 35), (30, 37), (31, 32), (31, 33), (31, 34), (31, 35), (31, 36), (31, 39), (32, 16), (32, 17), (32, 25), (33, 16), (33, 17), (33, 18), (34, 19), (34, 20), (35, 16), (35, 18), (35, 20), (35, 21), (36, 19), (36, 20), (36, 22), (36, 23), (36, 24), (37, 21), (37, 22), (37, 23), (38, 22), (38, 25), (38, 26), (38, 27), (39, 24), (39, 25), (39, 26), (39, 27)]

def spec : ReachSpec Itf Nat where
  snapshot := snapshot
  cases := [1, 2, 3, 4, 5, 6]
  itf _ i := tierOf i
  I := I
  M := M
  delivers t u v := (deliverList t).contains (u, v)
  roots i := tierOf i == 3
  silent u v := tierOf u < tierOf v
  J := J
  facets := facetsOf
  needs t _ _ := facetsOf t

end Company.Regions.K4.Sol
