import LeanBatfishLib.Smt.Reach
import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.spec.Spec
import experiments.fattree.runs.trial.Data

/-!
# Interfaces of the 4-region network for a prefix announced by the WAN

The routers hold, for the prefix, routes that came down from the gateways: by tier (`I`), a route
carries `externalTag`; below the gateways also `downTag`; neither `NO_EXPORT` nor `NO_ADVERTISE`; and its
AS path is the ASes of the routers above it, then `64500`, then ASes below 4200000000 (`pathRe`).
What the case `(d, t, s)` fixes (the class of destinations, of AS paths, the service) are facets (`J`),
which every link keeps on its own.
-/

namespace Company.Policies.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-! ## AS paths -/

/-- The ASes outside the network, on paths that the WAN announces. -/
def outsideRe : Re := Re.lessThan 4200000000

/-- AS numbers of the gateways, hubs and distribution routers. -/
def gwAsRe : Re := .concat (.str "4200100") (Re.anyDigits 3)
def hubAsRe : Re := .concat (.str "420000") (.concat (Re.digits 0 9) (.concat (.str "1") (Re.anyDigits 2)))
def distAsRe : Re := .concat (.str "420000") (.concat (Re.digits 0 9) (.concat (.str "2") (Re.anyDigits 2)))

/-- The renderings of the AS paths a router of tier `k` holds. -/
def pathRe : Nat → Re
  | 3 => Re.path (.str "64500") outsideRe
  | 2 => .concat gwAsRe (.concat (.str " ") (Re.path (.str "64500") outsideRe))
  | 1 => .concat hubAsRe (.concat (.str " ") (.concat gwAsRe (.concat (.str " ")
      (Re.path (.str "64500") outsideRe))))
  | _ => .concat distAsRe (.concat (.str " ") (.concat hubAsRe (.concat (.str " ")
      (.concat gwAsRe (.concat (.str " ") (Re.path (.str "64500") outsideRe))))))

/-- The regexes of the classes of AS paths (`classRegex`). -/
def reC1 : Regex := re% "(^| )64500 (174|3257)( |$)"
def reC2 : Regex := re% " [0-9][0-9][0-9][0-9][0-9][0-9]+$"
def reC3 : Regex := re% " (2914 6939|6939 2914)( |$)"
def reC4 : Regex := re% " 7018 [0-9]"

/-! ## Interfaces and facets -/

/-- What a router of tier `k` may hold for the prefix. -/
def I : Nat → Route → Prop
  | 3, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧
      r.communities.contains externalTag = true ∧ r.communities.contains downTag = false ∧
      r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
      InRe r.asPath.render (pathRe 3).lang
  | 2, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧
      r.communities.contains externalTag = true ∧ r.communities.contains downTag = true ∧
      r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
      InRe r.asPath.render (pathRe 2).lang
  | 1, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧
      r.communities.contains externalTag = true ∧ r.communities.contains downTag = true ∧
      r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
      InRe r.asPath.render (pathRe 1).lang
  | 0, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧
      r.communities.contains externalTag = true ∧ r.communities.contains downTag = true ∧
      r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
      InRe r.asPath.render (pathRe 0).lang
  | _, _ => False

/-- Facets: `d` (1 to 4), the prefix is in class `d` of destinations; `10 + t`, the AS path is of class
`t` only; `20 + s`, the route is for service `s` only. -/
def J : Nat → Route → Prop
  | 1, r => InDest 1 r.network
  | 2, r => InDest 2 r.network
  | 3, r => InDest 3 r.network
  | 4, r => InDest 4 r.network
  | 11, r => reC1.find r.asPath.render = true ∧ reC2.find r.asPath.render = false ∧
      reC3.find r.asPath.render = false ∧ reC4.find r.asPath.render = false
  | 12, r => reC1.find r.asPath.render = false ∧ reC2.find r.asPath.render = true ∧
      reC3.find r.asPath.render = false ∧ reC4.find r.asPath.render = false
  | 13, r => reC1.find r.asPath.render = false ∧ reC2.find r.asPath.render = false ∧
      reC3.find r.asPath.render = true ∧ reC4.find r.asPath.render = false
  | 14, r => reC1.find r.asPath.render = false ∧ reC2.find r.asPath.render = false ∧
      reC3.find r.asPath.render = false ∧ reC4.find r.asPath.render = true
  | 21, r => r.communities.contains (serviceTag 1) = true ∧
      r.communities.contains (serviceTag 2) = false ∧ r.communities.contains (serviceTag 3) = false
  | 22, r => r.communities.contains (serviceTag 1) = false ∧
      r.communities.contains (serviceTag 2) = true ∧ r.communities.contains (serviceTag 3) = false
  | 23, r => r.communities.contains (serviceTag 1) = false ∧
      r.communities.contains (serviceTag 2) = false ∧ r.communities.contains (serviceTag 3) = true
  | _, _ => True

/-- What an announcement of the prefix from the WAN satisfies. -/
def M (c : Nat × Nat × Nat) (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧
  r.communities.contains externalTag = false ∧ r.communities.contains downTag = false ∧
  r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
  InRe r.asPath.render (pathRe 3).lang ∧ J c.1 r ∧ J (10 + c.2.1) r ∧ J (20 + c.2.2) r

/-! ## The cases and the links -/

/-- The cases `(d, t, s)`, in the order of the bits of `masks`. -/
def cases : List (Nat × Nat × Nat) :=
  [1, 2, 3, 4].flatMap fun d => [1, 2, 3, 4].flatMap fun t => [1, 2, 3].map fun s => (d, t, s)

def caseIdx (c : Nat × Nat × Nat) : Nat := (c.1 - 1) * 12 + (c.2.1 - 1) * 3 + (c.2.2 - 1)

def tierOf (i : Nat) : Nat := tiers.getD i 9

def maskOf (u v : Nat) : Nat := ((masks.find? fun m => m.1 == u && m.2.1 == v).map (·.2.2)).getD 0

def bit (m i : Nat) : Bool := (m >>> i) % 2 == 1

def delivers (c : Nat × Nat × Nat) (u v : Nat) : Bool := bit (maskOf u v) (caseIdx c)

/-- The facets of a case. -/
def facets (c : Nat × Nat × Nat) : List Nat := [c.1, 10 + c.2.1, 20 + c.2.2]

/-- The link delivers in every case that agrees with `c` on the facets `qs`. -/
def deliversOn (c : Nat × Nat × Nat) (u v : Nat) (qs : List Nat) : Bool :=
  cases.all fun c' => !(qs.all fun q => (facets c').contains q) || delivers c' u v

/-- The fewest facets of the case on which the delivery of the link relies. -/
def needs (c : Nat × Nat × Nat) (u v : Nat) : List Nat :=
  let d := c.1
  let t := 10 + c.2.1
  let s := 20 + c.2.2
  ([[], [d], [t], [s], [d, t], [d, s], [t, s]].find? (deliversOn c u v)).getD [d, t, s]

def spec : ReachSpec Nat (Nat × Nat × Nat) where
  snapshot := snapshot
  cases := cases
  itf _ i := tierOf i
  I := I
  M := M
  delivers := delivers
  roots i := tierOf i == 3
  silent u v := decide (tierOf u < tierOf v)
  J := J
  facets := facets
  needs := needs

def table : LinkTable (ReachLabel Nat (Nat × Nat × Nat)) := spec.table network

end Company.Policies.K4.Trial
