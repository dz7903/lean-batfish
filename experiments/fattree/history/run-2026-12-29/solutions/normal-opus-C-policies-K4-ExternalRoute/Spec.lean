import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib.Smt.Reach
import experiments.fattree.runs.trial.Table

/-!
# The interfaces of the network with 4 regions

A case is `(d, t, s)`: the class of destinations, the class of AS paths and the service. An interface
is `(k, d, t, s)` with `k` the tier of the router (0 branch, 1 distribution, 2 hub, 3 gateway). A route
in it is a BGP route for a prefix of class `d`, whose AS path is in class `t` only and has the shape of
the tier (the routers above it, then `64500`, then ASes outside the network), that carries the service
`s` only, `65003:1`, `65000:1` below the gateways, and neither `NO_EXPORT` nor `NO_ADVERTISE`.
-/

namespace Company.Policies.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- `(tier, d, t, s)`. -/
abbrev Itf := Nat × Nat × Nat × Nat
/-- `(d, t, s)`. -/
abbrev Case := Nat × Nat × Nat

/-- The tier of router `i`: branches are `0..15`, distribution routers `16..27`, gateways `28..31`,
hubs `32..39`. -/
def tierOf (i : Nat) : Nat := if i < 16 then 0 else if i < 28 then 1 else if i < 32 then 3 else 2

/-- The classes of AS paths, as regexes (`classRegex`). -/
def cls1 : Regex := re% "(^| )64500 (174|3257)( |$)"
def cls2 : Regex := re% " [0-9][0-9][0-9][0-9][0-9][0-9]+$"
def cls3 : Regex := re% " (2914 6939|6939 2914)( |$)"
def cls4 : Regex := re% " 7018 [0-9]"

/-- AS numbers outside the network. -/
def outRe : Re := Re.lessThan 4200000000
def gwRe : Re := .concat (.str "420010000") (Re.digits 0 9)
def hubRe : Re := .concat (.str "420000") (.concat (Re.digits 0 9) (.concat (.str "10") (Re.digits 0 9)))
def distRe : Re := .concat (.str "420000") (.concat (Re.digits 0 9) (.concat (.str "20") (Re.digits 0 9)))

/-- The AS paths of the routes of a tier. -/
def pathRe : Nat → Re
  | 3 => Re.path (.str "64500") outRe
  | 2 => Re.path gwRe outRe
  | 1 => Re.path hubRe (.union gwRe outRe)
  | _ => Re.path distRe (.union hubRe (.union gwRe outRe))

/-- The block and lengths of a class of destinations. -/
def InDestR (d : Nat) (r : Route) : Prop :=
  (destBlock d).containsPrefix r.network = true ∧ (destLengths d).1 ≤ r.network.len.val ∧
    r.network.len.val ≤ (destLengths d).2

/-- The AS path is of class `t` only. -/
def ClassR (t : Nat) (r : Route) : Prop :=
  Regex.find cls1 r.asPath.render = (t == 1) ∧ Regex.find cls2 r.asPath.render = (t == 2) ∧
  Regex.find cls3 r.asPath.render = (t == 3) ∧ Regex.find cls4 r.asPath.render = (t == 4)

/-- The route carries the community of service `s` only. -/
def ServiceR (s : Nat) (r : Route) : Prop :=
  r.communities.contains (serviceTag 1) = (s == 1) ∧ r.communities.contains (serviceTag 2) = (s == 2) ∧
  r.communities.contains (serviceTag 3) = (s == 3)

def I : Itf → Route → Prop
  | (k, d, t, s), r =>
    r.isBgpRoute = true ∧ r.nonRouting = false ∧ InDestR d r ∧ ClassR t r ∧ ServiceR s r ∧
    InRe r.asPath.render (pathRe k).lang ∧
    r.communities.contains externalTag = true ∧ r.communities.contains downTag = (k != 3) ∧
    r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false

/-- What an announcement of the prefix is known to satisfy. -/
def M : Case → Route → Prop
  | (d, t, s), r =>
    r.isBgpRoute = true ∧ r.nonRouting = false ∧ InDestR d r ∧ ClassR t r ∧ ServiceR s r ∧
    InRe r.asPath.render (pathRe 3).lang ∧
    r.communities.contains externalTag = false ∧ r.communities.contains downTag = false ∧
    r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false

def allCases : List Case :=
  (List.range 4).flatMap fun d => (List.range 4).flatMap fun t => (List.range 3).map fun s => (d+1, t+1, s+1)

def delivers (c : Case) (u v : Nat) : Bool := ((openTbl.lookup c).getD []).contains (u, v)

def specOf (cs : List Case) : ReachSpec Itf Case where
  snapshot := snapshot
  cases := cs
  itf c i := (tierOf i, c)
  I := I
  M := M
  delivers := delivers
  roots i := 28 ≤ i && i < 32

end Company.Policies.K4.Sol
