import LeanBatfishLib
import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures

/-!
# Roles, interfaces and link tables for the fat tree with 20 pods, policy `irregular`

The destination is `edge0_0`'s server subnet. Routers have roles:

* 0: `edge0_0`, the origin;
* 1: the other edge routers of pod 0;
* 2: the aggregation routers of pod 0;
* 3: the cores;
* 4: the aggregation routers of the other pods;
* 5: the edge routers of the other pods.

The interface of a role (`Iface`) says what AS paths (by their rendering, with regexes without
repetitions) and which communities the routes for the destination have there.
-/

namespace FatTree.Irregular.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The pod of a router, by its hostname (`edge<p>_<x>`, `aggr<p>_<i>`). -/
def podOfHost (h : String) : Nat := ((h.drop 4).takeWhile (· ≠ '_')).toNat!

/-- The role of a router, by its hostname. The edge routers of pod `p ≠ 0` have role `10 + p`. -/
def roleOfHost (h : String) : Nat :=
  if h == "edge0_0" then 0
  else if h.startsWith "edge0_" then 1
  else if h.startsWith "aggr0_" then 2
  else if h.startsWith "core" then 3
  else if h.startsWith "aggr" then 4
  else 10 + podOfHost h

/-- The role of router `i`. -/
def role (i : Nat) : Nat :=
  match network.routers[i]? with
  | some r => roleOfHost r.config.hostname
  | none => 0

/-- The roles. -/
def roles : List Nat := [0, 1, 2, 3, 4] ++ (List.range 19).map (· + 11)

/-- The ASes of the routers of a role. -/
def asesOf (k : Nat) : List Nat :=
  (List.range network.size).filterMap fun i =>
    if role i == k then (network.routers[i]!.bgpLinks[0]?).map (·.session.localAs) else none


/-- The ASes of the aggregation routers of pod `p`. -/
def asesOfPod (p : Nat) : List Nat :=
  (List.range network.size).filterMap fun i =>
    if (network.routers[i]!.config.hostname.startsWith s!"aggr{p}_") then
      (network.routers[i]!.bgpLinks[0]?).map (·.session.localAs)
    else none

/-! ## Regexes -/

/-- The words of a list of ASes. -/
def words (l : List Nat) : Regex := trieRegex (l.map fun a => (toString a).toList)

def sp : Regex := .chars (CharClass.single ' ')

/-- `w` followed by a space, one to `n` times. -/
def upTo (w : Regex) : Nat → Regex
  | 0 => .empty
  | 1 => .seq w sp
  | n + 1 => .alt (.seq w sp) (.seq w (.seq sp (upTo w n)))

def anchored (r : Regex) : Regex := .seq .start (.seq r .finish)

def wE0 : Regex := words [4200000200]
def wA0 : Regex := words (asesOf 2)
def wC : Regex := words (asesOf 3)
def wAP (p : Nat) : Regex := words (asesOfPod p)

/-- Paths at the other edge routers of pod 0: pod-0 aggregation ASes, then `edge0_0`. -/
def re1 : Regex := anchored (.seq (upTo wA0 4) wE0)
/-- Paths at the aggregation routers of pod 0: `edge0_0`. -/
def re2 : Regex := anchored wE0
/-- Paths at the cores. -/
def re3 : Regex := anchored (.seq (upTo wA0 4) wE0)
/-- Paths at the aggregation routers of the other pods. -/
def re4 : Regex := anchored (.seq (.seq wC sp) (.seq (upTo wA0 4) wE0))
/-- Paths at the edge routers of pod `p ≠ 0`. -/
def re5 (p : Nat) : Regex :=
  anchored (.seq (upTo (wAP p) 3) (.seq (.seq wC sp) (.seq (upTo wA0 4) wE0)))

/-- The community of routes that went down a link. -/
def down : Community := .standard 4259840001

/-! ## Interfaces -/

/-- The BGP route `edge0_0` originates for its server subnet. -/
def Orig (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = true ∧ ∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧
    a.communities.contains down = false ∧ a.receivedFrom = .self ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- What the routes for the destination of a router of role `k` are. -/
def Iface (k : Nat) (r : Route) : Prop :=
  match k with
  | 0 => (r.generated = false ∧ r.bgp = none ∧ r.protocol = .connected) ∨ Orig r
  | 1 => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧
      Regex.find re1 a.asPath.render = true
  | 2 => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧
      Regex.find re2 a.asPath.render = true ∧ a.communities.contains down = false ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false
  | 3 => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧
      Regex.find re3 a.asPath.render = true ∧ a.communities.contains down = false ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false
  | 4 => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧
      Regex.find re4 a.asPath.render = true ∧ a.communities.contains down = true ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false
  | k => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧
      Regex.find (re5 (k - 10)) a.asPath.render = true ∧ a.communities.contains down = true

/-- What a link's sender holds and what its receiver gets, by role: the interface of the role,
except for `edge0_0`, whose BGP routes (0) and main-RIB routes (6) are told apart. -/
def Src (k : Nat) (r : Route) : Prop :=
  match k with
  | 0 => Orig r
  | 6 => r.generated = false ∧ r.bgp = none ∧ r.protocol = .connected
  | k => Iface k r

/-! ## The links -/

/-- The BGP links of the network: the session of router `i` with each neighbor, labeled by the
roles of the sender and the receiver; and for `edge0_0`'s sessions, also the export of its
main-RIB routes. -/
def linkSpecs : List (LinkSpec (Nat × Nat)) :=
  (List.range network.size).flatMap fun i =>
    (network.routers[i]!.bgpLinks.toList).flatMap fun l =>
      let s : LinkSpec (Nat × Nat) :=
        { sender := l.sender, receiver := i, session := l.session, label := (role l.sender, role i) }
      if role l.sender == 0 then [s, { s with main := true, label := (6, role i) }] else [s]

/-- The configuration of router `u`. -/
def cfgOf (u : Nat) : Configuration := (network.routers[u]?.map (·.config)).getD default

/-- The table of the invariant: a route of the sender's interface becomes, if anything, a
route of the receiver's. -/
def keepTable : LinkTable (Nat × Nat) where
  net := some dst
  cfg := cfgOf
  links := linkSpecs
  Pre lbl r := Src lbl.1 r
  Post lbl _ o := ∀ z, o = some z → Src lbl.2 z
  Err _ _ := True

/-- The links of the CB-graph's edges: from `edge0_0` up to the aggregation routers of its pod,
from these up to the cores and down to the other edge routers of the pod, from the cores down to
the aggregation routers of the other pods, and from these down to their edge routers. -/
def chainLabel (lbl : Nat × Nat) : Bool :=
  lbl == (0, 2) || lbl == (2, 3) || lbl == (2, 1) || lbl == (3, 4) || (lbl.1 == 4 && 11 ≤ lbl.2)

/-- The table of the CB-graph's edges: a route of the sender's interface gets through, with the
sender's address as next hop, and nothing fails. -/
def deliverTable : LinkTable (Nat × Nat) where
  net := some dst
  cfg := cfgOf
  links := linkSpecs.filter fun l => !l.main && chainLabel l.label
  Pre lbl r := Src lbl.1 r
  Post _ ip o := o.isSome = true ∧ ∀ z, o = some z → z.nextHop = .ip ip
  Err _ _ := False

end FatTree.Irregular.K20.Trial
