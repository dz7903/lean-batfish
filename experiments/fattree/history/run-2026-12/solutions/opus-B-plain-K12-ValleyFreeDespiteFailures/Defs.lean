import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Semantics

/-!
# Definitions and computed facts about the 12-pod fat tree under `plain`
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

attribute [local irreducible] FatTree.Plain.K12.network FatTree.Plain.K12.snapshot

/-! ## Locations -/

/-- Where a router sits: `O` is `edge0_0`; `E0`, `A0` are the other edge and the aggregation
routers of pod 0; `C` the cores; `A1`, `E1` the aggregation and edge routers of other pods. -/
inductive Loc | O | E0 | A0 | C | A1 | E1
  deriving DecidableEq, Repr

namespace Loc

def all : List Loc := [O, E0, A0, C, A1, E1]

theorem mem_all (l : Loc) : l ∈ all := by cases l <;> simp [all]

def depth : Loc → Nat
  | O => 0 | A0 => 1 | E0 => 2 | C => 2 | A1 => 3 | E1 => 4

def tier : Loc → Nat
  | O => 0 | E0 => 0 | E1 => 0 | A0 => 1 | A1 => 1 | C => 2

def adj : Loc → Loc → Bool
  | O, A0 | A0, O | A0, E0 | E0, A0 | A0, C | C, A0 | C, A1 | A1, C | A1, E1 | E1, A1 => true
  | _, _ => false

def isEdge : Loc → Bool
  | O | E0 | E1 => true
  | _ => false

end Loc

/-- Consecutive locations are adjacent. -/
def chainAdj : List Loc → Bool
  | a :: b :: t => a.adj b && chainAdj (b :: t)
  | _ => true

/-- A walk from `O`. -/
def goodWalk : List Loc → Bool
  | [] => false
  | l@(h :: _) => h == .O && chainAdj l

/-- The index of `edge0_0`. -/
abbrev oi : Nat := 108

def hostAt (i : Nat) : String := (network.routers[i]!).config.hostname

def locOf (i : Nat) : Loc :=
  if i = oi then .O
  else if (hostAt i).startsWith "edge0_" then .E0
  else if (hostAt i).startsWith "aggr0_" then .A0
  else if (hostAt i).startsWith "core" then .C
  else if (hostAt i).startsWith "aggr" then .A1
  else .E1

theorem locOf_O {i : Nat} (h : locOf i = .O) : i = oi := by
  refine Classical.byContradiction fun hne => ?_
  unfold locOf at h
  rw [if_neg hne] at h
  repeat' (first | (rw [if_pos (by assumption)] at h) | (rw [if_neg (by assumption)] at h) | split at h)
  all_goals cases h

/-- The location of the router with AS `a`, as `FatTree.tierOfAs` finds its tier. -/
def asLoc (a : Nat) : Option Loc :=
  (List.finRange network.size).findSome? fun i =>
    if FatTree.asOf network i = some a then some (locOf i) else none

theorem asLoc_spec {a : Nat} {l : Loc} (h : asLoc a = some l) :
    ∃ i : Fin network.size, FatTree.asOf network i = some a ∧ locOf i = l := by
  unfold asLoc at h
  obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some h
  split at hi
  · exact ⟨i, ‹_›, Option.some.inj hi⟩
  · exact absurd hi (by simp)

/-- The AS of `edge0_0`. -/
abbrev asO : Nat := 4200000200

def segLoc (s : AsSet) : Option Loc :=
  match s.asns.toList, s.confederation with
  | [a], false => asLoc a
  | _, _ => none

/-- The locations along an AS path, from the origin. -/
def pathLocs (P : AsPath) : Option (List Loc) := P.toList.reverse.mapM segLoc

/-! ## The destination's routes at `edge0_0` -/

/-- `edge0_0`'s connected route for the destination. -/
def c0 : Route := ((network.routers[oi]!).base.filter (·.network == FatTree.dst))[0]!

/-- What `edge0_0`'s BGP process originates from `c0`. -/
def origins : List Route :=
  match (network.routers[oi]!).bgp with
  | none => []
  | some p => (bgpOrigination (network.routers[oi]!).config p).filterMap fun (name, mech) =>
    match name.bind (network.routers[oi]!).config.routingPolicies.find? with
    | none => none
    | some pol => match Bgp.redistribute (network.routers[oi]!).config p pol mech c0 with
      | .ok (some y) => some y
      | _ => none


/-! ## Checks, computed -/

def isStatic (t : StaticStatementType) : Statement → Bool
  | .static t' => decide (t' = t)
  | _ => false

/-- The policy `name` of `c` calls a policy that returns true, and accepts if it does. -/
def stdOk (c : Configuration) (name : String) : Bool :=
  match c.routingPolicies.find? name with
  | none => false
  | some pol => match pol.statements.toList with
    | [.ifThen (.call common) ts fs] =>
      (match ts.toList, fs.toList with
        | [a], [b] => isStatic .exitAccept a && isStatic .exitReject b
        | _, _ => false) &&
      match c.routingPolicies.find? common with
      | none => false
      | some cp => match cp.statements.toList with
        | [a] => isStatic .returnTrue a
        | _ => false
    | _ => false

/-- Router `i` has a connected route for a prefix containing `ip`. -/
def resOk (i : Nat) (ip : Ip) : Bool :=
  (network.routers[i]!).base.any fun b => b.admin == 0 && b.metric == 0 && !b.nonRouting &&
    !b.nonForwarding && b.network == Prefix.make ip b.network.len

def redistOk (r : Router) (p : BgpProcess) : Bool :=
  (bgpOrigination r.config p).all fun (name, _) =>
    match name.bind r.config.routingPolicies.find? with
    | none => true
    | some pol =>
      let a := accCall r.config policyFuel pol
      a.safe && match a.accepted with
        | none => false
        | some rs => rs.all fun x => !x.mem FatTree.dst

def linkOk (i : Nat) (l : BgpLink) : Bool :=
  let s := l.session
  let sr := s.reverse
  let k := network.routers[l.sender]!
  decide (l.sender < 180) && l.sender != i && s.isEbgp && s.localEnd.af.importPolicy.isNone &&
  !sr.additionalPaths && sr.advertiseInactive &&
  !sr.localEnd.af.capabilities.sendCommunity && !sr.localEnd.af.capabilities.sendExtendedCommunity &&
  decide (sr.localEnd.af.capabilities.allowRemoteAsOut = .always) &&
  sr.localEnd.peer.generatedRoutes.isEmpty &&
  stdOk k.config sr.localEnd.af.exportPolicy &&
  asLoc s.localAs == some (locOf i) && asLoc sr.localAs == some (locOf l.sender) &&
  (locOf l.sender).adj (locOf i) && resOk i s.remoteIp &&
  (network.routers[i]!).bgpLinks.all fun l' => l'.session.remoteIp != s.remoteIp || l'.sender == l.sender

def routerOk (i : Nat) : Bool :=
  let r := network.routers[i]!
  r.index == i && r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  r.addPathSessions.isEmpty && r.config.keepsPath && r.config.exportBgpFromBgpRib &&
  !r.config.generateBgpAggregatesFromMainRib &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(p.multipathEbgp || p.multipathIbgp) &&
        (i == oi || redistOk r p)
    | none => false) &&
  FatTree.tier r.config.hostname == some (locOf i).tier &&
  (i == oi || !r.base.any (·.network == FatTree.dst)) &&
  r.bgpLinks.all (linkOk i)

def originOk (y : Route) : Bool :=
  y.network == FatTree.dst && y.asPath == #[] && y.nonRouting && y.protocol != .ibgp &&
  match y.bgp with
  | some a => !a.communities.contains Bgp.noAdvertise && !a.communities.contains Bgp.noExport
  | none => false

def oOk : Bool :=
  let r := network.routers[oi]!
  ((r.base.filter (·.network == FatTree.dst)).size == 1) &&
  c0.admin == 0 && c0.metric == 0 && !c0.nonRouting &&
  !origins.isEmpty && origins.all originOk

def allOk : Bool := network.size == 180 && (List.range 180).all routerOk && oOk

end FatTree.Plain.K12.Sol
