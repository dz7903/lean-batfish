import experiments.fattree.spec.paths.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib
import experiments.fattree.runs.trial.Xfer
import experiments.fattree.runs.trial.RxPath

/-!
# The fat tree with 4 pods: what its configurations do with routes for an external prefix

Checks computed on the network (`native_decide`) and what they give.
-/

namespace FT

open LeanBatfish LeanBatfish.Model FatTree

abbrev N : Network := FatTree.Paths.K4.network

/-- Tiers by index: 0 edge, 1 aggregation, 2 core. -/
def tierOf (i : Nat) : Nat := if i < 8 then 1 else if i < 12 then 2 else 0

/-- The AS of router `i`. -/
def asOf (i : Nat) : Nat :=
  if i < 8 then 4200000000 + 1000 * (i / 2) + 100 + i % 2
  else if i < 12 then 4200100000 + (i - 8)
  else 4200000000 + 1000 * ((i - 12) / 2) + 200 + (i - 12) % 2

/-- The ASes of cores and aggregation routers. -/
def caASes : List Nat := (List.range 12).map asOf

def isUp (k i : Nat) : Bool := tierOf i == tierOf k + 1
def isDown (k i : Nat) : Bool := tierOf k == tierOf i + 1

def noCK : Community → Option Bool := fun _ => none
def downCK : Community → Option Bool := fun c => if c == downTag then some true else none
def K0 (c : Configuration) : BooleanExpr → Option Bool := Kof c noCK (fun _ => none) (fun _ => none)
def Kdown (c : Configuration) : BooleanExpr → Option Bool := Kof c downCK (fun _ => none) (fun _ => none)

def litsOK (sets : List Statement) : Bool :=
  (sets.flatMap scLits).all fun c => c != Bgp.noExport && c != Bgp.noAdvertise

def addsC (c : Community) (sets : List Statement) : Bool := sets.any isSC && (sets.flatMap scLits).contains c

/-- The safety checks of a link into router `i`. -/
def linkSafe (i : Nat) (l : BgpLink) : Bool :=
  let k := l.sender
  let kc := (N.routers[k]!).config
  let ic := (N.routers[i]!).config
  let s := l.session.reverse
  k < 20 && s.isEbgp && s.localEnd.af.capabilities.sendCommunity &&
  !s.localEnd.af.capabilities.sendExtendedCommunity &&
  s.localEnd.af.capabilities.allowRemoteAsOut == .always && !s.additionalPaths &&
  s.localEnd.peer.generatedRoutes.isEmpty && s.localAs == asOf k && l.session.localAs == asOf i &&
  (isUp k i || isDown k i) &&
  match expRM kc s, impRM ic l.session with
  | some se, some si =>
    (absRM (K0 kc) 12 se).all (fun x => !x.1 || (litsOK x.2 && (tierOf k != 2 || addsC downTag x.2))) &&
    (absRM (K0 ic) 12 si).all (fun x => !x.1 || litsOK x.2) &&
    (!isUp k i || (absRM (Kdown kc) 12 se).all (fun x => !x.1))
  | _, _ => false

/-- The checks of router `i`. -/
def routerSafe (i : Nat) : Bool :=
  let r := N.routers[i]!
  r.index == i && r.bgp.isSome && r.announcements.isEmpty &&
  (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone &&
  r.config.exportBgpFromBgpRib &&
  r.base.all (fun b => fabricBlocks.any (·.containsPrefix b.network)) &&
  r.bgpLinks.all (linkSafe i) &&
  (tierOf i == 2 || r.externalPeers.isEmpty) &&
  r.externalPeers.all (fun e => match impRM r.config e.2 with
    | some sw => (absRM (K0 r.config) 12 sw).all (fun x => !x.1 || (litsOK x.2 && addsC externalTag x.2))
    | none => false)

def netSafe : Bool :=
  N.size == 20 && (List.range 20).all routerSafe &&
  (List.range 20).all (fun i => tier (N.routers[i]!).config.hostname == some (tierOf i)) &&
  caASes.all (· ∈ fabASes)


/-! ## Liveness checks -/

def goodCK (tier : Nat) : Community → Option Bool := fun c =>
  if c == externalTag then some true
  else if c == downTag then (if tier != 2 then some true else none)
  else if c == Bgp.noExport || c == Bgp.noAdvertise then some false
  else none

def wanCK : Community → Option Bool := fun c =>
  if c == externalTag || c == downTag || c == Bgp.noExport || c == Bgp.noAdvertise then some false else none

def fabPO : String → Option Bool := fun name => if name == "FABRIC" then some false else none

def dedupS : List String → List String
  | [] => []
  | x :: xs => let r := dedupS xs; if r.contains x then r else x :: r

def allRegexes : List String :=
  dedupS ((List.range 20).flatMap fun i =>
    (N.routers[i]!).config.asPathAccessLists.toList.flatMap fun (_, l) => l.lines.toList.map (·.regex))

def classOf (re : String) : Option Nat :=
  match Regex.parse re with
  | .ok R => ((List.range 8).find? fun u => match classR (u + 1) with
      | some C => chkDeny AF R C | none => false).map (· + 1)
  | .error _ => none

def rxInfo (re : String) : Option Nat × Bool × Bool :=
  match Regex.parse re with
  | .ok R => (classOf re, isDotStar R, chkNever AE R)
  | .error _ => (none, false, false)

def rxTable : List (String × (Option Nat × Bool × Bool)) := allRegexes.map fun re => (re, rxInfo re)

/-- The regex oracle for class `t`; `wan`: the path has no fabric AS. -/
def ROT (wan : Bool) (t : Nat) (re : String) : Option Bool :=
  match rxTable.lookup re with
  | some (cls, dot, never) =>
    if dot then some true
    else if wan && never then some false
    else match cls with
      | some u => if u != t then some false else none
      | none => none
  | none => none

def liveLink (t : Nat) (i : Nat) (l : BgpLink) : Bool :=
  let k := l.sender
  let kc := (N.routers[k]!).config
  let ic := (N.routers[i]!).config
  match expRM kc l.session.reverse, impRM ic l.session with
  | some se, some si =>
    (absRM (Kof kc (goodCK (tierOf k)) (ROT false t) (fun _ => none)) 12 se).all (·.1) &&
    (absRM (Kof ic (goodCK (tierOf i)) (ROT false t) (fun _ => none)) 12 si).all (·.1)
  | _, _ => false

def wanLive (t : Nat) (i : Nat) : Bool :=
  let r := N.routers[i]!
  !r.externalPeers.isEmpty &&
  r.externalPeers.all (fun e => match impRM r.config e.2 with
    | some sw => (absRM (Kof r.config wanCK (ROT true t) fabPO) 12 sw).all (·.1)
    | none => false)

def edgeLive (t : Nat) (e : Nat) : Bool :=
  (N.routers[e]!).bgpLinks.any fun la =>
    isDown la.sender e && liveLink t e la &&
    (N.routers[la.sender]!).bgpLinks.any fun lc => isDown lc.sender la.sender && liveLink t la.sender lc

def netLive (t : Nat) : Bool :=
  (List.range 4).all (fun c => wanLive t (8 + c)) && (List.range 8).all (fun x => edgeLive t (12 + x))

end FT
