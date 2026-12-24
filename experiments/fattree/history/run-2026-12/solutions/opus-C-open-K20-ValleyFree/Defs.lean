import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib

/-!
# Roles, interfaces and the block of the proof

The block is the destination `dst`. Each router has a role, read from its hostname, and the
routes it may hold for `dst` satisfy the interface of its role (`PR`): a regex on the AS path's
rendering, the community `65000:1` (`DOWN`) and two flags.
-/

namespace FatTree.Open.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The roles of the routers for the destination. -/
inductive Role where
  /-- `edge0_0`, which originates the destination. -/
  | origin
  /-- `aggr0_i`. -/
  | podAggr
  | core
  /-- `aggr<p>_i`, `p > 0`. -/
  | aggr
  /-- `edge0_x`, `x > 0`. -/
  | podEdge
  /-- `edge<p>_x`, `p > 0`. -/
  | edge
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr, Hashable

def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .origin
  else if h.startsWith "aggr0_" then .podAggr
  else if h.startsWith "core" then .core
  else if h.startsWith "aggr" then .aggr
  else if h.startsWith "edge0_" then .podEdge
  else .edge

/-- The role of the router with index `k` (its configuration in the snapshot). -/
def role (k : Nat) : Role := roleOfHost (LeanBatfish.Staged.configAt snapshot k).hostname

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- `65000:1`: the route went down a link. -/
def DOWN : Community := .standard 4259840001

def parseRe (s : String) : Regex :=
  match Regex.parse s with
  | .ok r => r
  | .error _ => .empty

/-- AS paths at `aggr0_i`: `edge0_0`. -/
def reE : Regex := parseRe "^4200000200$"
/-- At the cores and at `edge0_x`: `aggr0_i` (four times for `aggr0_1`), `edge0_0`. -/
def reA : Regex :=
  parseRe "^(420000010[0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- At `aggr<p>_i`: a core, then as at the cores. -/
def reCA : Regex :=
  parseRe "^42001000[0-9][0-9] (420000010[0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- At `edge<p>_x`: an aggregation router of pods 1..19, then as at `aggr<p>_i`. -/
def reBCA : Regex :=
  parseRe "^42000(0[1-9]|1[0-9])10[0-9] 42001000[0-9][0-9] (420000010[0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- The interface of a role. -/
def PR : Role → Route → Prop
  | .origin, r => r.asPath.render = "" ∧ (r.bgp.map (·.receivedFrom)).getD .self = .self ∧
      r.generated = false ∧ r.communities.contains DOWN = false ∧
      r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false
  | .podAggr, r => Regex.find reE r.asPath.render = true ∧ r.communities.contains DOWN = false ∧
      r.nonRouting = false ∧ r.generated = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
      r.communities.contains Bgp.noExport = false
  | .core, r => Regex.find reA r.asPath.render = true ∧ r.communities.contains DOWN = false ∧
      r.nonRouting = false ∧ r.generated = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
      r.communities.contains Bgp.noExport = false
  | .aggr, r => Regex.find reCA r.asPath.render = true ∧ r.communities.contains DOWN = true ∧
      r.nonRouting = false ∧ r.generated = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
      r.communities.contains Bgp.noExport = false
  | .podEdge, r => Regex.find reA r.asPath.render = true ∧ r.nonRouting = false ∧
      r.generated = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
      r.communities.contains Bgp.noExport = false
  | .edge, r => Regex.find reBCA r.asPath.render = true ∧ r.nonRouting = false ∧
      r.generated = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
      r.communities.contains Bgp.noExport = false
/-- The interface of router `k`. -/
def P (k : Nat) (r : Route) : Prop := PR (role k) r

end FatTree.Open.K20.Proof
