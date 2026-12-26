import Crush.Frontend.Tactic
import LeanBatfishLib
import experiments.fattree.spec.exits.k40.Model

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The communities the interfaces talk about. -/
def cTen (t : Nat) : Community := .standard (UInt32.ofNat (4266393600 + t))
def cDown : Community := .standard 4259840001
def cExt : Community := .standard 4260036609

/-- Tier of a hostname: 0 edge, 1 aggr, 2 core. -/
def tierOf (h : String) : Nat :=
  if h.startsWith "edge" then 0 else if h.startsWith "aggr" then 1 else 2

/-- Labels: `keep t b` a link going down, for tenant `t` whose membership is `b`;
`up b` a link going up (in bucket `b`, to split the work); `deliv B` a link going down, closed to the tenants `B`. -/
inductive Lbl where
  | keep (core : Bool) (t : Nat) (b : Bool)
  | up (bucket : Nat)
  | deliv (core : Bool) (B : List Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The communities of a route that the interfaces fix. -/
def Shape (down : Bool) (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ a.communities.contains cExt = true ∧
    a.communities.contains cDown = down

def KeepPre : Lbl → Route → Prop
  | .keep core t b, r => Shape (!core) r ∧ ∃ a, r.bgp = some a ∧ a.communities.contains (cTen t) = b
  | .up _, r => Shape true r
  | .deliv core B, r => Shape (!core) r ∧ ∃ a, r.bgp = some a ∧ ∀ t ∈ B, a.communities.contains (cTen t) = false

def KeepPost : Lbl → Ip → Option Route → Prop
  | .keep _ t b, _, o => ∀ z, o = some z → Shape true z ∧ ∃ a, z.bgp = some a ∧ a.communities.contains (cTen t) = b
  | .up _, _, o => o = none
  | .deliv _ _, ip, o => ∃ z, o = some z ∧ z.nextHop = .ip ip

def KeepErr : Lbl → String → Prop
  | .deliv _ _, _ => False
  | _, _ => True

end FatTree.Exits.K40.Sol
