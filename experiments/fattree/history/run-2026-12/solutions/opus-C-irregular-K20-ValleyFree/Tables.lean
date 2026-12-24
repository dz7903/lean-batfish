import experiments.fattree.runs.trial.Iface

/-!
# The tables of links whose conditions the solver proves
-/

namespace FatTree.Irregular.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- Label of a link: classes of sender and receiver. -/
structure Lbl where
  s : Cls
  r : Cls
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- Every BGP link of the network, seen from its receiver. -/
def allLinks : List (LinkSpec Lbl) :=
  network.routers.toList.flatMap fun v =>
    v.bgpLinks.toList.map fun l =>
      { sender := l.sender, receiver := v.index, session := l.session
        label := ⟨clsOf l.sender, clsOf v.index⟩ }

/-- The invariant: every link keeps BGP routes within the receiver's interface. -/
def keepTable : LinkTable Lbl where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := allLinks
  Pre l r := InB l.s r
  Post l _ o := ∀ z, o = some z → InB l.r z
  Err _ _ := True

/-- The origin's non-BGP routes, exported from its main RIB. -/
def mainTable : LinkTable Lbl where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := (allLinks.filter fun l => l.label.s == .o).map fun l => { l with main := true }
  Pre _ r := r.bgp = none ∧ r.generated = false
  Post l _ o := ∀ z, o = some z → InB l.r z
  Err _ _ := True

/-- Nothing comes back to the origin. -/
def toOriginTable : LinkTable Lbl where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := allLinks.filter fun l => l.label.r == .o
  Pre l r := InB l.s r
  Post _ _ o := o = none
  Err _ _ := True

/-- The pairs of classes of the CB-edges. -/
def cbPair : Cls → Cls → Bool
  | .o, .a0 | .a0, .c | .c, .a | .a0, .e0 | .a, .e => true
  | _, _ => false

/-- The links of the CB-edges deliver a route of the receiver's interface, with the sender's
address as next hop. -/
def deliverTable : LinkTable Lbl where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := allLinks.filter fun l => cbPair l.label.s l.label.r
  Pre l r := InB l.s r
  Post l ip o := ∃ z, o = some z ∧ InB l.r z ∧ z.nextHop = .ip ip
  Err _ _ := False

end FatTree.Irregular.K20.Proof
