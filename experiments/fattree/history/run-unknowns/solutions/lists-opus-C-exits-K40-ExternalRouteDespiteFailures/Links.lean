import experiments.fattree.runs.trial.Iface
import experiments.fattree.runs.trial.Incoming

/-!
# What is asked of the BGP links, as tables for `link_classes`

* `keep k t b` (down links from tier `k`): a route of the sender's interface that carries tenant
  `t`'s community exactly when `b` arrives, if at all, in the receiver's interface and still
  carries it exactly when `b`.
* `up` (up links): a route marked down is not sent up.
* `deliver k C g` (down links, `C` the tenants the link is closed to, `g` a group of receivers): a route of the sender's
  interface that carries none of the tenants `C` arrives, with the sender's address as next
  hop, and the transfer does not fail.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

inductive Lbl where
  | keep (k t : Nat) (b : Bool)
  | up
  | deliver (k : Nat) (C : List Nat) (g : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Route `r` carries none of the tenants `C`. -/
def NoneOf : List Nat → Route → Prop
  | [], _ => True
  | t :: C, r => TenantIs t false r ∧ NoneOf C r

def Pre : Lbl → Route → Prop
  | .keep k t b, r => Base k r ∧ TenantIs t b r
  | .up, r => ∃ a, r.bgp = some a ∧ a.communities.contains downC = true
  | .deliver k C _, r => Base k r ∧ NoneOf C r

def Post : Lbl → Ip → Option Route → Prop
  | .keep k t b, _, o => ∀ z, o = some z → Base (k - 1) z ∧ TenantIs t b z
  | .up, _, o => o = none
  | .deliver _ _ _, ip, o => ∃ z, o = some z ∧ z.nextHop = .ip ip

def Err : Lbl → String → Prop
  | .deliver _ _ _, _ => False
  | _, _ => True

/-- The tenants the down link from `u` to `v` is closed to, by `incoming`. -/
def closedLbl (v u : Nat) : List Nat :=
  (((incoming[v]!).find? (·.1 == u)).map (·.2)).getD [1, 2, 3, 4, 5, 6, 7, 8]

/-- A group of receivers, from the receiver's AS: the aggregation routers of one index (their
cores are one group), or the edge routers of one pod. Finer labels keep the sets of AS numbers of
a class small, which the solver needs for the loop checks. -/
def groupOf (v : Nat) (s : Bgp.Session) : Nat :=
  if tierN v == 1 then s.localAs % 100 else s.localAs / 1000 % 100

def downLinks : List (Nat × Nat × Bgp.Session) := allLinks.filter fun (u, v, _) => isDown u v
def upLinks : List (Nat × Nat × Bgp.Session) := allLinks.filter fun (u, v, _) => !isDown u v

def keepLinks (t : Nat) (b : Bool) : List (LinkSpec Lbl) :=
  downLinks.map fun (u, v, s) => { sender := u, receiver := v, session := s, label := .keep (tierN u) t b }

def upSpecs : List (LinkSpec Lbl) :=
  upLinks.map fun (u, v, s) => { sender := u, receiver := v, session := s, label := .up }

def deliverLinks : List (LinkSpec Lbl) :=
  downLinks.map fun (u, v, s) =>
    { sender := u, receiver := v, session := s, label := .deliver (tierN u) (closedLbl v u) (groupOf v s) }

def table (links : List (LinkSpec Lbl)) : LinkTable Lbl where
  net := none
  cfg := configAt snapshot
  links := links
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Exits.K40.Trial
