import experiments.fattree.runs.trial.Interfaces

/-!
# The verification conditions of the BGP links, by the SMT solver

Each link carries the destination's routes from the sender's interface into the receiver's
(kind 0 for BGP routes, kind 1 for main-RIB routes without BGP attributes), and the links of
the CB-graph deliver one (kind 2). The solver proves one condition per class of links
(`link_classes`).
-/

namespace FatTree.Irregular.K4.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The links over which the receiver gets the destination from the sender: up from `edge0_0`
to the aggregation routers of pod 0 and on to the cores, then down everywhere. -/
def wanted (u v : Nat) : Bool :=
  (u == 12 && (v == 0 || v == 1)) ||
  ((u == 0 || u == 1) && (8 ≤ v && v ≤ 11)) ||
  ((8 ≤ u && u ≤ 11) && (2 ≤ v && v ≤ 7)) ||
  (u ≤ 7 && (13 ≤ v && v ≤ 19))

/-- The precondition of kind `k` at sender `u`. -/
def pre3 : Nat → Nat → Route → Prop
  | 1, u, r => P u r ∧ r.bgp = none
  | _, u, r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ A u a

/-- What a route a link delivers to router `v` has besides `P v`: BGP attributes, at `edge0_0`. -/
def BS : Nat → Route → Prop
  | 12, z => ∃ a, z.bgp = some a
  | 0, _ => True
  | 1, _ => True
  | 2, _ => True
  | 3, _ => True
  | 4, _ => True
  | 5, _ => True
  | 6, _ => True
  | 7, _ => True
  | 8, _ => True
  | 9, _ => True
  | 10, _ => True
  | 11, _ => True
  | 13, _ => True
  | 14, _ => True
  | 15, _ => True
  | 16, _ => True
  | 17, _ => True
  | 18, _ => True
  | 19, _ => True
  | _, _ => True

/-- The postcondition of kind `k` at receiver `v`, which hears the sender from `ip`. -/
def post3 : Nat → Nat → Ip → Option Route → Prop
  | 0, v, _, o | 1, v, _, o => ∀ z, o = some z → P v z ∧ BS v z
  | _, v, ip, o => ∃ z, o = some z ∧ P v z ∧ z.nextHop = .ip ip

/-- Errors are allowed except where a route is delivered. -/
def err3 : Nat → Prop
  | 0 | 1 => True
  | _ => False

def tPre : Nat × Nat × Nat → Route → Prop := fun k r => pre3 k.2.2 k.1 r

def tPost : Nat × Nat × Nat → Ip → Option Route → Prop := fun k ip o => post3 k.2.2 k.2.1 ip o

def tErr : Nat × Nat × Nat → String → Prop := fun k _ => err3 k.2.2

/-- The links of the network, labelled `(sender, receiver, kind)`. -/
def specs : List (LinkSpec (Nat × Nat × Nat)) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.flatMap fun l =>
      [{ sender := l.sender, receiver := v.val, session := l.session, main := false,
         label := (l.sender, v.val, 0) },
       { sender := l.sender, receiver := v.val, session := l.session, main := true,
         label := (l.sender, v.val, 1) }] ++
      (if wanted l.sender v.val then
        [{ sender := l.sender, receiver := v.val, session := l.session, main := false,
           label := (l.sender, v.val, 2) }] else [])

def table : LinkTable (Nat × Nat × Nat) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := specs
  Pre := tPre
  Post := tPost
  Err := tErr

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
link_classes linksOk : table unfolding [table, tPre, tPost, tErr, pre3, post3, err3, P, A, A0,
  B, BS, RenderIn, strs, C, down, or_false]

end FatTree.Irregular.K4.VF
