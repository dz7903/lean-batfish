import experiments.fattree.runs.trial.Iface

/-!
# The verification conditions of the links

One table lists every BGP link of the network (the session of a receiver with a sender), with
a label that says what is asked of it (`labelOf`, from the roles of the two routers):

* *deliver*: every route of the sender's interface gets through, and arrives in the
  receiver's interface with the sender's address as next hop (the links the routes to the
  destination take);
* *block*: no route of the sender's interface (or none at all) gets through;
* *keep*: whatever gets through is in the receiver's interface (the main-RIB routes of
  `edge0_0`, exported directly).

`link_classes` proves them all with the SMT solver.
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- What is asked of a link. -/
inductive Mode | deliver | block | keep
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The label of a link: the mode, and the interfaces of the routes sent and received. -/
structure Lab where
  mode : Mode
  preK : Kind
  preS : List String
  postK : Kind := .any
  postS : List String := []
  /-- Tells apart links that are proved one by one. -/
  tag : Nat := 0
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The label of the link from `u` to `v`. -/
def labelOf (u v : Nat) : Lab :=
  match roleOf u, roleOf v with
  | .e00, .a0 => ⟨.deliver, .originBgp, pathsOf u, kindOf v, pathsOf v, 0⟩
  | .a0, .core | .core, .agg | .a0, .e0 | .agg, .edge =>
    ⟨.deliver, kindOf u, pathsOf u, kindOf v, pathsOf v, 0⟩
  | .e0, _ | .edge, _ | .a0, .e00 => ⟨.block, .anyBgp, [], .any, [], 0⟩
  | .core, .a0 => ⟨.block, kindOf u, pathsOf u, .any, [], u⟩
  | _, _ => ⟨.block, kindOf u, pathsOf u, .any, [], 0⟩

/-- The label of the direct export of `edge0_0`'s main-RIB route to `v`. -/
def mainLabelOf (v : Nat) : Lab := ⟨.keep, .noBgp, [], kindOf v, pathsOf v, 0⟩

def Pre (l : Lab) (r : Route) : Prop := IfaceK l.preK l.preS r

def Post (l : Lab) (ip : Ip) : Option Route → Prop :=
  match l.mode with
  | .deliver => fun o => ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ IfaceK l.postK l.postS z
  | .block => fun o => o = none
  | .keep => fun o => ∀ z, o = some z → IfaceK l.postK l.postS z

def Err (l : Lab) : String → Prop :=
  match l.mode with
  | .deliver => fun _ => False
  | _ => fun _ => True

/-- The configuration of router `u`. -/
def cfgOf (u : Nat) : Configuration :=
  if h : u < network.size then network.routers[u].config else default

/-- The index of `edge0_0`. -/
def e00 : Nat := 108

/-- The links of the network. -/
def links : List (LinkSpec Lab) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!.bgpLinks.toList.map fun l =>
      { sender := l.sender, receiver := v, session := l.session, label := labelOf l.sender v }) ++
    (network.routers[v]!.bgpLinks.toList.filter (·.sender == e00)).map fun l =>
      { sender := l.sender, receiver := v, session := l.session, main := true,
        label := mainLabelOf v }

def table : LinkTable Lab where
  net := some FatTree.dst
  cfg := cfgOf
  links := links
  Pre := Pre
  Post := Post
  Err := Err

set_option crush.backend "cvc5" in
set_option crush.timeout 120 in
set_option maxRecDepth 100000 in
set_option trace.smt.classes true in
link_classes tableOk : table unfolding [Pre, Post, Err, IfaceK, DOWN, Bgp.noAdvertise,
  Bgp.noExport, List.mem_cons, List.not_mem_nil, or_false]

end FatTree.Irregular.K12.Trial
