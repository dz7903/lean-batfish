import experiments.fattree.runs.trial.Iface
import LeanBatfishLib.Smt.Staged.ClassesTactic

/-!
# The links of the network and what is asked of each

A link's label is the role of its sender, the role of its receiver, and whether the condition
is about a main-RIB route the sender exports directly. A link from a router of a role to one of
another must keep a route of the sender's interface within the receiver's interface, with the
sender's address as next hop; and some kinds of links (`Deliver`) must deliver one.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- Labels: the sender's role, the receiver's role, main-RIB export. -/
abbrev Label := Role × Role × Bool

/-- The links over which the destination goes on, as the CB-graph needs it. -/
def Deliver : Label → Prop
  | (.origin, .aggr0 _, false) => True
  | (.aggr0 _, .edge0, false) => True
  | (.aggr0 _, .core _, false) => True
  | (.core _, .aggrP _, false) => True
  | (.aggrP _, .edgeP _, false) => True
  | _ => False

/-- What the transfer over a link of label `κ` gives, heard from address `ip`. -/
def Post (κ : Label) (ip : Ip) : Option Route → Prop
  | none => ¬ Deliver κ
  | some z => Iface κ.2.1 z ∧ z.nextHop = .ip ip ∧ z.protocol = .bgp

/-- The destination. -/
def dstP : Prefix := FatTree.dst

/-- The links of the network: for each router and each of its BGP links, the transfer of BGP
routes, and from `edge0_0` also the export of main-RIB routes. -/
def linkSpecs (sel : Nat → Bool) : List (LinkSpec Label) :=
  network.routers.toList.flatMap fun rv =>
    if sel rv.index then
      rv.bgpLinks.toList.flatMap fun l =>
        let base : LinkSpec Label := { sender := l.sender, receiver := rv.index, session := l.session
                                       label := (roleOf l.sender, roleOf rv.index, false) }
        if roleOf l.sender = .origin then
          [base, { base with main := true, label := (roleOf l.sender, roleOf rv.index, true) }]
        else [base]
    else []

def tableOf (sel : Nat → Bool) : LinkTable Label where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := linkSpecs sel
  Pre κ r := Iface κ.1 r ∧ (if κ.2.2 then r.bgp = none else r.bgp.isSome = true)
  Post κ ip o := Post κ ip o
  Err _ _ := False


end FatTree.Guarded.K12.Trial
