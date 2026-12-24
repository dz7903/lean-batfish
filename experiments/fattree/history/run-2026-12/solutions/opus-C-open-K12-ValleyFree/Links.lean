import experiments.fattree.runs.trial.Roles

/-!
# The verification conditions of the links, by the SMT solver

Two tables of links (`LinkTable`), each proved by classes with `link_classes`:

* `keepTable`: every link, for every route of the sender's interface (`preOf`): what the
  receiver imports is in its interface (`ifaceOf`). Links from edge routers are also checked
  for main-RIB routes exported directly (`transferMain`).
* `delivTable`: the links of the CB-graph (`carries`): a route of the sender's interface gets
  through, with the sender's address as next hop.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The links of the network: sender, receiver and session, seen from the receiver. -/
def netLinks : List (Nat × Nat × Bgp.Session) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!).bgpLinks.toList.map fun l => (l.sender, v, l.session)

def isEdge (u : Nat) : Bool :=
  match hostAt u with
  | some ("edge", _, _) => true
  | _ => false

/-- The interface a link is checked from for BGP routes: those of `edge0_0`, or any BGP route
from another edge router. -/
def bgpPre (i : Iface) : Iface :=
  match i.1 with
  | 0 => (6, [])
  | 1 => (5, [])
  | _ => i

def keepLinks : List (LinkSpec (Iface × Iface)) :=
  netLinks.flatMap fun (u, v, s) =>
    let l : LinkSpec (Iface × Iface) :=
      { sender := u, receiver := v, session := s, label := (preOf u, postOf u v) }
    if isEdge u then [{ l with label := (bgpPre (preOf u), postOf u v) }, { l with main := true }]
    else [l]

def keepTable : LinkTable (Iface × Iface) where
  net := some FatTree.dst
  cfg u := (network.routers[u]!).config
  links := keepLinks
  Pre lab r := IfaceSem lab.1 r
  Post lab _ o := ∀ z, o = some z → IfaceSem lab.2 z
  Err _ _ := True

/-- The interface a delivering link starts from: the BGP routes of the sender. -/
def delivPre (u : Nat) : Iface :=
  match hostAt u with
  | some ("edge", 0, 0) => (5, [])
  | _ => ifaceOf u

def delivLinks : List (LinkSpec Iface) :=
  netLinks.filterMap fun (u, v, s) =>
    if carries u v then some { sender := u, receiver := v, session := s, label := delivPre u }
    else none

def delivTable : LinkTable Iface where
  net := some FatTree.dst
  cfg u := (network.routers[u]!).config
  links := delivLinks
  Pre lab r := IfaceSem lab r
  Post _ ip o := ∃ z, o = some z ∧ z.nextHop = .ip ip
  Err _ _ := False

end FatTree.Open.K12.Trial
