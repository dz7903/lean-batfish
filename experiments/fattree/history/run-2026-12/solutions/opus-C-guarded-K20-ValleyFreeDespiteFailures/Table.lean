import experiments.fattree.runs.trial.Interfaces

/-!
# The verification conditions of the links, by the SMT solver

`fitsTable`: what a router sends of the routes of its interface, the receiver imports within its
own interface (every BGP link, and the main-RIB export of `edge0_0`). `deliverTable`: along the
CB-graph's edges, the sender's selected route reaches the receiver, with the sender's address as
next hop. Both are proved by `link_classes`, one solver call per class of links.
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The role of router `i` of `N`. -/
def roleIn (N : Network) (i : Nat) : Role := roleOf (N.routers[i]!.config.hostname)

/-- The BGP links of `N`, as (sender, receiver, session seen from the receiver). -/
def bgpLinksOf (N : Network) : List (Nat × Nat × Bgp.Session) :=
  N.routers.toList.flatMap fun r => r.bgpLinks.toList.map fun l => (l.sender, r.index, l.session)

/-- The links: what a router sends of the routes of its interface fits the receiver's. -/
def fitsTableOf (N : Network) : LinkTable (Role × Role × Bool) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := (bgpLinksOf N).flatMap fun (u, v, s) =>
    { sender := u, receiver := v, session := s, label := (roleIn N u, roleIn N v, false) } ::
      (if roleIn N u == .e00 then
        [{ sender := u, receiver := v, session := s, main := true, label := (roleIn N u, roleIn N v, true) }]
      else [])
  Pre l r := match l with
    | (.e00, _, false) => Originated r
    | (.e00, _, true) => Connected r
    | (u, _, _) => P u r
  Post l _ o := ∀ z, o = some z → P l.2.1 z
  Err _ _ := True

def fitsTable : LinkTable (Role × Role × Bool) := fitsTableOf network

link_classes fitsOk : fitsTable unfolding [fitsTableOf, P, Learned, Connected, Originated, Clean, down,
  Bgp.noAdvertise, Bgp.noExport]

/-- The links of the CB-graph's edges: down from `edge0_0`'s neighbors up to the cores and
down again, by roles. -/
def isEdgeLink : Role → Role → Bool
  | .e00, .a0 | .a0, .core | .a0, .e0 | .core, .aggr | .aggr, .edge => true
  | _, _ => false

/-- The links of the CB-graph: what the sender selected, the receiver gets, with the sender's
address as next hop. -/
def deliverTableOf (N : Network) : LinkTable (Role × Role) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := ((bgpLinksOf N).filter fun (u, v, _) => isEdgeLink (roleIn N u) (roleIn N v)).map
    fun (u, v, s) => { sender := u, receiver := v, session := s, label := (roleIn N u, roleIn N v) }
  Pre l r := match l.1 with
    | .e00 => Originated r
    | u => P u r
  Post _ ip o := ∃ z, o = some z ∧ z.network = FatTree.dst ∧ z.nextHop = .ip ip
  Err _ _ := False

def deliverTable : LinkTable (Role × Role) := deliverTableOf network

link_classes deliverOk : deliverTable unfolding [deliverTableOf, P, Learned, Connected, Originated,
  Clean, down, Bgp.noAdvertise, Bgp.noExport]

end FatTree.Guarded.K20.Trial
