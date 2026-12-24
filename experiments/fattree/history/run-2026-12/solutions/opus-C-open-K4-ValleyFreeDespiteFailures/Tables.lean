import experiments.fattree.runs.trial.Iface

/-!
# The verification conditions of the links, by the SMT solver

* `keepTable`: over every BGP link, a route of the sender's interface that it exports and the
  receiver imports is in the receiver's interface (and has BGP attributes);
* `mainTable`: the same for the main-RIB route of `edge0_0` exported directly (`transferMain`);
* `deliverTable`: over the links the CB-graph follows downwards, a route of the sender's
  interface gets through, with the sender's address as next hop.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The BGP links of the network, each labelled by its sender and receiver. -/
def allLinks (main : Bool) : List (LinkSpec (Nat × Nat)) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.map fun l =>
    { sender := l.sender, receiver := r.index, session := l.session, main, label := (l.sender, r.index) }

/-- The links the CB-graph follows: from the origin up to the cores and down to the edges. -/
def downB (u v : Nat) : Bool :=
  (u == 12 && v < 2) || (u < 2 && (v == 13 || (8 ≤ v && v < 12))) ||
    (8 ≤ u && u < 12 && 2 ≤ v && v < 8) || (2 ≤ u && u < 8 && 14 ≤ v && v < 20)

def keepPost (v : Nat) (_ : Ip) (o : Option Route) : Prop :=
  ∀ z, o = some z → P v z ∧ z.bgp.isSome = true

def deliverPost (ip : Ip) (o : Option Route) : Prop :=
  ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ z.network = dstP

def keepTable : LinkTable (Nat × Nat) where
  net := some dstP
  cfg := configAt snapshot
  links := allLinks false
  Pre l r := r.bgp.isSome = true ∧ P l.1 r
  Post l ip o := keepPost l.2 ip o
  Err _ _ := True

def mainTable : LinkTable (Nat × Nat) where
  net := some dstP
  cfg := configAt snapshot
  links := (allLinks true).filter (·.sender == 12)
  Pre l r := r.bgp = none ∧ P l.1 r
  Post l ip o := keepPost l.2 ip o
  Err _ _ := True

def deliverTable : LinkTable (Nat × Nat) where
  net := some dstP
  cfg := configAt snapshot
  links := (allLinks false).filter fun l => downB l.sender l.receiver
  Pre l r := r.bgp.isSome = true ∧ P l.1 r
  Post _ ip o := deliverPost ip o
  Err _ _ := False

set_option smt.classes.ids false in
link_classes keepVc : keepTable unfolding [P, keepPost, noStop, down, pE00, pAggr0, pCoreL, pCoreR, pAggrL,
  pAggrR, pE01, pEdge1, pEdge2, pEdge3, Route.asPath, Route.communities, Option.map_some,
  Option.getD_some, Option.map_none, Option.getD_none, Option.isSome_none, Option.isSome_some]

set_option smt.classes.ids false in
link_classes mainVc : mainTable unfolding [P, keepPost, noStop, down, pE00, pAggr0, pCoreL, pCoreR, pAggrL,
  pAggrR, pE01, pEdge1, pEdge2, pEdge3, Route.asPath, Route.communities, Option.map_some,
  Option.getD_some, Option.map_none, Option.getD_none, Option.isSome_none, Option.isSome_some]

set_option smt.classes.ids false in
link_classes deliverVc : deliverTable unfolding [P, deliverPost, noStop, down, pE00, pAggr0, pCoreL, pCoreR,
  pAggrL, pAggrR, pE01, pEdge1, pEdge2, pEdge3, Route.asPath, Route.communities, Option.map_some,
  Option.getD_some, Option.map_none, Option.getD_none, Option.isSome_none, Option.isSome_some]

end FatTree.Open.K4.Sol
