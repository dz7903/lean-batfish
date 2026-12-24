import experiments.fattree.runs.trial.Defs

/-!
# The links that deliver the destination

Over the links of the CB-edges (from `edge0_0` up to the aggregation routers of pod 0, up to the
cores, down to the aggregation routers of the other pods and down to the edge routers), a route
of the sender's interface arrives: the transfer gives a route for the destination, with the
sender's address as next hop, and fails with no error. One verification condition per class of
links, by the solver.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The labels of the links of the CB-edges. -/
def deliverLabel : Nat × Nat → Bool
  | (0, 3) | (3, 5) | (3, 7) | (3, 1) | (5, 4) | (7, 8) | (4, 2) | (8, 2) => true
  | _ => false

/-- The links of the CB-edges. -/
def devLinksOf (N : Network) : List (LinkSpec (Nat × Nat)) :=
  (linksOf N).filter fun l => !l.main && deliverLabel l.label

/-- The delivery table. -/
def devTable : LinkTable (Nat × Nat) where
  net := some dst
  cfg := configAt snapshot
  links := devLinksOf network
  Pre lab r := PreOf lab.1 r
  Post _ ip o := ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ z.network = dst
  Err _ _ := False

set_option maxHeartbeats 0 in
set_option crush.timeout 120 in
link_classes dev_links : devTable unfolding [devTable, PreOf, Iface, IsBgp, Route.asPath,
  Route.communities, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
  Option.isSome_some, Option.isSome_none]

end FatTree.Open.K20.Sol
