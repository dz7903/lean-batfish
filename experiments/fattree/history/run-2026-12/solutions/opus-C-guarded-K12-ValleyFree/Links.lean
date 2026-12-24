import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of all the links, by the SMT solver

One condition per class of links (`link_classes`): what a link carries stays within the
receiver's interface, and the link from a router's `parentOf` delivers a route. The links of
`tableB` are proved one at a time (their identifiers are not abstracted).
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option crush.timeout 60 in
link_classes linksA_vc : tableA unfolding [table, Iface, Paths, Clean, down, Route.asPath,
  Route.communities, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
  Option.isSome_none, Option.isSome_some]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option crush.timeout 60 in
set_option smt.classes.ids false in
link_classes linksB_vc : tableB unfolding [table, Iface, Paths, Clean, down, Route.asPath,
  Route.communities, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
  Option.isSome_none, Option.isSome_some]


end FatTree.Guarded.K12.Trial
