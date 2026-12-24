import experiments.fattree.runs.trial.Defs

/-!
# The invariant's verification conditions of every BGP link

For each link, what the sender holds of its interface for the destination, exported and
imported, is in the receiver's interface (or nothing passes, on the links where the policies
drop the destination). One verification condition per class of links, by the solver.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

set_option maxHeartbeats 0 in
set_option crush.timeout 120 in
link_classes inv_links : invTable unfolding [invTable, PreOf, Iface, Recv, deadLabel, IsBgp,
  Route.asPath, Route.communities, Option.map_some, Option.getD_some, Option.map_none,
  Option.getD_none, Option.isSome_some, Option.isSome_none]

end FatTree.Open.K20.Sol
