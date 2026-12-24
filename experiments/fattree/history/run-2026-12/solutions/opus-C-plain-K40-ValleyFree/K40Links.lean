import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.runs.trial.Graph

/-!
# The verification conditions of the BGP links of the 40-pod fat tree, by the solver

One table (`FatTree.PlainVF.table`): every link with the invariant's condition (the sender's
interface goes to the receiver's), and one link per router with the delivery of a shortest
route. `link_classes` proves one condition per class of links with the SMT solver and checks
by computation that every link is an instance of a class.
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model FatTree.PlainVF

def tbl : LeanBatfish.Staged.LinkTable Label := table network

link_classes tbl_vc : tbl unfolding [FatTree.PlainVF.Pre, FatTree.PlainVF.Post,
  FatTree.PlainVF.Err, FatTree.PlainVF.Short, FatTree.PlainVF.Intf, FatTree.PlainVF.Base,
  FatTree.PlainVF.OriginRoute, FatTree.PlainVF.fromIp, FatTree.PlainVF.table,
  LeanBatfish.Route.asPath, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
  LeanBatfish.Route.communities, FatTree.PlainVF.containsAs_nil, Option.isSome_none,
  Option.isSome_some]

theorem links_vc : ∀ l ∈ (table network).links, (table network).Vc l := tbl_vc

end FatTree.Plain.K40
