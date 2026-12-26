import experiments.fattree.runs.trial.Tables

/-! # Links into routers `[32 * 14, 32 * 14 + 32)` keep the interfaces (by the solver) -/

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def keepTbl14 : LinkTable KLabel := keepChunk 14

link_classes keepVc14 : keepTbl14 unfolding [keepTbl14, keepChunk, chunk, keepTable, KPre, KPost, SAttr,
  RAttr, RAttrK, BgpP, AE, AEdown, AA, AAdown, AC, TenOK, OwnE, cDown, cT, FromEdge, EdgeOwn,
  OnlyEdges, CoreOwn, NoAS, NoAggrOf, AggrOKs, edgeAS, aggrAS, IsEdgeAS, IsAggrAS,
  Route.communities, Option.map_some, Option.getD_some]

end FatTree.Tenants.K20.Sol
