import experiments.fattree.runs.trial.Tables

/-! # Links into routers `[32 * 6, 32 * 6 + 32)` keep the interfaces (by the solver) -/

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def keepTbl6 : LinkTable KLabel := keepChunk 6

link_classes keepVc6 : keepTbl6 unfolding [keepTbl6, keepChunk, chunk, keepTable, KPre, KPost, SAttr,
  RAttr, RAttrK, BgpP, AE, AEdown, AA, AAdown, AC, TenOK, OwnE, cDown, cT, FromEdge, EdgeOwn,
  OnlyEdges, CoreOwn, NoAS, NoAggrOf, AggrOKs, edgeAS, aggrAS, IsEdgeAS, IsAggrAS,
  Route.communities, Option.map_some, Option.getD_some]

end FatTree.Tenants.K20.Sol
