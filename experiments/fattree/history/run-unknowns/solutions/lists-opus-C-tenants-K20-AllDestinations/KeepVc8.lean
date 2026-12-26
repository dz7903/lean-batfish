import experiments.fattree.runs.trial.Tables

/-! # Links into routers `[32 * 8, 32 * 8 + 32)` keep the interfaces (by the solver) -/

namespace FatTree.Tenants.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def keepTbl8 : LinkTable KLabel := keepChunk 8

link_classes keepVc8 : keepTbl8 unfolding [keepTbl8, keepChunk, chunk, keepTable, KPre, KPost, SAttr,
  RAttr, RAttrK, BgpP, AE, AEdown, AA, AAdown, AC, TenOK, OwnE, cDown, cT, FromEdge, EdgeOwn,
  OnlyEdges, CoreOwn, NoAS, NoAggrOf, AggrOKs, edgeAS, aggrAS, IsEdgeAS, IsAggrAS,
  Route.communities, Option.map_some, Option.getD_some]

end FatTree.Tenants.K20.Sol
