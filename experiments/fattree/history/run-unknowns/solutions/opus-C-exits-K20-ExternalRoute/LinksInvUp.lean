import experiments.fattree.runs.trial.Defs

namespace FatTree.Exits.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option crush.timeout 300
set_option maxErrors 2000
set_option trace.smt.classes true in
link_classes invup_ok : tInvUp unfolding [tInvUp, mkTable, specsWith, Pre, Post, Err, SrcA, ACore, AAggr,
  AEdge, Ten, cTen, cExt, cDown]

end FatTree.Exits.K20.Sol
