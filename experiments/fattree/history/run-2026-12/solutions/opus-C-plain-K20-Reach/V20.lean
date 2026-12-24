import experiments.fattree.runs.trial.Defs
import experiments.fattree.spec.plain.k20.Model

/-! The verification conditions of all the BGP links of the 20-pod fat tree. -/

namespace FatTree.PlainSol.V20
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree.PlainSol

def tbl : LinkTable Lbl := table FatTree.Plain.K20.network FatTree.Plain.K20.snapshot

set_option maxRecDepth 100000 in
set_option trace.smt.classes true in
link_classes vcs : tbl unfolding [tbl, table, Pre, Post, Err, P, Conv, POrigin, Learned, From,
  Role.d, Role.re, Role.ases, orig_eq, orig_prepend]

end FatTree.PlainSol.V20
