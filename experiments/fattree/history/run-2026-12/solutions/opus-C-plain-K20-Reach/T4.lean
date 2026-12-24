import experiments.fattree.runs.trial.Defs
import experiments.fattree.spec.plain.k4.Model

namespace FatTree.PlainSol.T4
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree.PlainSol

def tbl : LinkTable Lbl := table FatTree.Plain.K4.network FatTree.Plain.K4.snapshot

set_option trace.smt.classes true in
link_classes vcs : tbl unfolding [tbl, table, Pre, Post, Err, P, Conv, POrigin, Learned, From, Role.d, Role.re, Role.ases, orig_eq, orig_prepend]

end FatTree.PlainSol.T4
