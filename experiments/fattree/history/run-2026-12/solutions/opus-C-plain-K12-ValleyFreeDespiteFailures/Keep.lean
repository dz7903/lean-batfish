import experiments.fattree.runs.trial.Defs
namespace FatTree.Plain.K12.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt
set_option maxHeartbeats 0 in
set_option crush.timeout 60 in
link_classes keep_vc : keepTable unfolding [PreK, Pk, PostL, PostK, PIn, PE0, Kind.d]
end FatTree.Plain.K12.Sol
