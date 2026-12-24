import experiments.fattree.runs.trial.Defs
namespace FatTree.Plain.K12.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt
set_option maxHeartbeats 0 in
set_option crush.backend "cvc5" in
set_option crush.timeout 100 in
link_classes sent_vc : sentTable unfolding [DPre, SKc, SKap, Route.asPath, Option.map_some, Option.getD_some, SK, PreK, Pk, PIn, PE0, Kind.d]
end FatTree.Plain.K12.Sol
