import experiments.fattree.runs.trial.Defs

/-! The verification conditions of every BGP link: the transfer keeps routes within the
receiver's interface (proved by the SMT solver, one condition per class of links). -/

namespace FatTree.Plain.K12.Trial
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

link_classes links0 : table0 unfolding [Iface, P0, Cd, reD, len, rf, Option.getD_some]

end FatTree.Plain.K12.Trial
