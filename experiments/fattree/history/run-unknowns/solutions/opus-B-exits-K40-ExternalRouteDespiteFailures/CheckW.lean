import experiments.fattree.runs.trial.Final

/-! # The WAN and community-list checks, by evaluation -/

namespace FatTree.Exits.K40.Trial

theorem atomsAll_eq : atomsAll = true := by native_decide
theorem wanAll_eq : canonLists.all wanAll = true := by native_decide

end FatTree.Exits.K40.Trial
