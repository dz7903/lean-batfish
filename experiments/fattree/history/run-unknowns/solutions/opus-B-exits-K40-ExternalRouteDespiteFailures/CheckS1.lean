import experiments.fattree.runs.trial.Final

/-! # The session checks, part 1, by evaluation -/

namespace FatTree.Exits.K40.Trial

def lists1 : List (List Nat) := (canonLists.drop (1 * 9)).take 9

theorem sess1_eq : lists1.all allSessions = true := by native_decide

end FatTree.Exits.K40.Trial
