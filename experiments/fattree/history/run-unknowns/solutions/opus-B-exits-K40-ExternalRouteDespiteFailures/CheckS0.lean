import experiments.fattree.runs.trial.Final

/-! # The session checks, part 0, by evaluation -/

namespace FatTree.Exits.K40.Trial

def lists0 : List (List Nat) := (canonLists.drop (0 * 9)).take 9

theorem sess0_eq : lists0.all allSessions = true := by native_decide

end FatTree.Exits.K40.Trial
