import experiments.fattree.runs.trial.Final

/-! # The session checks, part 2, by evaluation -/

namespace FatTree.Exits.K40.Trial

def lists2 : List (List Nat) := (canonLists.drop (2 * 9)).take 9

theorem sess2_eq : lists2.all allSessions = true := by native_decide

end FatTree.Exits.K40.Trial
