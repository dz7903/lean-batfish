import experiments.fattree.runs.trial.Final

/-! # The session checks, part 3, by evaluation -/

namespace FatTree.Exits.K40.Trial

def lists3 : List (List Nat) := (canonLists.drop (3 * 9)).take 9

theorem sess3_eq : lists3.all allSessions = true := by native_decide

end FatTree.Exits.K40.Trial
