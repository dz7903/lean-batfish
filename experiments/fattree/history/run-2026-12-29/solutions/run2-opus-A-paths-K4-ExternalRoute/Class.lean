import experiments.fattree.runs.trial.Defs

/-!
# Classes of AS paths do not see the fabric's ASes (statement)

Prepending an AS of the fabric (ten digits, from 4200000000) to an AS path of the fabric's
shape does not change which class regular expressions find a match in its rendering: every
class expression starts with a space followed by an AS outside the fabric, and the first AS of
a shaped path is 64500 or an AS of the fabric.
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

theorem class_prepend {F : Nat} (hF : 4200000000 ≤ F ∧ F < 10000000000) {path : AsPath}
    (hs : Shaped path) (u : Nat) :
    regexFind (classRegex u) (AsPath.render (#[AsSet.single F] ++ path)) =
      regexFind (classRegex u) path.render := by
  sorry

end FatTree.Paths.K4.Trial
