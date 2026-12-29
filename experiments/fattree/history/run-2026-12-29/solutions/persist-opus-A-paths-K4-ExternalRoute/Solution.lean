import experiments.fattree.spec.paths.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Main

/-!
# Every edge router reaches an external prefix (4 pods): the proof

See `NOTES.md` for the approach; the proof is assembled in `Main.lean` (`FT.main_thm`).
-/

namespace FatTree.Paths.K4

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) :=
  FT.main_thm p hp t h1 h8

end FatTree.Paths.K4
