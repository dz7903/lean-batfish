import experiments.fattree.spec.paths.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Draft

/-!
# Every edge router reaches an external prefix (4 pods)

The proof is assembled in `Draft.lean` from the modules of this folder. It still depends on the
four regular-expression facts of `Facts.lean`, which are not proved (see `NOTES.md`).
-/

namespace FatTree.Paths.K4

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) :=
  Trial.external_route p hp t h1 h8

end FatTree.Paths.K4
