import Crush.Frontend.Tactic
import experiments.fattree.spec.tenants.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Inst00
import experiments.fattree.runs.trial.Inst01
import experiments.fattree.runs.trial.Inst10
import experiments.fattree.runs.trial.Inst11
import experiments.fattree.runs.trial.Inst20
import experiments.fattree.runs.trial.Inst21
import experiments.fattree.runs.trial.Inst30
import experiments.fattree.runs.trial.Inst31

/-!
# Every edge router reaches every server subnet (4 pods)

For each of the 8 destinations, `Sol.main_<p><x>` concludes from the destination's CB-graph
(`Sol.Dest.cbGraph`, through `SystemCBGraph.eventuallyStable`). See `NOTES.md`.
-/

namespace FatTree.Tenants.K4

open LeanBatfish LeanBatfish.Model

theorem all_destinations (p x : Nat) (hp : p < 4) (hx : x < 2) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network (serverSubnet p x)) := by
  match p, x, hp, hx with
  | 0, 0, _, _ => exact Sol.main_00
  | 0, 1, _, _ => exact Sol.main_01
  | 1, 0, _, _ => exact Sol.main_10
  | 1, 1, _, _ => exact Sol.main_11
  | 2, 0, _, _ => exact Sol.main_20
  | 2, 1, _, _ => exact Sol.main_21
  | 3, 0, _, _ => exact Sol.main_30
  | 3, 1, _, _ => exact Sol.main_31

end FatTree.Tenants.K4
