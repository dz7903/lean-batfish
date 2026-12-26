import experiments.fattree.runs.trial.Generic
import experiments.fattree.runs.trial.Checks.P0H0
import experiments.fattree.runs.trial.Checks.P0H1
import experiments.fattree.runs.trial.Checks.P1H0
import experiments.fattree.runs.trial.Checks.P1H1
import experiments.fattree.runs.trial.Checks.P2H0
import experiments.fattree.runs.trial.Checks.P2H1
import experiments.fattree.runs.trial.Checks.P3H0
import experiments.fattree.runs.trial.Checks.P3H1
import experiments.fattree.runs.trial.Checks.P4H0
import experiments.fattree.runs.trial.Checks.P4H1
import experiments.fattree.runs.trial.Checks.P5H0
import experiments.fattree.runs.trial.Checks.P5H1
import experiments.fattree.runs.trial.Checks.P6H0
import experiments.fattree.runs.trial.Checks.P6H1
import experiments.fattree.runs.trial.Checks.P7H0
import experiments.fattree.runs.trial.Checks.P7H1
import experiments.fattree.runs.trial.Checks.P8H0
import experiments.fattree.runs.trial.Checks.P8H1
import experiments.fattree.runs.trial.Checks.P9H0
import experiments.fattree.runs.trial.Checks.P9H1
import experiments.fattree.runs.trial.Checks.P10H0
import experiments.fattree.runs.trial.Checks.P10H1
import experiments.fattree.runs.trial.Checks.P11H0
import experiments.fattree.runs.trial.Checks.P11H1
import experiments.fattree.runs.trial.Checks.P12H0
import experiments.fattree.runs.trial.Checks.P12H1
import experiments.fattree.runs.trial.Checks.P13H0
import experiments.fattree.runs.trial.Checks.P13H1
import experiments.fattree.runs.trial.Checks.P14H0
import experiments.fattree.runs.trial.Checks.P14H1
import experiments.fattree.runs.trial.Checks.P15H0
import experiments.fattree.runs.trial.Checks.P15H1
import experiments.fattree.runs.trial.Checks.P16H0
import experiments.fattree.runs.trial.Checks.P16H1
import experiments.fattree.runs.trial.Checks.P17H0
import experiments.fattree.runs.trial.Checks.P17H1
import experiments.fattree.runs.trial.Checks.P18H0
import experiments.fattree.runs.trial.Checks.P18H1
import experiments.fattree.runs.trial.Checks.P19H0
import experiments.fattree.runs.trial.Checks.P19H1

/-!
# Every edge router reaches every server subnet (20 pods)

For each of the 200 destinations, `Checks/` proves by computation that its data
(`mkDest`) passes the checks `Dest.ok`; `Generic.reach` builds from them a converges-before
graph (`SystemCBGraph`) of the network and concludes with `SystemCBGraph.eventuallyStable`.
-/

namespace FatTree.Tenants.K20.Trial

theorem ok_all (p x : Nat) (hp : p < 20) (hx : x < 10) : (mkDest p x).ok = true := by
  match p, x, hp, hx with
  | 0, 0, _, _ => exact ok_0_0
  | 0, 1, _, _ => exact ok_0_1
  | 0, 2, _, _ => exact ok_0_2
  | 0, 3, _, _ => exact ok_0_3
  | 0, 4, _, _ => exact ok_0_4
  | 0, 5, _, _ => exact ok_0_5
  | 0, 6, _, _ => exact ok_0_6
  | 0, 7, _, _ => exact ok_0_7
  | 0, 8, _, _ => exact ok_0_8
  | 0, 9, _, _ => exact ok_0_9
  | 1, 0, _, _ => exact ok_1_0
  | 1, 1, _, _ => exact ok_1_1
  | 1, 2, _, _ => exact ok_1_2
  | 1, 3, _, _ => exact ok_1_3
  | 1, 4, _, _ => exact ok_1_4
  | 1, 5, _, _ => exact ok_1_5
  | 1, 6, _, _ => exact ok_1_6
  | 1, 7, _, _ => exact ok_1_7
  | 1, 8, _, _ => exact ok_1_8
  | 1, 9, _, _ => exact ok_1_9
  | 2, 0, _, _ => exact ok_2_0
  | 2, 1, _, _ => exact ok_2_1
  | 2, 2, _, _ => exact ok_2_2
  | 2, 3, _, _ => exact ok_2_3
  | 2, 4, _, _ => exact ok_2_4
  | 2, 5, _, _ => exact ok_2_5
  | 2, 6, _, _ => exact ok_2_6
  | 2, 7, _, _ => exact ok_2_7
  | 2, 8, _, _ => exact ok_2_8
  | 2, 9, _, _ => exact ok_2_9
  | 3, 0, _, _ => exact ok_3_0
  | 3, 1, _, _ => exact ok_3_1
  | 3, 2, _, _ => exact ok_3_2
  | 3, 3, _, _ => exact ok_3_3
  | 3, 4, _, _ => exact ok_3_4
  | 3, 5, _, _ => exact ok_3_5
  | 3, 6, _, _ => exact ok_3_6
  | 3, 7, _, _ => exact ok_3_7
  | 3, 8, _, _ => exact ok_3_8
  | 3, 9, _, _ => exact ok_3_9
  | 4, 0, _, _ => exact ok_4_0
  | 4, 1, _, _ => exact ok_4_1
  | 4, 2, _, _ => exact ok_4_2
  | 4, 3, _, _ => exact ok_4_3
  | 4, 4, _, _ => exact ok_4_4
  | 4, 5, _, _ => exact ok_4_5
  | 4, 6, _, _ => exact ok_4_6
  | 4, 7, _, _ => exact ok_4_7
  | 4, 8, _, _ => exact ok_4_8
  | 4, 9, _, _ => exact ok_4_9
  | 5, 0, _, _ => exact ok_5_0
  | 5, 1, _, _ => exact ok_5_1
  | 5, 2, _, _ => exact ok_5_2
  | 5, 3, _, _ => exact ok_5_3
  | 5, 4, _, _ => exact ok_5_4
  | 5, 5, _, _ => exact ok_5_5
  | 5, 6, _, _ => exact ok_5_6
  | 5, 7, _, _ => exact ok_5_7
  | 5, 8, _, _ => exact ok_5_8
  | 5, 9, _, _ => exact ok_5_9
  | 6, 0, _, _ => exact ok_6_0
  | 6, 1, _, _ => exact ok_6_1
  | 6, 2, _, _ => exact ok_6_2
  | 6, 3, _, _ => exact ok_6_3
  | 6, 4, _, _ => exact ok_6_4
  | 6, 5, _, _ => exact ok_6_5
  | 6, 6, _, _ => exact ok_6_6
  | 6, 7, _, _ => exact ok_6_7
  | 6, 8, _, _ => exact ok_6_8
  | 6, 9, _, _ => exact ok_6_9
  | 7, 0, _, _ => exact ok_7_0
  | 7, 1, _, _ => exact ok_7_1
  | 7, 2, _, _ => exact ok_7_2
  | 7, 3, _, _ => exact ok_7_3
  | 7, 4, _, _ => exact ok_7_4
  | 7, 5, _, _ => exact ok_7_5
  | 7, 6, _, _ => exact ok_7_6
  | 7, 7, _, _ => exact ok_7_7
  | 7, 8, _, _ => exact ok_7_8
  | 7, 9, _, _ => exact ok_7_9
  | 8, 0, _, _ => exact ok_8_0
  | 8, 1, _, _ => exact ok_8_1
  | 8, 2, _, _ => exact ok_8_2
  | 8, 3, _, _ => exact ok_8_3
  | 8, 4, _, _ => exact ok_8_4
  | 8, 5, _, _ => exact ok_8_5
  | 8, 6, _, _ => exact ok_8_6
  | 8, 7, _, _ => exact ok_8_7
  | 8, 8, _, _ => exact ok_8_8
  | 8, 9, _, _ => exact ok_8_9
  | 9, 0, _, _ => exact ok_9_0
  | 9, 1, _, _ => exact ok_9_1
  | 9, 2, _, _ => exact ok_9_2
  | 9, 3, _, _ => exact ok_9_3
  | 9, 4, _, _ => exact ok_9_4
  | 9, 5, _, _ => exact ok_9_5
  | 9, 6, _, _ => exact ok_9_6
  | 9, 7, _, _ => exact ok_9_7
  | 9, 8, _, _ => exact ok_9_8
  | 9, 9, _, _ => exact ok_9_9
  | 10, 0, _, _ => exact ok_10_0
  | 10, 1, _, _ => exact ok_10_1
  | 10, 2, _, _ => exact ok_10_2
  | 10, 3, _, _ => exact ok_10_3
  | 10, 4, _, _ => exact ok_10_4
  | 10, 5, _, _ => exact ok_10_5
  | 10, 6, _, _ => exact ok_10_6
  | 10, 7, _, _ => exact ok_10_7
  | 10, 8, _, _ => exact ok_10_8
  | 10, 9, _, _ => exact ok_10_9
  | 11, 0, _, _ => exact ok_11_0
  | 11, 1, _, _ => exact ok_11_1
  | 11, 2, _, _ => exact ok_11_2
  | 11, 3, _, _ => exact ok_11_3
  | 11, 4, _, _ => exact ok_11_4
  | 11, 5, _, _ => exact ok_11_5
  | 11, 6, _, _ => exact ok_11_6
  | 11, 7, _, _ => exact ok_11_7
  | 11, 8, _, _ => exact ok_11_8
  | 11, 9, _, _ => exact ok_11_9
  | 12, 0, _, _ => exact ok_12_0
  | 12, 1, _, _ => exact ok_12_1
  | 12, 2, _, _ => exact ok_12_2
  | 12, 3, _, _ => exact ok_12_3
  | 12, 4, _, _ => exact ok_12_4
  | 12, 5, _, _ => exact ok_12_5
  | 12, 6, _, _ => exact ok_12_6
  | 12, 7, _, _ => exact ok_12_7
  | 12, 8, _, _ => exact ok_12_8
  | 12, 9, _, _ => exact ok_12_9
  | 13, 0, _, _ => exact ok_13_0
  | 13, 1, _, _ => exact ok_13_1
  | 13, 2, _, _ => exact ok_13_2
  | 13, 3, _, _ => exact ok_13_3
  | 13, 4, _, _ => exact ok_13_4
  | 13, 5, _, _ => exact ok_13_5
  | 13, 6, _, _ => exact ok_13_6
  | 13, 7, _, _ => exact ok_13_7
  | 13, 8, _, _ => exact ok_13_8
  | 13, 9, _, _ => exact ok_13_9
  | 14, 0, _, _ => exact ok_14_0
  | 14, 1, _, _ => exact ok_14_1
  | 14, 2, _, _ => exact ok_14_2
  | 14, 3, _, _ => exact ok_14_3
  | 14, 4, _, _ => exact ok_14_4
  | 14, 5, _, _ => exact ok_14_5
  | 14, 6, _, _ => exact ok_14_6
  | 14, 7, _, _ => exact ok_14_7
  | 14, 8, _, _ => exact ok_14_8
  | 14, 9, _, _ => exact ok_14_9
  | 15, 0, _, _ => exact ok_15_0
  | 15, 1, _, _ => exact ok_15_1
  | 15, 2, _, _ => exact ok_15_2
  | 15, 3, _, _ => exact ok_15_3
  | 15, 4, _, _ => exact ok_15_4
  | 15, 5, _, _ => exact ok_15_5
  | 15, 6, _, _ => exact ok_15_6
  | 15, 7, _, _ => exact ok_15_7
  | 15, 8, _, _ => exact ok_15_8
  | 15, 9, _, _ => exact ok_15_9
  | 16, 0, _, _ => exact ok_16_0
  | 16, 1, _, _ => exact ok_16_1
  | 16, 2, _, _ => exact ok_16_2
  | 16, 3, _, _ => exact ok_16_3
  | 16, 4, _, _ => exact ok_16_4
  | 16, 5, _, _ => exact ok_16_5
  | 16, 6, _, _ => exact ok_16_6
  | 16, 7, _, _ => exact ok_16_7
  | 16, 8, _, _ => exact ok_16_8
  | 16, 9, _, _ => exact ok_16_9
  | 17, 0, _, _ => exact ok_17_0
  | 17, 1, _, _ => exact ok_17_1
  | 17, 2, _, _ => exact ok_17_2
  | 17, 3, _, _ => exact ok_17_3
  | 17, 4, _, _ => exact ok_17_4
  | 17, 5, _, _ => exact ok_17_5
  | 17, 6, _, _ => exact ok_17_6
  | 17, 7, _, _ => exact ok_17_7
  | 17, 8, _, _ => exact ok_17_8
  | 17, 9, _, _ => exact ok_17_9
  | 18, 0, _, _ => exact ok_18_0
  | 18, 1, _, _ => exact ok_18_1
  | 18, 2, _, _ => exact ok_18_2
  | 18, 3, _, _ => exact ok_18_3
  | 18, 4, _, _ => exact ok_18_4
  | 18, 5, _, _ => exact ok_18_5
  | 18, 6, _, _ => exact ok_18_6
  | 18, 7, _, _ => exact ok_18_7
  | 18, 8, _, _ => exact ok_18_8
  | 18, 9, _, _ => exact ok_18_9
  | 19, 0, _, _ => exact ok_19_0
  | 19, 1, _, _ => exact ok_19_1
  | 19, 2, _, _ => exact ok_19_2
  | 19, 3, _, _ => exact ok_19_3
  | 19, 4, _, _ => exact ok_19_4
  | 19, 5, _, _ => exact ok_19_5
  | 19, 6, _, _ => exact ok_19_6
  | 19, 7, _, _ => exact ok_19_7
  | 19, 8, _, _ => exact ok_19_8
  | 19, 9, _, _ => exact ok_19_9
  | p + 20, _, hp, _ => exact absurd hp (by omega)
  | 0, x + 10, _, hx => exact absurd hx (by omega)
  | 1, x + 10, _, hx => exact absurd hx (by omega)
  | 2, x + 10, _, hx => exact absurd hx (by omega)
  | 3, x + 10, _, hx => exact absurd hx (by omega)
  | 4, x + 10, _, hx => exact absurd hx (by omega)
  | 5, x + 10, _, hx => exact absurd hx (by omega)
  | 6, x + 10, _, hx => exact absurd hx (by omega)
  | 7, x + 10, _, hx => exact absurd hx (by omega)
  | 8, x + 10, _, hx => exact absurd hx (by omega)
  | 9, x + 10, _, hx => exact absurd hx (by omega)
  | 10, x + 10, _, hx => exact absurd hx (by omega)
  | 11, x + 10, _, hx => exact absurd hx (by omega)
  | 12, x + 10, _, hx => exact absurd hx (by omega)
  | 13, x + 10, _, hx => exact absurd hx (by omega)
  | 14, x + 10, _, hx => exact absurd hx (by omega)
  | 15, x + 10, _, hx => exact absurd hx (by omega)
  | 16, x + 10, _, hx => exact absurd hx (by omega)
  | 17, x + 10, _, hx => exact absurd hx (by omega)
  | 18, x + 10, _, hx => exact absurd hx (by omega)
  | 19, x + 10, _, hx => exact absurd hx (by omega)

end FatTree.Tenants.K20.Trial

namespace FatTree.Tenants.K20

open LeanBatfish LeanBatfish.Model

theorem all_destinations (p x : Nat) (hp : p < 20) (hx : x < 10) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network (serverSubnet p x)) :=
  Trial.reach (Trial.mkDest p x) (Trial.ok_all p x hp hx)

end FatTree.Tenants.K20
