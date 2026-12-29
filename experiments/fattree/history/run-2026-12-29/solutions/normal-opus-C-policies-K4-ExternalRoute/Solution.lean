import Crush.Frontend.Tactic
import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Main
import experiments.fattree.runs.trial.Cases_1_1
import experiments.fattree.runs.trial.Cases_1_2
import experiments.fattree.runs.trial.Cases_1_3
import experiments.fattree.runs.trial.Cases_1_4
import experiments.fattree.runs.trial.Cases_2_1
import experiments.fattree.runs.trial.Cases_2_2
import experiments.fattree.runs.trial.Cases_2_3
import experiments.fattree.runs.trial.Cases_2_4
import experiments.fattree.runs.trial.Cases_3_1
import experiments.fattree.runs.trial.Cases_3_2
import experiments.fattree.runs.trial.Cases_3_3
import experiments.fattree.runs.trial.Cases_3_4
import experiments.fattree.runs.trial.Cases_4_1
import experiments.fattree.runs.trial.Cases_4_2
import experiments.fattree.runs.trial.Cases_4_3
import experiments.fattree.runs.trial.Cases_4_4

/-!
# Every branch router reaches an external prefix (4 regions)

The proof: in each of the 48 cases `(d, t, s)`, `case_stable` (`Main`), from the solver's conditions on
the links of the case (`Cases_d_t`, by `link_classes`), through `ReachSpec.eventuallyStable`, which
builds the converges-before graph (`PrefixProof`).
-/

namespace Company.Policies.K4.Sol

open LeanBatfish LeanBatfish.Model

theorem vc_all (d t s : Nat) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s)
    (hs3 : s ≤ 3) : VcOf (d, t, s) := by
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  have hs : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hd with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl
  exacts [table_1_1_1_ok, table_1_1_2_ok, table_1_1_3_ok, table_1_2_1_ok, table_1_2_2_ok, table_1_2_3_ok, table_1_3_1_ok, table_1_3_2_ok, table_1_3_3_ok, table_1_4_1_ok, table_1_4_2_ok, table_1_4_3_ok, table_2_1_1_ok, table_2_1_2_ok, table_2_1_3_ok, table_2_2_1_ok, table_2_2_2_ok, table_2_2_3_ok, table_2_3_1_ok, table_2_3_2_ok, table_2_3_3_ok, table_2_4_1_ok, table_2_4_2_ok, table_2_4_3_ok, table_3_1_1_ok, table_3_1_2_ok, table_3_1_3_ok, table_3_2_1_ok, table_3_2_2_ok, table_3_2_3_ok, table_3_3_1_ok, table_3_3_2_ok, table_3_3_3_ok, table_3_4_1_ok, table_3_4_2_ok, table_3_4_3_ok, table_4_1_1_ok, table_4_1_2_ok, table_4_1_3_ok, table_4_2_1_ok, table_4_2_2_ok, table_4_2_3_ok, table_4_3_1_ok, table_4_3_2_ok, table_4_3_3_ok, table_4_4_1_ok, table_4_4_2_ok, table_4_4_3_ok]

end Company.Policies.K4.Sol

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    network.system.EventuallyStable (Announced network p t s) network.init
      (External.Requirement network p t s) := by
  have hr := Sol.reach_all (d - 1) (by omega) (t - 1) (by omega) (s - 1) (by omega)
  rw [show d - 1 + 1 = d by omega, show t - 1 + 1 = t by omega, show s - 1 + 1 = s by omega] at hr
  exact Sol.case_stable p hp d t s hd (Sol.vc_all d t s hd1 hd4 ht1 ht4 hs1 hs3) hr

end Company.Policies.K4
