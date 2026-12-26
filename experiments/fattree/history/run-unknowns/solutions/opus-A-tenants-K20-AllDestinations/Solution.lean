import experiments.fattree.spec.tenants.k20.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Main
import experiments.fattree.runs.trial.NetCheck
import experiments.fattree.runs.trial.Check0
import experiments.fattree.runs.trial.Check1
import experiments.fattree.runs.trial.Check2
import experiments.fattree.runs.trial.Check3
import experiments.fattree.runs.trial.Check4
import experiments.fattree.runs.trial.Check5
import experiments.fattree.runs.trial.Check6
import experiments.fattree.runs.trial.Check7
import experiments.fattree.runs.trial.Check8
import experiments.fattree.runs.trial.Check9
import experiments.fattree.runs.trial.Check10
import experiments.fattree.runs.trial.Check11
import experiments.fattree.runs.trial.Check12
import experiments.fattree.runs.trial.Check13
import experiments.fattree.runs.trial.Check14
import experiments.fattree.runs.trial.Check15

/-!
# Every edge router reaches every server subnet (20 pods)

`FatTree.Trial.dest_stable` proves the requirement for a destination from checks computed on the
network (`netCheck`, `destCheck`); `Check0` to `Check15` compute them for the 200 server subnets
with `native_decide`, and `NetCheck` the ones that do not depend on the destination.
-/

namespace FatTree.Tenants.K20

open LeanBatfish LeanBatfish.Model FatTree.Trial FatTree.Trial.K20

theorem checks_range {a len : Nat} {f : Nat → Bool} (h : ((List.range' a len).all f) = true)
    (j : Nat) (h1 : a ≤ j) (h2 : j < a + len) : f j = true :=
  List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem all_checks (j : Nat) (hj : j < 200) :
    destCheck network (serverSubnet (j / 10) (j % 10)) = true := by
  if h0 : j < 13 then exact checks_range check0 j (by omega) (by omega) else
  if h1 : j < 26 then exact checks_range check1 j (by omega) (by omega) else
  if h2 : j < 39 then exact checks_range check2 j (by omega) (by omega) else
  if h3 : j < 52 then exact checks_range check3 j (by omega) (by omega) else
  if h4 : j < 65 then exact checks_range check4 j (by omega) (by omega) else
  if h5 : j < 78 then exact checks_range check5 j (by omega) (by omega) else
  if h6 : j < 91 then exact checks_range check6 j (by omega) (by omega) else
  if h7 : j < 104 then exact checks_range check7 j (by omega) (by omega) else
  if h8 : j < 117 then exact checks_range check8 j (by omega) (by omega) else
  if h9 : j < 130 then exact checks_range check9 j (by omega) (by omega) else
  if h10 : j < 143 then exact checks_range check10 j (by omega) (by omega) else
  if h11 : j < 156 then exact checks_range check11 j (by omega) (by omega) else
  if h12 : j < 169 then exact checks_range check12 j (by omega) (by omega) else
  if h13 : j < 182 then exact checks_range check13 j (by omega) (by omega) else
  if h14 : j < 195 then exact checks_range check14 j (by omega) (by omega) else
  if h15 : j < 200 then exact checks_range check15 j (by omega) (by omega) else
  omega

theorem all_destinations (p x : Nat) (hp : p < 20) (hx : x < 10) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network (serverSubnet p x)) := by
  have h := all_checks (10 * p + x) (by omega)
  rw [show (10 * p + x) / 10 = p by omega, show (10 * p + x) % 10 = x by omega] at h
  unfold destCheck at h
  exact dest_stable net_ok h

end FatTree.Tenants.K20
