import experiments.fattree.runs.trial.Table
import experiments.fattree.spec.paths.k20.Model
import experiments.fattree.spec.Properties.External

/-!
# Every edge router reaches an external prefix (20 pods)

The generic theorem `FT.main`, with its checks computed on the network.
-/

namespace FT

open LeanBatfish LeanBatfish.Model

def bl0 : List Nat := belowL FatTree.Paths.K20.network 0
def bl1 : List Nat := belowL FatTree.Paths.K20.network 1
def bl2 : List Nat := belowL FatTree.Paths.K20.network 2

def blK20 : Nat → List Nat
  | 0 => bl0
  | 1 => bl1
  | _ => bl2

theorem blK20_ok : ∀ d, d ≤ 2 → blK20 d = belowL FatTree.Paths.K20.network d := by
  intro d hd
  match d, hd with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem table_ok : tabOK table = true := by native_decide

theorem presv_ok : presvCheck = true := by native_decide

theorem step_check : FatTree.Paths.K20.network.stepCheck = true := by native_decide

theorem routers_ok : (List.range 8).all (fun j => allRouterOKB FatTree.Paths.K20.network table (j + 1)) = true := by
  native_decide

theorem live_ok : (List.range 8).all (fun j => liveOKB FatTree.Paths.K20.network table (j + 1) blK20) = true := by
  native_decide

end FT

namespace FatTree.Paths.K20

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  have hr := (List.all_eq_true.mp FT.routers_ok) (t - 1) (List.mem_range.mpr (by omega))
  have hl := (List.all_eq_true.mp FT.live_ok) (t - 1) (List.mem_range.mpr (by omega))
  rw [show t - 1 + 1 = t by omega] at hr hl
  exact FT.main network p hp t FT.table FT.table_ok FT.presv_ok FT.step_check
    (FT.allRouterOK_of network FT.table t hr) (FT.liveOK_of network FT.table t FT.blK20 FT.blK20_ok hl)

end FatTree.Paths.K20
