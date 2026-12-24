import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Generic

/-!
# R. Every router reaches the destination (40 pods, policy `plain`)

The generic argument (`FatTreeReach.reach_of_check`, in `Generic.lean`) applied to the fat tree
with 40 pods: its check is evaluated by `native_decide`.
-/

namespace FatTree.Plain.K40.ReachProof

open LeanBatfish LeanBatfish.Model

/-- The distance from `edge0_0` of the router whose AS is `a`, by the fat tree's AS plan:
`edge0_0` (4200000200) at 0, the aggregation routers of pod 0 at 1, the other edge routers of
pod 0 and the cores at 2, the other aggregation routers at 3, the other edge routers at 4. -/
def fD (a : Nat) : Nat :=
  if a = 4200000200 then 0
  else if 4200100000 ≤ a then 2
  else if (a - 4200000000) / 1000 = 0 then (if (a - 4200000000) % 1000 < 200 then 1 else 2)
  else (if (a - 4200000000) % 1000 < 200 then 3 else 4)

/-- The index of `edge0_0`. -/
def origin : Nat := ((network.find? "edge0_0").map (·.val)).getD 0

/-- `edge0_0`'s connected route for the destination. -/
def conn : Route := ((network.routers[origin]!).base.find? (·.network == FatTree.dst)).get!

/-- What `edge0_0`'s redistribution policy makes of it. -/
def localRoute : Route :=
  let r := network.routers[origin]!
  match r.bgp with
  | none => conn
  | some p => match p.redistributionPolicy.bind r.config.routingPolicies.find? with
    | none => conn
    | some pol => match Bgp.redistribute r.config p pol .redistribute conn with
      | .ok (some L') => L'
      | _ => conn

theorem check : FatTreeReach.netOkB network fD origin conn localRoute 4 = true := by native_decide

theorem asn_origin : FatTreeReach.asn network origin = 4200000200 := by native_decide

theorem fD_zero (a : Nat) (h : fD a = 0) : a = FatTreeReach.asn network origin := by
  rw [asn_origin]
  unfold fD at h
  repeat' split at h
  all_goals first | assumption | (simp at h)

end FatTree.Plain.K40.ReachProof

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  FatTreeReach.reach_of_check ReachProof.check ReachProof.fD_zero

end FatTree.Plain.K40
