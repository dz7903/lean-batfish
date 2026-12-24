import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Wan

namespace FatTree.Open.K12.Sol

open LeanBatfish LeanBatfish.Model

def wanB (r : Router) : Bool :=
  r.externalPeers.all fun e =>
    match e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | some pol => deniesFirst r.config pol FatTree.dst
    | none => false

def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" ||
    match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false

theorem chk_step : network.stepCheck = true := by native_decide

theorem chk_block :
    network.routers.all (fun r => network.blockRouterCheck blk U (fun _ _ => #[]) r) = true := by
  native_decide

def allFin (n : Nat) (p : Fin n → Bool) : Bool := (List.finRange n).all p

theorem allFin_spec {n : Nat} {p : Fin n → Bool} (h : allFin n p = true) (i : Fin n) : p i = true := by
  unfold allFin at h
  exact List.all_eq_true.mp h i (List.mem_finRange i)


def idxOk (N : Network) : Bool := allFin N.size (fun i => N.routers[i].index == i.val)

theorem chk_index : idxOk network = true := by native_decide

theorem chk_wan : network.routers.all wanB = true := by native_decide

def originOk (N : Network) : Bool := allFin N.size (fun i => (U i).all (fun r => r.network != FatTree.dst || fromOriginB r))

theorem chk_origin : originOk network = true := by
  native_decide

end FatTree.Open.K12.Sol
