import experiments.fattree.runs.trial.Safe
import experiments.fattree.runs.trial.Pfx

/-! # Facts computed on the network -/

namespace FT

open LeanBatfish LeanBatfish.Model FatTree LeanBatfish.Reasoning

def baseHas (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => !b.nonRouting && b.network == Prefix.make ip b.network.len

def routerExtra (i : Nat) : Bool :=
  let r := N.routers[i]!
  fwdRouterB r && r.bgpLinks.all (fun l => l.session.reverse.advertiseInactive && baseHas r l.session.remoteIp) &&
  r.externalPeers.all (fun e => baseHas r e.1 && decide (4200000000 ≤ e.2.localAs)) &&
  (match r.config.routeFilterLists.find? "FABRIC" with | some l => onlyFabric l | none => true)

def extraOK : Bool :=
  N.stepCheck && (List.range 20).all routerExtra && (List.range 8).all (fun x => !caASes.contains (asOf (12 + x))) &&
  (List.range 20).all (fun i => decide (tierOf i = 0 → 4200000000 ≤ asOf i)) &&
  (List.range 20).all (fun i => (List.range 20).all fun k => decide (asOf i = asOf k → i = k))

theorem extraOK_true : extraOK = true := by native_decide

theorem liveOK_true : (List.range 8).all (fun t => netLive (t + 1)) = true := by native_decide

end FT
