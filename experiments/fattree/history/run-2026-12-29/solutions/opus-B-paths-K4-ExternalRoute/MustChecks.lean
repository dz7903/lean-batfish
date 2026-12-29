import experiments.fattree.runs.trial.MustAna
import experiments.fattree.runs.trial.EdgeChecks

/-! # Communities the route maps surely set, by computation -/

namespace FatTree.Paths.K4
open LeanBatfish LeanBatfish.Model FatTree FatTree.Paths.K4.Ana FatTree.Paths.K4.Xfer FatTree.Paths.K4.Must

/-- Every accepting result of the analysis has the flag set. -/
def mGood (o : Option FL) : Bool := o.any fun L => L.all fun x => !x.1.value || x.2

/-- Cores mark what they send down with `65000:1`. -/
def downCheck (d : Fin network.size) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | none => true
  | some ru =>
    depth l.sender != 0 || depth d.val != 1 ||
    (match ru.config.routingPolicies.find? l.session.reverse.localEnd.af.exportPolicy with
      | some pe => mGood (mCall ru.config O0 Kall downTag policyFuel false pe) &&
          mGood (mCall ru.config O0 Kall downTag policyFuel true pe)
      | none => false)

theorem downCheck_all : (List.finRange network.size).all
    (fun d => network.routers[d].bgpLinks.all (downCheck d)) = true := by
  native_decide

/-- Cores mark what they accept from the WAN with `65003:1`. -/
def wanMustCheck (i : Fin network.size) : Bool :=
  let cv := network.routers[i].config
  network.routers[i].externalPeers.all fun e =>
    match e.2.localEnd.af.importPolicy.bind cv.routingPolicies.find? with
    | some pol => mGood (mCall cv O0 Kall externalTag policyFuel false pol) &&
        mGood (mCall cv O0 Kall externalTag policyFuel true pol)
    | none => false

theorem wanMustCheck_all : (List.finRange network.size).all wanMustCheck = true := by native_decide

end FatTree.Paths.K4
