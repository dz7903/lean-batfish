import experiments.fattree.runs.trial.CommEval
import experiments.fattree.runs.trial.Defs

/-! # Facts about the links, by computation -/

namespace FatTree.Paths.K4
open LeanBatfish LeanBatfish.Model FatTree FatTree.Paths.K4.Ana FatTree.Paths.K4.CommEval FatTree.Paths.K4.Xfer

/-- The communities the route maps add. -/
def Kall : List Community := [downTag, externalTag, .standard (UInt32.ofNat (65010 * 65536 + 0)),
  .standard (UInt32.ofNat (65010 * 65536 + 1)), .standard (UInt32.ofNat (65010 * 65536 + 3))]

theorem Kall_noExport : Bgp.noExport ∉ Kall := by decide
theorem Kall_noAdvertise : Bgp.noAdvertise ∉ Kall := by decide

/-- What the proof needs of a link `l` into router `d`. -/
def linkCheck (d : Fin network.size) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | none => false
  | some ru =>
    let cu := ru.config
    let cv := network.routers[d].config
    let s := l.session
    s.isEbgp && !Policy.useOutputAttributesFor cu && !Policy.useOutputAttributesFor cv &&
    (match cu.routingPolicies.find? s.reverse.localEnd.af.exportPolicy with
      | some pe => (aCall cu O0 Kall policyFuel pe).isSome
      | none => false) &&
    (match s.localEnd.af.importPolicy.bind cv.routingPolicies.find? with
      | some pol => (aCall cv O0 Kall policyFuel pol).isSome
      | none => true) &&
    s.reverse.localEnd.af.capabilities.sendCommunity &&
    (if isDown d l then (upAses (depth d)).contains s.remoteAs else
      depth l.sender == depth d + 1 &&
      (cu.communitySetMatchExprs.find? "DOWN").any (isHas · downTag) &&
      (match cu.routingPolicies.find? s.reverse.localEnd.af.exportPolicy with
        | some pe => (aCall cu OD Kall policyFuel pe).any (fun L => L.all (fun r => !r.value))
        | none => false))

theorem linkCheck_all : (List.finRange network.size).all
    (fun d => network.routers[d].bgpLinks.all (linkCheck d)) = true := by
  native_decide

theorem linkCheck_of {d : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[d].bgpLinks) :
    linkCheck d l = true :=
  Array.all_eq_true'.mp (List.all_eq_true.mp linkCheck_all d (List.mem_finRange d)) l hl

end FatTree.Paths.K4
