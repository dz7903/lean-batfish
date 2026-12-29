import experiments.fattree.runs.trial.Checks

/-! # Facts about the CB-edges, by computation -/

namespace FatTree.Paths.K4
open LeanBatfish LeanBatfish.Model FatTree FatTree.Paths.K4.Ana FatTree.Paths.K4.CommEval FatTree.Paths.K4.Xfer

/-- An AS path of class `t`, as the WAN may announce it. -/
def sample (t : Nat) : AsPath :=
  ((match t with
    | 1 => [64500, 64612] | 2 => [64500, 64712] | 3 => [64500, 3356, 100] | 4 => [64500, 6461]
    | 5 => [64500, 11537, 100] | 6 => [64500, 65301, 65302] | 7 => [64500, 65200, 100]
    | _ => [64500, 65400, 65400]).map AsSet.single).toArray

/-- What the AS-path lists of router `cfg` say of a path of class `t` (but the list of the fabric's
ASes, `FABRIC-AS`, which is not decided by the class). -/
def Ot (cfg : Configuration) (t : Nat) : Oracle :=
  ⟨fun n => if n == "FABRIC-AS" then none else
    (cfg.asPathAccessLists.find? n).bind fun l => (l.permits (sample t)).toOption,
   fun _ => none, fun _ => none⟩

def allTrue (o : Option (List Policy.Result)) : Bool := o.any fun L => L.all (·.value)

/-- What the proof needs of a CB-edge for class `t`. -/
def edgeCheck (t : Nat) (d : Fin network.size) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | none => false
  | some ru =>
    let cu := ru.config
    let cv := network.routers[d].config
    let s := l.session
    s.reverse.localEnd.af.capabilities.allowRemoteAsOut == .always &&
    !(upAses (depth d)).contains s.localAs && decide (4200000000 ≤ s.localAs) && s.localAs != s.remoteAs &&
    (match cu.routingPolicies.find? s.reverse.localEnd.af.exportPolicy with
      | some pe => Policy.callOk cu (Policy.defaultNames cu) policyFuel false pe &&
          allTrue (aCall cu (Ot cu t) Kall policyFuel pe)
      | none => false) &&
    (match s.localEnd.af.importPolicy.bind cv.routingPolicies.find? with
      | some pol => Policy.callOk cv (Policy.defaultNames cv) policyFuel false pol &&
          allTrue (aCall cv (Ot cv t) Kall policyFuel pol)
      | none => true)

theorem edgeCheck_all : ((List.range 8).map (· + 1)).all (fun t => (List.finRange network.size).all
    (fun d => network.routers[d].bgpLinks.all (fun l => !edgeB t d l || edgeCheck t d l))) = true := by
  native_decide

theorem edgeCheck_of {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) {d : Fin network.size} {l : BgpLink}
    (hl : l ∈ network.routers[d].bgpLinks) (he : edgeB t d l = true) : edgeCheck t d l = true := by
  have := List.all_eq_true.mp edgeCheck_all t (List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), by omega⟩)
  have := Array.all_eq_true'.mp (List.all_eq_true.mp this d (List.mem_finRange d)) l hl
  simpa [he] using this

end FatTree.Paths.K4

namespace FatTree.Paths.K4
open LeanBatfish LeanBatfish.Model FatTree FatTree.Paths.K4.Ana FatTree.Paths.K4.CommEval FatTree.Paths.K4.Xfer

/-- What a core knows of an announcement of the WAN in order. -/
def OW : Oracle :=
  ⟨fun n => if n == "FABRIC-AS" then some false else none,
   fun n => if n == "INTERNAL" then some false else none,
   fun n => if n == "FABRIC" then some false else none⟩

/-- What the proof needs of the sessions with the WAN. -/
def wanCheck (i : Fin network.size) : Bool :=
  let cv := network.routers[i].config
  if depth i.val != 0 then network.routers[i].externalPeers.isEmpty else
  network.routers[i].externalPeers.all fun e =>
    let s := e.2
    !Policy.useOutputAttributesFor cv && decide (4200000000 ≤ s.localAs) &&
    (match s.localEnd.af.importPolicy.bind cv.routingPolicies.find? with
      | some pol => Policy.callOk cv (Policy.defaultNames cv) policyFuel false pol &&
          (aCall cv O0 Kall policyFuel pol).isSome && allTrue (aCall cv OW Kall policyFuel pol)
      | none => false)

theorem wanCheck_all : (List.finRange network.size).all wanCheck = true := by native_decide

end FatTree.Paths.K4
