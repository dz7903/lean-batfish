import LeanBatfish.Decode.Isis
import LeanBatfish.Decode.Abstraction
import LeanBatfish.Semantics.Policy.Match

namespace Tests.Isis
open LeanBatfish Lean

/-! ## NET addresses -/

#guard Decode.isoAddress "49.0000.0000.0000.0050.00" == some ("49.0000", "0000.0000.0050")
#guard Decode.isoAddress "49.0001.1921.6800.1001.00" == some ("49.0001", "1921.6800.1001")
#guard Decode.isoAddress "49.00" == none

/-! ## AS-path ranges (`AsSetsMatchingRanges`) -/

private def path (asns : List Nat) : AsPath := asns.toArray.map AsSet.single

private def ranges (anchorStart anchorEnd : Bool) (rs : List (Nat × Nat)) (asns : List Nat) : Bool :=
  match AsPathMatchExpr.eval default 10 (.asSetsMatchingRanges anchorStart anchorEnd rs.toArray)
      (path asns) with
  | .ok b => b
  | .error _ => false

-- Juniper's `.* 64512-65535 .*`: a private AS anywhere.
#guard ranges false false [(64512, 65535)] [5050, 65001, 9]
#guard !ranges false false [(64512, 65535)] [5050, 9]
-- Anchored at the start or at the end, and consecutive ranges.
#guard ranges true false [(5050, 5050)] [5050, 9]
#guard !ranges true false [(9, 9)] [5050, 9]
#guard ranges false true [(9, 9)] [5050, 9]
#guard ranges false false [(5050, 5050), (9, 9)] [293, 5050, 9]
#guard !ranges false false [(9, 9), (5050, 5050)] [293, 5050, 9]
#guard !ranges true true [(5050, 5050)] [5050, 9]
#guard !ranges false false [(1, 2), (3, 4)] [1]

/-! ## Abstractions -/

private def node : Json := Json.mkObj [
  ("vrfs", Json.mkObj [("default", Json.mkObj [
    ("appliedRibGroups", Json.mkObj [("connected", "x")]),
    ("staticRoutes", Json.arr #[Json.mkObj [("nextVrf", "transit")], Json.mkObj [("network", "10.0.0.0/8")]])])]),
  ("interfaces", Json.mkObj [("ge-0/0/0", Json.mkObj [("vrrpGroups", Json.mkObj [("1", "g")])])])]

#guard ((Decode.Abstraction.ribGroups.apply node).getObjValD "vrfs" |>.getObjValD "default"
  |>.getObjValD "appliedRibGroups").isNull
#guard ((Decode.Abstraction.interVrfStaticRoutes.apply node).getObjValD "vrfs" |>.getObjValD "default"
  |>.getObjValD "staticRoutes") == Json.arr #[Json.mkObj [("network", "10.0.0.0/8")]]
#guard ((Decode.Abstraction.vrrp.apply node).getObjValD "interfaces" |>.getObjValD "ge-0/0/0"
  |>.getObjValD "vrrpGroups").isNull

end Tests.Isis
