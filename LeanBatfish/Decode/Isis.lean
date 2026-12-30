import LeanBatfish.Decode.Core
import LeanBatfish.IR.Isis

/-!
# Decoding IS-IS configuration

The modeled subset: levels 1 and 2 with interface costs and active or passive interfaces,
and redistribution through an export policy. Overload and IS-IS-generated routes are
rejected. Authentication, hello and BFD timers, and wide-metric settings do not change the
routes Batfish computes, and are ignored.
-/

namespace LeanBatfish.Decode

open Lean ObjM

def isisInterfaceLevelSettings : Decoder IsisInterfaceLevelSettings := object do
  ignoreAll ["helloAuthenticationKey", "helloAuthenticationType", "helloInterval", "holdTime"]
  let mode ← req "mode" str
  let active ← match mode with
    | "active" => pure true
    | "passive" => pure false
    | m => DecodeM.unsupported s!"IS-IS interface mode {m}"
  pure { cost := ← opt "cost" nat, active }

def isisInterfaceSettings : Decoder IsisInterfaceSettings := object do
  ignoreAll ["bfdLivenessDetectionMinimumInterval", "bfdLivenessDetectionMultiplier",
    "isoAddress", "pointToPoint"]
  pure {
    level1 := ← opt "level1" isisInterfaceLevelSettings
    level2 := ← opt "level2" isisInterfaceLevelSettings }

/-- Whether a level of a process is enabled (`IsisLevelSettings`, whose only field,
`wideMetricsOnly`, does not change routes). -/
private def levelEnabled : Decoder Bool := fun j => pure (j != .null)

/-- The area and system ID of a NET address such as `49.0000.0000.0000.0050.00`: the last
field is the selector, the three before it the system ID, and the rest the area. -/
def isoAddress (s : String) : Option (String × String) :=
  let parts := s.splitOn "."
  if parts.length < 5 then none else
  let n := parts.length
  some (".".intercalate (parts.take (n - 4)), ".".intercalate ((parts.drop (n - 4)).take 3))

def isisProcess : Decoder IsisProcess := object do
  ignore "referenceBandwidth"
  gateEmpty "overload" "IS-IS overload"
  gateEmpty "generatedRoutes" "IS-IS-generated routes"
  let net ← req "netAddress" str
  let some (areaId, systemId) := isoAddress net
    | DecodeM.malformed s!"bad IS-IS NET address {net.quote}"
  pure {
    areaId, systemId
    level1 := ← dflt "level1" false levelEnabled
    level2 := ← dflt "level2" false levelEnabled
    exportPolicy := ← opt "exportPolicy" str }

end LeanBatfish.Decode
