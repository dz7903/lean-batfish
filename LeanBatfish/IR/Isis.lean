import LeanBatfish.IR.Basic

/-!
# IS-IS configuration

The IS-IS parts of the IR: per-VRF processes with their levels, and per-interface settings
for each level. The modeled subset leaves out overload, IS-IS-generated routes and IPv6; the
decoder rejects them.
-/

namespace LeanBatfish

inductive IsisLevel
  | level1
  | level2
  deriving DecidableEq, Inhabited, Repr

/-- An interface's settings for one level (`IsisInterfaceLevelSettings`). -/
structure IsisInterfaceLevelSettings where
  /-- The metric of the interface; Batfish's default is 10. -/
  cost : Option Nat
  /-- `ACTIVE` mode: the interface forms adjacencies. In `PASSIVE` mode it only advertises
  its addresses (with metric 0). -/
  active : Bool
  deriving DecidableEq, Inhabited, Repr

/-- An interface's IS-IS settings (`IsisInterfaceSettings`): absent levels are not enabled on
the interface. -/
structure IsisInterfaceSettings where
  level1 : Option IsisInterfaceLevelSettings
  level2 : Option IsisInterfaceLevelSettings
  deriving DecidableEq, Inhabited, Repr

def IsisInterfaceSettings.level (s : IsisInterfaceSettings) :
    IsisLevel → Option IsisInterfaceLevelSettings
  | .level1 => s.level1
  | .level2 => s.level2

structure IsisProcess where
  /-- The area and system ID of the process's NET address. -/
  areaId : String
  systemId : String
  /-- The levels the process runs. -/
  level1 : Bool
  level2 : Bool
  /-- The policy deciding which main-RIB routes are redistributed into IS-IS. -/
  exportPolicy : Option String
  deriving Inhabited, Repr

def IsisProcess.runs (p : IsisProcess) : IsisLevel → Bool
  | .level1 => p.level1
  | .level2 => p.level2

end LeanBatfish
