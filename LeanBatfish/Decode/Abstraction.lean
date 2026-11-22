import Lean.Data.Json

/-!
# Abstracted features

The decoder rejects every feature outside the modeled subset. A snapshot may instead name,
in an `abstractions.json` file next to its export (a JSON array of names), features that it
*abstracts*: they are removed from Batfish's model before decoding, so the semantics leaves
them out. Each one is chosen because it does not touch the routing of the VRFs a study is
about; what it loses is stated below. Snapshots without the file are decoded strictly.

* `rib-groups`: Juniper rib groups (`appliedRibGroups` of a VRF, `appliedRibGroup` of a BGP
  neighbor), which copy a VRF's routes into other VRFs' tables (and into `inet.2`). The VRF's
  own tables are unchanged; the other VRFs miss the copied routes.
* `fib-export-policies`: Juniper forwarding-table export policies (`fibExportPolicy`), which
  decide which main-RIB routes are installed in the FIB, and how. Routing is unchanged; FIBs
  may differ.
* `vrrp`: VRRP groups of interfaces. Their virtual addresses are not owned by any router, so
  packets to them are not delivered.
* `additional-arp-ips`: addresses an interface answers ARP for without owning them.
* `inter-vrf-static-routes`: static routes whose next hop is in another VRF (`nextVrf`); they
  are left out.
-/

namespace LeanBatfish.Decode

open Lean

inductive Abstraction
  | ribGroups
  | fibExportPolicies
  | vrrp
  | additionalArpIps
  | interVrfStaticRoutes
  deriving DecidableEq, Inhabited, Repr

def Abstraction.names : List (String × Abstraction) :=
  [("rib-groups", .ribGroups), ("fib-export-policies", .fibExportPolicies), ("vrrp", .vrrp),
   ("additional-arp-ips", .additionalArpIps),
   ("inter-vrf-static-routes", .interVrfStaticRoutes)]

namespace Json'

/-- Apply `f` to field `k` of an object, if present. -/
def modify (j : Json) (k : String) (f : Json → Json) : Json :=
  match j.getObjVal? k with
  | .ok v => j.setObjVal! k (f v)
  | .error _ => j

/-- Apply `f` to every value of an object. -/
def mapValues (j : Json) (f : Json → Json) : Json :=
  match j with
  | .obj kvs => .obj (kvs.foldl (fun acc k v => acc.insert k (f v)) {})
  | _ => j

/-- Remove field `k` of an object. -/
def erase (j : Json) (k : String) : Json :=
  match j with
  | .obj kvs => .obj (kvs.erase k)
  | _ => j

end Json'

open Json' in
/-- Remove an abstracted feature from one node's configuration. -/
def Abstraction.apply (a : Abstraction) (config : Json) : Json :=
  match a with
  | .ribGroups => modify config "vrfs" (mapValues · fun vrf =>
      modify (erase vrf "appliedRibGroups") "bgpProcess" fun p =>
        modify p "neighbors" (mapValues · (erase · "appliedRibGroup")))
  | .fibExportPolicies => modify config "vrfs" (mapValues · (erase · "fibExportPolicy"))
  | .vrrp => modify config "interfaces" (mapValues · (erase · "vrrpGroups"))
  | .additionalArpIps => modify config "interfaces" (mapValues · (erase · "additionalArpIps"))
  | .interVrfStaticRoutes => modify config "vrfs" (mapValues · fun vrf =>
      modify vrf "staticRoutes" fun
        | .arr rs => .arr (rs.filter fun r => (r.getObjValD "nextVrf").isNull)
        | j => j)

end LeanBatfish.Decode
