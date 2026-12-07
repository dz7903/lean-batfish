import LeanBatfish
import Lean.Elab.Deriving.ToExpr

/-!
# Instances for literal sessions

`ToExpr` writes a session out as a term (`literal_def`), and `DecidableEq` lets
`native_decide` check that a link of a network has that session.
-/

namespace LeanBatfish

deriving instance DecidableEq for AddressFamilyCapabilities
deriving instance DecidableEq for Ipv4UnicastAddressFamily
deriving instance DecidableEq for GeneratedRoute
deriving instance DecidableEq for BgpPeer
deriving instance DecidableEq for BgpAggregate
deriving instance DecidableEq for BgpProcess
deriving instance DecidableEq for Bgp.Endpoint
deriving instance DecidableEq for Bgp.Session

deriving instance DecidableEq for Regex

open Lean in
deriving instance ToExpr for CharClass
open Lean in
deriving instance ToExpr for Regex
open Lean in
deriving instance ToExpr for Bgp.Endpoint
open Lean in
deriving instance ToExpr for Bgp.Session

end LeanBatfish
