import LeanBatfish

/-!
# The network with 12 regions

The configurations in `configs/`, as Batfish models them (`export/`).

Defines `Company.Regions.K12.snapshot`, `Company.Regions.K12.network` and `Company.Regions.K12.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
batfish_snapshot Company.Regions.K12 from "export"
