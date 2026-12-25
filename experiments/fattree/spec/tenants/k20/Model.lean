import LeanBatfish

/-!
# The fat tree with 20 pods

The configurations in `configs/`, as Batfish models them (`export/`).

Defines `FatTree.Tenants.K20.snapshot`, `FatTree.Tenants.K20.network` and `FatTree.Tenants.K20.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
batfish_snapshot FatTree.Tenants.K20 from "export"
