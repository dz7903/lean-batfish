import LeanBatfish

/-!
# The fat tree with 20 pods

The configurations in `configs/`, as Batfish models them (`export/`).

Defines `FatTree.Exits.K20.snapshot`, `FatTree.Exits.K20.network` and `FatTree.Exits.K20.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
batfish_snapshot FatTree.Exits.K20 from "export"
