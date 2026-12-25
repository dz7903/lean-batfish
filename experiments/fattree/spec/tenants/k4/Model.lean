import LeanBatfish

/-!
# The fat tree with 4 pods

The configurations in `configs/`, as Batfish models them (`export/`).

Defines `FatTree.Tenants.K4.snapshot`, `FatTree.Tenants.K4.network` and `FatTree.Tenants.K4.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.Tenants.K4 from "export"
