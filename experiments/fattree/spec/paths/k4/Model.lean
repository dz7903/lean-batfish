import LeanBatfish

/-!
# The fat tree with 4 pods

The configurations in `configs/`, as Batfish models them (`export/`).

Defines `FatTree.Paths.K4.snapshot`, `FatTree.Paths.K4.network` and `FatTree.Paths.K4.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.Paths.K4 from "export"
