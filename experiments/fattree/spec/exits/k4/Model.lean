import LeanBatfish

/-!
# The fat tree with 4 pods

The configurations in `configs/`, as Batfish models them (`export/`).

Defines `FatTree.Exits.K4.snapshot`, `FatTree.Exits.K4.network` and `FatTree.Exits.K4.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.Exits.K4 from "export"
