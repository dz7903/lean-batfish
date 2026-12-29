import LeanBatfish

/-!
# The network with 4 regions

The configurations in `configs/`, as Batfish models them (`export/`).

Defines `Company.Regions.K4.snapshot`, `Company.Regions.K4.network` and `Company.Regions.K4.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot Company.Regions.K4 from "export"
