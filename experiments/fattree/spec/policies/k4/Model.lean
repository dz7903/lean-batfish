import LeanBatfish

/-!
# The network with 4 regions

The configurations in `configs/`, as Batfish models them (`export/`).

Defines `Company.Policies.K4.snapshot`, `Company.Policies.K4.network` and `Company.Policies.K4.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot Company.Policies.K4 from "export"
