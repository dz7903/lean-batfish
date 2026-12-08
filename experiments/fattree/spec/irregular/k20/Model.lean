import LeanBatfish

/-!
# The fat tree with 20 pods, policy `irregular`

The configurations in `configs/`, written by
`experiments/fattree/generate.py 20 --policy irregular`, as Batfish models them (`export/`,
written by `tools/export.py`).

Defines `FatTree.Irregular.K20.snapshot`, `FatTree.Irregular.K20.network` and
`FatTree.Irregular.K20.converged` (see `LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
batfish_snapshot FatTree.Irregular.K20 from "export"
