import LeanBatfish

/-!
# The fat tree with 20 pods

The configurations in `configs/`, written by `experiments/fattree/generate.py 20`, as Batfish
models them (`export/`, written by `tools/export.py`).

Defines `FatTree.K20.snapshot`, `FatTree.K20.network` and `FatTree.K20.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
batfish_snapshot FatTree.K20 from "export"
