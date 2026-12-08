import LeanBatfish

/-!
# The fat tree with 4 pods

The configurations in `configs/`, written by `experiments/fattree/generate.py 4`, as Batfish
models them (`export/`, written by `tools/export.py`).

Defines `FatTree.K4.snapshot`, `FatTree.K4.network` and `FatTree.K4.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.K4 from "export"
