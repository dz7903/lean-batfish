import LeanBatfish

/-!
# The fat tree with 12 pods

The configurations in `configs/`, written by `experiments/fattree/generate.py 12`, as Batfish
models them (`export/`, written by `tools/export.py`).

Defines `FatTree.K12.snapshot`, `FatTree.K12.network` and `FatTree.K12.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.K12 from "export"
