import LeanBatfish

/-!
# The fat tree with 4 pods, policy `plain`

The configurations in `configs/`, written by
`experiments/fattree/generate.py 4 --policy plain`, as Batfish models them (`export/`,
written by `tools/export.py`).

Defines `FatTree.Plain.K4.snapshot`, `FatTree.Plain.K4.network` and
`FatTree.Plain.K4.converged` (see `LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.Plain.K4 from "export"
