import LeanBatfish

/-!
# The fat tree with 12 pods, policy `plain`

The configurations in `configs/`, written by
`experiments/fattree/generate.py 12 --policy plain`, as Batfish models them (`export/`,
written by `tools/export.py`).

Defines `FatTree.Plain.K12.snapshot`, `FatTree.Plain.K12.network` and
`FatTree.Plain.K12.converged` (see `LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.Plain.K12 from "export"
