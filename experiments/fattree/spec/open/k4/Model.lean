import LeanBatfish

/-!
# The fat tree with 4 pods, policy `open`

The configurations in `configs/`, written by
`experiments/fattree/generate.py 4 --policy open`, as Batfish models them (`export/`,
written by `tools/export.py`).

Defines `FatTree.Open.K4.snapshot`, `FatTree.Open.K4.network` and
`FatTree.Open.K4.converged` (see `LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.Open.K4 from "export"
