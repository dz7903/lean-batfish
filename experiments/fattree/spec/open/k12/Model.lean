import LeanBatfish

/-!
# The fat tree with 12 pods, policy `open`

The configurations in `configs/`, written by
`experiments/fattree/generate.py 12 --policy open`, as Batfish models them (`export/`,
written by `tools/export.py`).

Defines `FatTree.Open.K12.snapshot`, `FatTree.Open.K12.network` and
`FatTree.Open.K12.converged` (see `LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.Open.K12 from "export"
