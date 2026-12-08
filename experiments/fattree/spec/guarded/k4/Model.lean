import LeanBatfish

/-!
# The fat tree with 4 pods, policy `guarded`

The configurations in `configs/`, written by
`experiments/fattree/generate.py 4 --policy guarded`, as Batfish models them (`export/`,
written by `tools/export.py`).

Defines `FatTree.Guarded.K4.snapshot`, `FatTree.Guarded.K4.network` and
`FatTree.Guarded.K4.converged` (see `LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.Guarded.K4 from "export"
