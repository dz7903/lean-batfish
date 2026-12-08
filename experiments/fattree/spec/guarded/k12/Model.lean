import LeanBatfish

/-!
# The fat tree with 12 pods, policy `guarded`

The configurations in `configs/`, written by
`experiments/fattree/generate.py 12 --policy guarded`, as Batfish models them (`export/`,
written by `tools/export.py`).

Defines `FatTree.Guarded.K12.snapshot`, `FatTree.Guarded.K12.network` and
`FatTree.Guarded.K12.converged` (see `LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.Guarded.K12 from "export"
