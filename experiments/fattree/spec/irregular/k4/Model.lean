import LeanBatfish

/-!
# The fat tree with 4 pods, policy `irregular`

The configurations in `configs/`, written by
`experiments/fattree/generate.py 4 --policy irregular`, as Batfish models them (`export/`,
written by `tools/export.py`).

Defines `FatTree.Irregular.K4.snapshot`, `FatTree.Irregular.K4.network` and
`FatTree.Irregular.K4.converged` (see `LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.Irregular.K4 from "export"
