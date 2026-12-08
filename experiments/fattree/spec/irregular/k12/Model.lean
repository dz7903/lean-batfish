import LeanBatfish

/-!
# The fat tree with 12 pods, policy `irregular`

The configurations in `configs/`, written by
`experiments/fattree/generate.py 12 --policy irregular`, as Batfish models them (`export/`,
written by `tools/export.py`).

Defines `FatTree.Irregular.K12.snapshot`, `FatTree.Irregular.K12.network` and
`FatTree.Irregular.K12.converged` (see `LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot FatTree.Irregular.K12 from "export"
