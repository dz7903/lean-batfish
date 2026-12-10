import LeanBatfish

/-!
# The fat tree with 4 pods, assignment `heavy`

The configurations in `configs/`, written by
`experiments/tolerance/generate.py 4 --assignment heavy`, as Batfish models them
(`export/`, written by `tools/export.py`).

Defines `Tolerance.Heavy.K4.snapshot`, `Tolerance.Heavy.K4.network` and `Tolerance.Heavy.K4.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot Tolerance.Heavy.K4 from "export"
