import LeanBatfish

/-!
# The fat tree with 4 pods, assignment `light`

The configurations in `configs/`, written by
`experiments/tolerance/generate.py 4 --assignment light`, as Batfish models them
(`export/`, written by `tools/export.py`).

Defines `Tolerance.Light.K4.snapshot`, `Tolerance.Light.K4.network` and `Tolerance.Light.K4.converged` (see
`LeanBatfish.Model.Command`).
-/

set_option maxRecDepth 1000000 in
batfish_snapshot Tolerance.Light.K4 from "export"
