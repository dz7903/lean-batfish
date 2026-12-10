import LeanBatfish

/-!
# The fat tree with 20 pods, assignment `heavy`

The configurations in `configs/`, written by
`experiments/tolerance/generate.py 20 --assignment heavy`, as Batfish models them
(`export/`, written by `tools/export.py`).

Defines `Tolerance.Heavy.K20.snapshot`, `Tolerance.Heavy.K20.network` and `Tolerance.Heavy.K20.converged` (see
`LeanBatfish.Model.Command`).
-/

-- The compiler's extraction of closed subterms from a snapshot of this size takes minutes at
-- 12 pods and does not finish in 20 minutes at 20 pods (the whole build takes under a minute
-- without it); the snapshot is a closed term anyway.
set_option maxRecDepth 100000000 in
set_option maxHeartbeats 0 in
set_option compiler.extract_closed false in
batfish_snapshot Tolerance.Heavy.K20 from "export"
