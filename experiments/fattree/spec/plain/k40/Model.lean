import LeanBatfish

/-!
# The fat tree with 40 pods, policy `plain`

The configurations in `configs/`, written by
`experiments/fattree/generate.py 40 --policy plain`, as Batfish models them (`export/`,
written by `tools/export.py`).

Defines `FatTree.Plain.K40.snapshot`, `FatTree.Plain.K40.network` and
`FatTree.Plain.K40.converged` (see `LeanBatfish.Model.Command`).
-/

-- At this size the compiler's extraction of closed subterms from the snapshot had not finished
-- after 15 minutes (the whole build takes 5 without it); the snapshot is a closed term anyway.
set_option maxRecDepth 100000000 in
set_option maxHeartbeats 0 in
set_option compiler.extract_closed false in
batfish_snapshot FatTree.Plain.K40 from "export"
