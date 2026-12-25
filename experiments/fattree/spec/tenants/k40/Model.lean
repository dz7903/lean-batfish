import LeanBatfish

/-!
# The fat tree with 40 pods

The configurations in `configs/`, as Batfish models them (`export/`).

Defines `FatTree.Tenants.K40.snapshot`, `FatTree.Tenants.K40.network` and `FatTree.Tenants.K40.converged` (see
`LeanBatfish.Model.Command`).
-/

-- At this size the compiler's extraction of closed subterms from the snapshot takes very long;
-- the snapshot is a closed term anyway.
set_option maxRecDepth 100000000 in
set_option maxHeartbeats 0 in
set_option compiler.extract_closed false in
batfish_snapshot FatTree.Tenants.K40 from "export"
