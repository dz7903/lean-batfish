import LeanBatfish

/-! The company's network: the snapshot in `configs/`, as Batfish exported it to `export/`.
Defines `Company.snapshot`, with the devices' configurations in `Company.snapshot.configs` (see
`LeanBatfish.Model.Command`). -/

-- Reading a large snapshot needs these; they do not matter for proofs.
set_option maxRecDepth 100000000 in
set_option maxHeartbeats 0 in
set_option compiler.extract_closed false in
batfish_snapshot Company from "export"
