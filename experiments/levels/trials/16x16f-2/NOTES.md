# Notes

date: Wed Dec 30 03:03:19 UTC 2026  — started 2026-12-30 03:02 UTC

## Approach
- `solution/Check.lean`: Boolean checker `checkB` over the IPsec topology (`topology configs`,
  computed once, natively since it is in `LeanBatfish`), with soundness lemmas
  `tunnelB_sound` (Bool -> `TunnelSetup`) and `checkB_sound` (Bool -> `SameLevelTunnels`).
- `solution/Solution.lean`: `checkB_sound _ _ (by native_decide)`.

## Status
- Fully proved. `./check.sh` reports "Your solution is okay!" (build ~4 s).
- Nothing remains.
