# Notes

date: Thu Dec 31 20:16:23 UTC 2026 — start was Thu Dec 31 20:15:48 UTC 2026

## Approach
- `tunnelB`: Boolean version of `TunnelSetup` over a precomputed `topology` (two nested `Array.any`).
  `tunnelB_sound` proves it implies `TunnelSetup`.
- `sameLevelB`: Boolean version of `SameLevelTunnels` (List.all / List.any); `sameLevelB_sound`.
- `same_level_tunnels` := `sameLevelB_sound _ _ (by native_decide)`. The topology is computed by
  the natively compiled LeanBatfish code, so the check takes well under a second.

## Status
DONE: fully proved. `lake build solution.Solution` and `./check.sh` both pass ("Your solution is okay!").
Every inner gateway has 2–3 same-level partners at other sites with protected tunnels in both directions.
