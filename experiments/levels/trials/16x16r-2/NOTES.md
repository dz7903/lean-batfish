# Notes

Start: Thu Dec 31 20:12:52 UTC 2026

## Approach
- `Check.lean`: Boolean checkers `tunnelB` (TunnelSetup over a precomputed topology) and
  `sameLevelB` (SameLevelTunnels, computing `topology` once), with soundness lemmas
  `tunnelB_sound` / `sameLevelB_sound` proved by unfolding `Array.any`/`List.all`/`List.any`.
- `Solution.lean`: `same_level_tunnels := sameLevelB_sound _ _ (by native_decide)`.

## Status
Fully proved; `./check.sh` reports "Your solution is okay!". Build of Solution takes ~10 s.

Thu Dec 31 20:13:28 UTC 2026: milestone — proof complete and checked.
