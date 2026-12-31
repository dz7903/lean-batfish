# Notes

Thu Dec 31 20:12:15 UTC 2026 — started 2026-12-31 20:11:52 UTC.

## Approach
- `tunnelB`: Boolean version of `TunnelSetup` (two nested `Array.any` over `topology configs`),
  proved sound (`tunnelB_sound`) via `Array.any_eq_true` / `Array.getElem_mem`.
- `checkB`: Boolean version of `SameLevelTunnels` over the list of inner networks, proved sound
  (`checkB_sound`).
- `same_level_tunnels` := `checkB_sound _ _ (by native_decide)`.

## Status
Fully proved; `./check.sh` reports "Your solution is okay!". Nothing remains.
