# Notes: Company.same_level_tunnels

## Approach
- `levelsCheck` / `tunnelCheck` (in `Solution.lean`) are Boolean versions of
  `SameLevelTunnels` / `TunnelSetup`, run over `(topology configs).toList`.
- `tunnelCheck_sound` and `levelsCheck_sound` prove that when the check returns true, the property
  holds (proved with simp lemmas `List.any_eq_true`, `List.all_eq_true`, and `Array.mem_def`).
- The check on `snapshot.configs` / `innerNetworks` is discharged by `native_decide`. The
  topology has 180 edges. Each inner gateway has tunnels set up with the same-level gateways at
  all 3 other sites.

## Status
- Fully proved; `./check.sh` reports "Your solution is okay!".

## Log
- Started: Wed Dec 30 02:33:50 UTC 2026
- Done: Wed Dec 30 02:34:27 UTC 2026
