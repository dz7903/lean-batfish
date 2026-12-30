# Notes

date: Wed Dec 30 02:43:22 UTC 2026 (started 02:42:52 UTC)

## Approach
- Evaluated `topology snapshot.configs`: the inner gateways have tunnels i1-1<->i2-1 and i1-2<->i2-2
  (plus o1<->o2), each established both ways on ESP/AES_256_CBC. So the theorem is true.
- `solution/Solution.lean` defines Boolean versions `tunnelSetupB` / `sameLevelTunnelsB`, proves they
  imply `TunnelSetup` / `SameLevelTunnels` (via `Array.any_eq_true'`, `List.all_eq_true`,
  `List.any_eq_true`), and closes the goal with `native_decide` on the Boolean check.

## Status
- Fully proved; `./check.sh` reports "Your solution is okay!". Nothing remains.
