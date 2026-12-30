# Notes

Started: Wed Dec 30 02:39:30 UTC 2026

## Approach
- `tunnelB`: Boolean check of `TunnelSetup` over a precomputed `topology configs`
  (two nested `Array.any`); `tunnelB_sound` proves it implies `TunnelSetup`.
- `checkB`: `nets.all (nets.any ...)` with site/level tests and `tunnelB`;
  `checkB_sound` proves it implies `SameLevelTunnels`.
- `same_level_tunnels` := `checkB_sound _ _ (by native_decide)`.

## Status
Fully proved; `./check.sh` reports "Your solution is okay!".
(Exploration: the topology has 3528 edges; every inner gateway has a same-level tunnel.)

Wed Dec 30 02:40:28 UTC 2026 — done, check.sh passes.
