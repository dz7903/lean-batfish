# Notes

Start: Wed Dec 30 02:33:57 UTC 2026

## Approach
- `tunnelB`: Boolean version of `TunnelSetup` over a precomputed `topology` array
  (any e, any f, with the same conditions); `tunnelB_sound` proves it implies `TunnelSetup`.
- `checkB`: Boolean version of `SameLevelTunnels` over `innerNetworks`, proved `= true`
  by `native_decide` (topology has 3528 edges; evaluation takes ~1s).
- `same_level_tunnels` follows from `checkB_true` by unfolding `List.all`/`List.any`.

## Status
Fully proved; `./check.sh` reports "Your solution is okay!".

Wed Dec 30 02:34:28 UTC 2026: done.
