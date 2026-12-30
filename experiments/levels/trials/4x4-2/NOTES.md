# Notes

date: Wed Dec 30 02:38:50 UTC 2026 — start

## Approach
- `tunnelSetupB` / `sameLevelTunnelsB`: Boolean versions of `TunnelSetup` / `SameLevelTunnels`
  (`Array.any` over `topology configs`, `List.all`/`List.any` over the inner networks).
- `tunnelSetupB_sound`, `sameLevelTunnelsB_sound`: the Boolean checks imply the propositions
  (short proofs using `Array.any_eq_true'`, `List.all_eq_true`, `List.any_eq_true`).
- `same_level_tunnels`: soundness applied to `sameLevelTunnelsB snapshot.configs innerNetworks = true`,
  proved with `native_decide`.

Sanity check run beforehand: each inner gateway `ix-l` has a tunnel set up with all three
gateways `iy-l` (y ≠ x) of the same level.

## Status
date: Wed Dec 30 02:39:29 UTC 2026 — fully proved; `./check.sh` reports "Your solution is okay!".
Nothing remains.
