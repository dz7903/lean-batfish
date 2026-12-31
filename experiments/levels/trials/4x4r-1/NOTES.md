# Notes

start: Thu Dec 31 20:09:03 UTC 2026

## Approach
- `tunnelSetupB` / `sameLevelTunnelsB`: Boolean versions of `TunnelSetup` / `SameLevelTunnels`
  (searching `topology configs` with `Array.any`, and `innerNetworks` with `List.all/any`).
- `tunnelSetupB_sound`, `sameLevelTunnelsB_sound`: general soundness lemmas (Bool = true → Prop).
- `same_level_tunnels`: soundness + `native_decide` on `sameLevelTunnelsB snapshot.configs innerNetworks`.

Exploration showed every inner gateway has mutually protected tunnels to several same-level gateways
at other sites (e.g. i1-1 ↔ i2-1, i3-1, i4-1).

## Status
Fully proved; `./check.sh` reports "Your solution is okay!".

Thu Dec 31 20:09:45 UTC 2026: proof complete, check.sh passes.
