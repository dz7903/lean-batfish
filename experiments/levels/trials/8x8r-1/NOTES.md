# Notes

- Start: Thu Dec 31 20:09:03 UTC 2026
- Thu Dec 31 20:12:38 UTC 2026: done — `./check.sh` reports "Your solution is okay!".

## Approach
- `solution/Check.lean`: `tunnelPairs configs` filters `topology configs` to the edges whose session
  protects, and keeps each edge `e` that has a reverse protecting edge `f`. The result is the pair of
  hosts `(g, h)`. `tunnelPairs_sound`: membership implies `TunnelSetup configs g h`.
  `checkSameLevel` is a Bool version of `SameLevelTunnels` that uses `tunnelPairs`.
  `checkSameLevel_sound` proves Bool → Prop.
- `solution/Solution.lean`: `checkSameLevel_sound (by native_decide)`.
- Sanity check: adding a fake gateway with no tunnels makes `native_decide` fail, so the check is
  really evaluated.
- Independent check from the text configs: every inner gateway has a mutual tunnel with matching
  pre-shared keys to a gateway of the same level at another site. All gateways use the same IKE and
  IPsec settings (AES-256, SHA, group 14, ESP AES-256 / SHA-256, PFS group 14).

## Status
Fully proved. No sorry, no axioms beyond those allowed.
