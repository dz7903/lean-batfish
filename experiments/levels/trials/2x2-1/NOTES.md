# Notes

Wed Dec 30 02:33:19 UTC 2026 — started.

## Approach
`SameLevelTunnels` is a bounded statement: `∀ a ∈ list, ∃ b ∈ list, ...` with `TunnelSetup`
being `∃ e ∈ topology configs, ∃ f ∈ topology configs, <Bool/String equalities>`.
A `Decidable (TunnelSetup configs g h)` instance is obtained by unfolding and `infer_instance`
(core's bounded-exists instances over `Array`, `DecidableEq PeerId`, `Bool` equality).
Then `native_decide` evaluates the whole property on the compiled `Company.snapshot`.

The configs agree: i1-1 <-> i2-1 (level 1) and i1-2 <-> i2-2 (level 2) have matching
IKE/IPsec profiles with esp-aes 256 (encrypting).

## Status
Fully proved. `./check.sh` reports "Your solution is okay!".

Wed Dec 30 02:33:51 UTC 2026 — done.
