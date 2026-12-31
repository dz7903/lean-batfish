# Notes

Start: Thu Dec 31 04:03:31 UTC 2026

## Answer
The network does **not** have the property: `Company.no_same_level_tunnels` is proved.

## Approach
In `spec/Model.lean`, `innerGroup 3 2 = "GROUP5"`, while every other gateway uses "GROUP14" in its IKE
proposal. `ikeCompatible` needs equal Diffie–Hellman groups, so no IKE proposal is agreed between
`i3-2` and any other level-2 inner gateway. As a result, `i3-2` has no tunnel set up, and `SameLevelTunnels` fails.

Counterexample: `sites = 3`, `levels = 2`. Proof: specialize the hypothesis to 3, 2, unfold
`SameLevelTunnels`/`TunnelSetup` so the instance is decidable, then `native_decide`.

## Status
Done; `./check.sh` says "Your solution is okay!" (Thu Dec 31 04:03:52 UTC 2026)
