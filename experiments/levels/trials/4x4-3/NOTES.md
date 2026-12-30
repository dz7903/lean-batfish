# Notes

Wed Dec 30 02:43:59 UTC 2026 — start / finished.

## Approach
`SameLevelTunnels` unfolds (with `TunnelSetup`) to bounded quantifiers over the list
`innerNetworks` and the array `topology snapshot.configs`, all with `Decidable` instances from
core. So the proof is `unfold SameLevelTunnels TunnelSetup; native_decide`; the evaluation
runs in LeanBatfish's precompiled native code.

## Status
Fully proved. `./check.sh` reports "Your solution is okay!". Nothing remains.
