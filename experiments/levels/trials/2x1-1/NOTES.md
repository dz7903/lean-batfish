# Notes

Wed Dec 30 02:33:42 UTC 2026: start 02:33 UTC.

Approach: unfold `SameLevelTunnels` and `TunnelSetup`; the resulting proposition (bounded
quantifiers over the list `innerNetworks` and the array `topology snapshot.configs`, equalities of
`PeerId`s and `Bool`s) is decidable, so `native_decide` evaluates it with the compiled
LeanBatfish code.

Wed Dec 30 02:33:42 UTC 2026: proof complete; `./check.sh` reports "Your solution is okay!". Nothing remains.
