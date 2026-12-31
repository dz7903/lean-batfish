# Notes

- Start: Thu Dec 31 20:16:17 UTC 2026

## Approach
Reflection. `checkB` (Bool) checks `SameLevelTunnels` over the topology computed once:
`tunnelB topo g h` searches with `Array.any` for an edge e (g→h, protects) and an edge f
that reverses e (protects). `tunnelB_sound` / `checkB_sound` prove that the Bool check
implies the Prop: the `any` witnesses are array elements, so `Array.getElem_mem` applies.
`checkB_true` is proved by `native_decide`. `topology` is native code, from the precompiled
LeanBatfish library.

## Status
Done. The theorem is proved and `./check.sh` reports "Your solution is okay!".
Sanity check, from a scratch file outside the solution: the topology has 6792 edges and 696
of them protect. A false variant (all sites set to 0) is rejected by native_decide.

- Done: Thu Dec 31 20:16:49 UTC 2026
