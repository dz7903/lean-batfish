# Notes

Thu Dec 31 03:56:34 UTC 2026: started 03:56 UTC; finished and checked.

**Answer:** the network does NOT have the property; `Company.no_same_level_tunnels` is proved in
`solution/Solution.lean` (`./check.sh` passes).

**Approach:** `innerNetworks` gives the network at site 2, level 3 the level `levels + 1`.
Every other network has level `l ≤ levels`, so no network at another site shares that level.
`SameLevelTunnels` needs such a partner (it implies `LevelsShared`), so it fails. The IPsec
tunnel semantics never come into it. No `native_decide` needed.

Nothing remains.
