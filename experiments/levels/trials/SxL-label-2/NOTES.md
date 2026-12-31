# Notes

- Started: Thu Dec 31 04:04:14 UTC 2026
- Answer: the property does NOT hold. Proved `Company.no_same_level_tunnels` in `solution/Solution.lean`.

## Approach
In `innerNetworks`, the network at site 2, level 3 (gateway `i2-3`) is labelled level
`levels + 1`. Every other network has level `l ≤ levels`, so the only network with level
`levels + 1` is that one, at site 2. `SameLevelTunnels` needs a network at another site with
the same level, and none exists. (This is really a `LevelsShared` failure.) The proof never
looks at the IPsec configurations or uses `native_decide`. It only uses list membership and `omega`.

## Status
- Complete: `./check.sh` reports "Your solution is okay!"
- Thu Dec 31 04:04:30 UTC 2026: done
