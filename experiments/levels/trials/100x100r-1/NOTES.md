# Notes: Company.same_level_tunnels

Started: Thu Dec 31 20:09:57 UTC 2026

## Approach
Computing `topology configs` in full costs O(n²) over about 110k peer configurations, which is too slow.
So the proof builds the two edges for each gateway directly:
- `Check.lean`: `edgeOk c d j j'` is a Boolean check that peer configuration `j` of `c` and `j'` of `d`
  point at each other's addresses, are different peers, have the same tunnel-interface kind, and that both
  sessions protect. `witnessOk s l k` checks that the `k`-th entry of `peersOf s l` is at another site and
  the same level, and that `configs[idx s l]` and `configs[idx t m]` have the expected hostnames and a
  matching tunnel. `allOk` checks every `(s, l)`.
- `Sound.lean`: general lemmas (`mem_peers`, `mem_topology`, `tunnelSetup_of_edgeOk`) that turn
  `edgeOk = true` into `TunnelSetup`.
- `Solution.lean`: proves `allOk = true` by `native_decide` (about 1 s), then gets the theorem from it.

## Status
Fully proved. `./check.sh` passes: "Your solution is okay!".
Done: Thu Dec 31 20:11:35 UTC 2026
