# Notes: `Company.same_level_tunnels`

date: Thu Dec 31 20:13:43 UTC 2026 — started.
date: Thu Dec 31 20:15:21 UTC 2026 — proof done; `./check.sh` says "Your solution is okay!".

## Status
Fully proved. No `sorry`, no axioms beyond `native_decide`'s auxiliary axiom.

## Approach
`topology configs` pairs about 110,000 peer configurations with each other (~10^10 candidate
pairs), so evaluating it is out of the question. Instead:

- `Check.lean`: `tunnelChk configs g h i1 k1 i2 k2` is a Boolean check on configurations
  `configs[i1]`, `configs[i2]` and their peer configurations `k1`, `k2`. It checks the hostnames,
  the address/tunnel-interface/peer-id filter used by `topology` in both directions, and that both
  sessions `protect`. `netChk a` searches the peers of inner network `a` (from `links.txt`) for a
  peer of the same level that lists `a` back, then calls `tunnelChk` at the computed indices.
- `Sound.lean`: `mem_peers`, `mem_topology` (an edge built from two members is in `topology`, by
  `Array.mem_flatMap/mem_filter/mem_map`), and `tunnelChk_sound : tunnelChk … = true → TunnelSetup …`.
- `Solution.lean`: `netChk_sound`, then `innerNetworks.all netChk = true` by `native_decide` (about
  1 s in the interpreter), and the theorem follows.

Sanity checks done during development: `netChk` holds for all 10,000 networks and fails for a
made-up gateway name.
