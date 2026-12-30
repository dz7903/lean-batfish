# Notes: `Company.same_level_tunnels`

date: Wed Dec 30 03:03:38 UTC 2026 — start
date: Wed Dec 30 03:05:06 UTC 2026 — proof complete, `./check.sh` says "Your solution is okay!"

## Status
Fully proved. No `sorry`. Axioms: the standard ones plus the `native_decide` auxiliary axiom.

## Approach
The whole topology (10100 configs × 99 peers, quadratic pairing) is far too large to evaluate, so
the proof is structural and only uses evaluation for a small per-gateway check.

- `solution/Topology.lean` (general): `mem_peers`, `mem_topology` (an initiator/responder pair
  that passes the filter gives an edge of `topology`), and `tunnelSetup_of` (two peer configs
  that point at each other's addresses and whose sessions protect in both directions give
  `TunnelSetup`).
- `solution/Solution.lean`: the inner gateway (s, l) is paired with (partner s, l), where
  `partner s = if s = 1 then 2 else 1`. Membership in `configs`, in `innerNetworks`, and of the
  `Tunnel<t>` peer config are proved by hand with list lemmas. `check s l` (distinct hostnames,
  and both sessions protect) is checked for all 100 × 100 (s, l) with one `native_decide`
  (about 10 s in the interpreter).

## A note on the model
`innerAddress s l = 100.64.s.(4l+1)` overflows the last octet when l ≥ 64, so (s, l) and
(s+1, l-64) share an address. This adds extra topology edges but does not break the property:
`TunnelSetup` only needs one matching pair of edges to exist, and keys/policies still match
for the intended pair.
