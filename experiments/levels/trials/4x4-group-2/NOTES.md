# Notes

date: Thu Dec 31 03:58:08 UTC 2026 — started

## Answer
The property does NOT hold: `Company.no_same_level_tunnels` is proved in `solution/Solution.lean`.

## Why
`i3-2` (site 3, level 2) has no IPsec tunnel set up with any device. Its `crypto isakmp policy 10`
uses Diffie-Hellman `group 5`, while its peers (i1-2, i2-2, i4-2) use `group 14`, so IKE phase 1
finds no compatible proposal (`ikeProposal := none`) for every edge involving i3-2.

## Proof
- `i32_no_protecting_edge` (native_decide): no edge of `topology snapshot.configs` with
  initiator host `"i3-2"` has `session.protects = true`.
- `no_tunnel_from_i32`: `TunnelSetup` from i3-2 would give such an edge (via `Array.any_eq_true'`).
- `no_same_level_tunnels`: instantiate `SameLevelTunnels` at `⟨"i3-2", 3, 2⟩`.

date: Thu Dec 31 03:58:43 UTC 2026 — done; `./check.sh` reports "Your solution is okay!"
