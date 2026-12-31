# Notes

- start: Thu Dec 31 20:17:01 UTC 2026
- done: Thu Dec 31 20:18:37 UTC 2026 — ./check.sh passes ("Your solution is okay!").

## Approach
Computing `topology configs` outright is out of reach: it has about 110k peers and pairs every two of them.
So the proof never evaluates it.

- `solution/Check.lean`: `checkPair c d` is a Boolean test. It looks for a peer `i` of `c` and a peer `r` of `d` that
  point at each other (each one static, with its destination equal to the other's local address), that agree
  on having a tunnel interface, and that have different PeerIds, with both sessions protecting.
  `tunnelSetup_of_checkPair` proves that if `c, d ∈ configs` pass this test then
  `TunnelSetup configs c.hostname d.hostname` holds. The proof builds both edges by membership in the
  flatMap/filter/map that defines `topology`.
- `solution/Solution.lean`: `checkGw s l` says that some peer `(t, m)` in `peersOf s l` has `m = l`, `t ≠ s`
  and `t ∈ numbers sites`, and that `checkPair (innerGateway s l) (innerGateway t m)` holds.
  `native_decide` checks it for all 10000 gateways in about a second. The main theorem unfolds `innerNetworks`
  and `configs` membership and uses `innerGateway s l`'s hostname being `innerName s l` by rfl.

Everything is proved; nothing remains.
