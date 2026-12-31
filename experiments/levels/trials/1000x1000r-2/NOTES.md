# Notes: Company.same_level_tunnels

date: Thu Dec 31 20:13:52 UTC 2026 — start

## Approach
`Ipsec.topology` is quadratic in the ~11M peer configurations, so it is never evaluated.
Instead:

- `Generic.lean`: `checkPair c d` is a Boolean check that looks only at two configurations:
  some peer config `i` of `c` and `r` of `d` pass topology's pairing filter both ways, and both
  sessions protect. `tunnelSetup_of_checkPair`: if `c, d ∈ configs` and `checkPair c d` holds,
  then `TunnelSetup configs c.hostname d.hostname`. This is proved by unfolding membership in
  `peers` and `topology`.
- `Check.lean`: `gatewayOk s l` looks for a peer `(t, l)` in `peersOf s l` with `t ≠ s`,
  `1 ≤ t ≤ sites`, and `checkPair (innerGateway s l) (innerGateway t l)`. `allOk` checks this for
  every site and level.
- `Solution.lean`: `allOk = true` by `native_decide` (about 75 s in the interpreter), and then
  the theorem follows with membership lemmas for `configs` and `innerNetworks`.

## Status
date: Thu Dec 31 20:19 UTC 2026 — fully proved; `./check.sh` prints "Your solution is okay!".
Nothing remains.
