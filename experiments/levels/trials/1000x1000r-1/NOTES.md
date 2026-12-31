# Notes: Company.same_level_tunnels

date: Thu Dec 31 20:10:07 UTC 2026 — start

## Approach
The full IPsec topology (about 11M peer configurations, filtered pairwise) is far too large to compute,
so the proof splits into generic lemmas and one finite check:

- `mem_topology`: if `pi` (a peer config of `c`) and `pr` (one of `d`) are in `configs`, the hostnames differ,
  and `tunnelOk c d pi pr` holds (static with destination = `pr`'s local address, same tunnel-ness,
  session protects), then the edge `pi → pr` is in `topology configs`.
- `tunnelSetup_of_pairOk`: `pairOk c d` (some pair of peer configs is `tunnelOk` in both directions) gives
  `TunnelSetup`.
- `check` (Bool, proved by `native_decide`, ~75 s): for every site/level `(s, l)` some entry `(t, m)` of
  `peersOf s l` has `t ≠ s`, `m = l`, `1 ≤ t ≤ 1000`, and `pairOk (innerGateway s l) (innerGateway t m)`.
  Sessions are computed by the compiled LeanBatfish `session`, only for the candidate gateway pairs.
- `same_level_tunnels`: unfold `innerNetworks`, take the witness from `check`, and show membership in
  `configs`/`innerNetworks`.

## Status
date: Thu Dec 31 20:14:34 UTC 2026 — fully proved; `./check.sh` reports "Your solution is okay!".
Nothing remains.
