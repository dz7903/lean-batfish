# Notes

- 2026-12-30 03:08 UTC start.

## Approach
Structural proof (the instance is too big for native_decide: ~10^6 gateways x 999 tunnels).
For inner network (i{s}-{l}, s, l) pick t = (if s = 1 then 2 else 1); show the edges
(i{s}-{l}, Tunnel{t}) -> (i{t}-{l}, Tunnel{s}) and its reverse are in `topology` with an
encrypting session. Uses `native_decide` only for injectivity of `toString` on Nat < 1001
(needed so `NameMap.find?` by "TO-<host>" finds the right policy, and the peer ids differ).

Observation: inner addresses collide (256 s + 4 l overflows the octet, e.g. innerAddress 2 1 =
innerAddress 1 65), so the topology has extra edges; harmless, the property is existential.

## Status
- 2026-12-30 03:11 UTC: complete. `Company.same_level_tunnels` proved; `./check.sh` reports
  "Your solution is okay!". Nothing remains.

## Structure (solution/Solution.lean)
- `toString_inj_bound` (native_decide), `innerName_inj`, `nameMap_find` (find? in a NameMap
  whose entries with that key all have the same value).
- `find_policy`: the IKE policy "TO-i{t}-{l}" of gateway i{s}-{l} is the one for peer t.
- `mem_peers`, `session_protects` (session computed symbolically; `decide +kernel` on the
  closed remainder after the key strings are seen to be equal, using min/max commutativity).
- `edge_mem`: the edge (i{s}-{l}, Tunnel{t}) -> (i{t}-{l}, Tunnel{s}) is in `topology`.
- `same_level_tunnels`: pairs site s with site t = (if s = 1 then 2 else 1).
