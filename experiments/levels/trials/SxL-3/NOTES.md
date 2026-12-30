# Notes

date: Wed Dec 30 02:46:56 UTC 2026 — started.

## Approach
A symbolic proof that works for any `sites` and `levels`. It uses no `native_decide`, because the
statement is parametric. For the inner network (s, l), pick t = (if s = 1 then 2 else 1); t is
another site because sites ≥ 2. Then show:

- `innerName_inj`: `i{s}-{l}` is injective in s. The proof cancels the common suffix on
  `String.toList` and then uses `Nat.repr_injective` from `Std.Data.String.ToNat`.
- `find_map`: `NameMap.find?` on a mapped list whose keys are unique at the target returns
  that entry. With `policy_find`, this means gateway (s,l) finds `TO-i{t}-{l}` = `ikePolicy`
  for peer t.
- `session_protects`: the session from `Tunnel{t}` on (s,l) to `Tunnel{s}` on (t,l) is
  established and encrypts. The keys are equal because min and max are symmetric, and the
  rest is concrete, so `simp` handles it.
- `peer_mem` and `edge_mem`: both directed edges are in `topology`. The responder's local
  address equals the initiator's destination, the peer IDs differ (by host-name injectivity),
  and both peers are tunnels.

Address collisions (for l ≥ 64 or large s, the UInt32 addresses can coincide) only add extra
edges to the topology, so they don't affect the proof.

## Status
date: Wed Dec 30 02:49:24 UTC 2026 — fully proved; `./check.sh` reports "Your solution is okay!".
