# Notes: `Company.same_level_tunnels`

Started: Wed Dec 30 02:40:46 UTC 2026
Done (proved, `./check.sh` passes): Wed Dec 30 02:44:01 UTC 2026

## Status
Fully proved in `solution/Solution.lean`: no `sorry`, no `native_decide`, and only the
standard axioms.

## Approach
The statement holds for every `sites ≥ 2`, so the proof is a general one, not evaluation.
For the inner network at site `s`, the witness is site `t = 2` if `s = 1`, else `t = 1`.

- `toString_inj` / `innerName_inj`: `Nat` → decimal string is injective, using core's
  `Nat.toList_repr` and `Nat.ofDigitChars_ten_toDigits`. This gives `innerName s 1 = innerName t 1 → s = t`.
- `find?_policy`: in gateway `s`, `NameMap.find?` on the IKE policies with key `"TO-i{t}-1"`
  returns the policy for peer `t`. Proved by induction on the peer list, using injectivity.
- `session_generic`: if two configurations have these policies, proposals and phase-2 policies,
  the session negotiated from `tun s t` to `tun t s` is established and encrypts (AES_256_CBC).
  The keys match because `min`/`max` are symmetric.
- `peer_mem`, `edge_mem`: membership of the peer configurations in `peers` and of the edge
  in `topology` (flatMap/filter/map membership lemmas from core).
- `tunnel_setup`: puts the two edges (s→t and t→s) together for `TunnelSetup`.

Note: when `sites` is huge, addresses wrap around modulo 2^32 and can collide. This only adds
edges to the topology, and the property asks only that some edge exists, so the proof
is unaffected.
