# Notes
- start: Wed Dec 30 03:04:41 UTC 2026
Approach: structural proof for general `sites ≥ 2` (topology over 10^6 configs is too big to compute).
For inner gateway (s,l) pick t = (if s = 1 then 2 else 1); show both directed edges between
Tunnel t on i{s}-{l} and Tunnel s on i{t}-{l} are in `topology`, and the sessions protect.
Name lookups (`NameMap.find?`) resolved with injectivity of `Nat.repr` (Std `Nat.repr_injective`).

## Status: DONE
- `./check.sh`: "Your solution is okay!" — date: Wed Dec 30 03:07:45 UTC 2026
Proof outline (solution/Solution.lean, namespace Company.Aux):
- `innerName_inj`, `to_inj`: names injective in the site (same level), via String.toList and Std's `Nat.repr_injective`.
- `find_map`: `NameMap.find?` on a mapped list with an injective key returns the expected value.
- `mem_topology`: sufficient conditions for an edge to be in `topology`.
- `session_protects`: the session between Tunnel t on i{s}-{l} and Tunnel s on i{t}-{l} encrypts
  (keys equal since min/max are symmetric).
- `general`: theorem for any `sites ≥ 2`, any `levels`; instantiated at 1000 1000. No native_decide used.
Remark: inner addresses collide (256s+4l+1 for l > 63), which adds extra edges to the topology
but does not affect the existence of the needed ones.
