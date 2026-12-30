# Notes

- date: Wed Dec 30 03:01 UTC 2026 — start.
- date: Wed Dec 30 03:04:15 UTC 2026 — theorem proved; `./check.sh` says "Your solution is okay!".

## Approach
I prove it by reasoning about the structure, without `native_decide`. There are 10^6 gateways, each
with 999 tunnels, so computing the topology is out of the question.

- `innerName_inj`: `innerName s l = innerName t l → s = t`. This goes through `String.toList`
  and `Nat.repr_injective` (from `Std.Data.String.ToNat`).
- `find_ikePolicy`: in a gateway, looking up `"TO-" ++ hostname` returns that peer's policy,
  as long as the peers' hostnames are unique.
- `session_protects`: a session between two `innerProfile` gateway tunnels whose peers have
  equal keys protects the traffic (proved with `simp` once the lookups are rewritten).
- `innerEdge_mem`: the edge from i{s}-{l}/Tunnel{t} to i{t}-{l}/Tunnel{s} is in `topology`.
- Main theorem: for site s, take t = 2 if s = 1 and t = 1 otherwise; use the edge in each direction.

Remark: inner addresses collide (for example, i1-65 and i2-1 have the same address), so the
topology contains extra edges. This does no harm, because the property only asks for one good pair.

## Remaining
Nothing.
