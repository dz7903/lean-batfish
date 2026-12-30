# Notes

- date at start: Wed Dec 30 02:39:58 UTC 2026
- date at completion: Wed Dec 30 02:41:35 UTC 2026

## Status
`Company.same_level_tunnels` is fully proved in `solution/Solution.lean` (no sorry, no native_decide).
`./check.sh` reports "Your solution is okay!".

## Approach
For any number of levels, a symbolic proof (no evaluation over `levels`):
1. `session_protects`: for two `gateway`s with one peer each, naming each other, with equal keys and
   an encrypting profile, the session from one tunnel to the other protects (by `simp`, with
   hostnames/keys/addresses left abstract).
2. `mem_topology`: the edge between those two tunnel peer configs is in `topology cfgs` when
   both gateways are in `cfgs` (the filter condition holds since the destination is the responder's
   local address, and the tunnel names `Tunnel1`/`Tunnel2` differ).
3. `inner_setup`: so `TunnelSetup` holds between `i1-l` and `i2-l` (both directions).
4. Main theorem: case on the site (1 or 2), pick the same level at the other site.

Remark: `innerAddress` collides for levels >= 64 (and wraps mod 2^32), but that only adds extra
edges to the topology; the property is existential, so it still holds.
