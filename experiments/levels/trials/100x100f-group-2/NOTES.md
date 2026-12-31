# Notes
date: Thu Dec 31 04:01 UTC 2026 — start.
Answer: `no_same_level_tunnels` holds. `innerGroup 3 2 = "GROUP5"`; every other gateway's IKE
proposal uses GROUP14, so `ikeCompatible` fails and every session initiated by `i3-2` has no IKE
proposal, hence is not established; `i3-2` has no tunnel set up.

## Proof (solution/Solution.lean) — complete
- `mem_topology`: every topology edge's session is `session ic rc i r` for configs `ic`, `rc` in the
  network whose hostnames are the initiator's and responder's hosts.
- `matching_none`, `session_protects`: if no IKE proposal of `ic` is compatible with one of `rc`,
  the session does not protect.
- `native_decide` facts: `ike_incompatible` (i3-2's proposals vs every other config's),
  `gateway_i3_2` (only the site-3 network has gateway `i3-2`), `mem_i3_2`.
- `no_same_level_tunnels`: the network `i3-2` has no partner, because the partner's gateway is not `i3-2`.
date: Thu Dec 31 04:03 UTC 2026 — `./check.sh` passes ("Your solution is okay!"). Nothing remains.
