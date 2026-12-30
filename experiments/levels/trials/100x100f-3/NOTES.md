# Notes: `Company.same_level_tunnels`

date: Wed Dec 30 03:06:59 UTC 2026 — start
date: Wed Dec 30 03:08:22 UTC 2026 — complete; `./check.sh` says "Your solution is okay!"

## Status
Fully proved, no sorry. Uses `native_decide` once (`Sol.all_good`).

## Approach
Computing `topology (configs 100 100)` directly is infeasible (~10^6 peer configs, quadratic
pairing), so the proof avoids evaluating it.

- `solution/Topo.lean`, `mem_topology`: a general lemma. If a static peer `i` of a config `ic` targets
  `dst`, and a peer `r` of a config `rc` has local address `dst` and the same tunnel-ness, and the hosts
  differ, then the edge `(ic.hostname/iname, rc.hostname/rname, session ic rc i r)` is in `topology`.
- `solution/Solution.lean`: for inner network (s, l), pair it with site `partner s` (2 if s = 1, else 1)
  at the same level. Membership of the gateways in `configs` and of the tunnel peer configs in the
  gateways is proved structurally (List membership lemmas). The remaining concrete facts (the partner is
  another site, the hostnames differ, and both sessions `protects`) are checked for all 100×100
  (s, l) with one `native_decide` (`all_good`), which takes about 10 s.

Note: inner addresses collide across sites (4l+1 > 255 for l ≥ 64). That adds extra edges to
the topology but does not matter, because `TunnelSetup` only needs the two edges between the intended
peer configs to exist.
