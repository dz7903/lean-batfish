# Notes

Started: Thu Dec 31 20:09:03 UTC 2026

## Approach
- `protTopo`: the IPsec topology edges whose session protects (2800 of 29200 edges).
- `okA a`: a Boolean check. It looks for an edge `e` in `protTopo` that starts at `a.gateway` and
  ends at the gateway of an inner network `b` at another site with the same level, plus a
  reverse edge `f` in `protTopo`.
- `okA_sound`: `okA a = true` implies the existential in `SameLevelTunnels`. This is proved by hand
  by unfolding the `any`/`filter` membership lemmas.
- `all_ok`: `innerNetworks.all okA = true`, proved by `native_decide`.
- `same_level_tunnels` follows from these.

## Status
DONE: the theorem is fully proved. `./check.sh` reports "Your solution is okay!".
Thu Dec 31 20:09:54 UTC 2026: milestone — solution complete and checked.
