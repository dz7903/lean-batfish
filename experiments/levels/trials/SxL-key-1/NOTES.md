# Notes

date: Thu Dec 31 03:56:43 UTC 2026 — start

## Answer
`Company.no_same_level_tunnels` holds: the network does NOT have `SameLevelTunnels`.

Reason: the inner gateway at site `s`, level `l` uses the pre-shared key `level{l}-{s}-{t}` toward
site `t`, while site `t` uses `level{l}-{t}-{s}` toward `s`. Both are `PRE_SHARED_KEY_UNENCRYPTED`, so
`keysMatch` compares the hashes, they differ, and no session from an inner gateway is established.
(The outer keys use `min`/`max` and do match; outer tunnels come up.) Checked first by evaluating
`topology (configs 3 2)`: every inner edge has `keyMatches = false`.

## Proof (fully proved, `./check.sh` passes, no native_decide)
- `solution/Lemmas.lean`
  - string lemmas: `Nat.toDigits 10` is injective, digits contain no `-`, a list split at a separator;
    hence `innerName_inj`, `outer_ne_inner`, `levelKey_inj` (the site in `level{l}-{s}-{t}`).
  - `topology_mem`: an edge comes from `session ic rc i r` with `ic, rc ∈ configs`, hosts = hostnames.
  - `session_keys`: `keyMatches = true` gives policies of `ic` and `rc` whose keys `keysMatch`.
  - `config_key`: every IKE policy of a config is on an outer gateway, or on inner gateway `(s,l)`
    with an unencrypted key `level{l}-{s}-{t}`.
- `solution/Solution.lean`: take `a = i1-1`; a tunnel to `b` (site `t ≠ 1`) needs matching keys
  from `i1-1` (site 1) and from a gateway named `innerName t _` (site `t`); equal keys force `1 = t`.

date: Thu Dec 31 04:00:36 UTC 2026 — done, `./check.sh`: "Your solution is okay!"
