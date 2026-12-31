# Notes

date: Thu Dec 31 04:04:48 UTC 2026 — start.

## Answer
`Company.no_same_level_tunnels` holds. The inner gateways' pre-shared keys are asymmetric:
gateway `i{s}-{l}` uses key `level{l}-{s}-{t}` toward site `t`, while the peer uses
`level{l}-{t}-{s}`. Both keys are `PRE_SHARED_KEY_UNENCRYPTED`, so `keysMatch` compares the
hashes, which differ (the site right after `level{l}-` differs), so no inner session is established.
Checked by `#eval` for sites=2, levels=1: inner edges have `keyMatches = false`.

## Proof (solution/Solution.lean), fully proved, no native_decide
- `session_keys`, `edge_keys`: generic. If an edge of `topology` protects, then the
  initiator's and the responder's configs (which are in `configs` and have the edge's hostnames) have
  IKE policies whose keys satisfy `keysMatch`.
- `innerName_inj`, `outerName_ne`, `key_inj`: string injectivity, via `Nat.toDigits`, which has
  no `-`, and `Nat.ofDigitChars_ten_toDigits`.
- `inner_policy_key`: every IKE policy of the config named `i{s}-{l}` has an unencrypted PSK
  with hash `level{l}-{s}-{t}`.
- Main: take the network at site 1, level 1. If the tunnel to some `b` were set up, the key hashes would be
  equal, which forces `b.site = 1`. That is a contradiction.

date: Thu Dec 31 04:07:12 UTC 2026 — done; `./check.sh` reports "Your solution is okay!".
