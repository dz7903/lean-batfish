# Notes

- start: Thu Dec 31 04:04:38 UTC 2026
- Thu Dec 31 04:05:17 UTC 2026: done; `./check.sh` passes.

## Answer
The network does **not** have the property: `Company.no_same_level_tunnels` is proved.

## Why
The inner gateways' pre-shared keys are stored in plain text and the two ends disagree: for
example `i1-1` uses `key level1-1-2` towards `i2-1`, and `i2-1` uses `key level1-2-1`
towards `i1-1`. So `keysMatch` fails, no inner-gateway session is established, and only the
outer gateways (`o1`..`o4`) have sessions that protect.

## Proof
- `i1_1_no_protect` (`native_decide`): every edge of `topology snapshot.configs` whose
  initiator is `i1-1` has `session.protects = false`.
- So `TunnelSetup configs "i1-1" h` is false for every `h`, and `SameLevelTunnels` fails at
  the inner network `i1-1`.

Nothing remains.
