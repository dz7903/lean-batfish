# Notes

## Approach
- `checkTunnels` (Bool): for each inner network `a`, some edge `e` of the IPsec topology whose
  session protects, with initiator host `a.gateway`, whose responder host is the gateway of an
  inner network `b` at another site and the same level, and some protecting edge `f` that is `e`
  reversed.
- `checkTunnels_sound`: `checkTunnels configs nets = true → SameLevelTunnels configs nets`
  (generic, proved by simp on `List.all/any`, `Array.any_eq_true'`, `Array.mem_filter`).
- `same_level_tunnels`: soundness + `native_decide` on the check for the company snapshot.

Exploration (outside solution/): the topology has 61200 edges, 4080 protecting; no inner network
fails the check.

## Status
- Fully proved; `./check.sh` reports "Your solution is okay!".
- Nothing remains.

## Log
- Wed Dec 30 02:34:10 UTC 2026: started.
- Wed Dec 30 02:36:15 UTC 2026: proof complete, check.sh passes.
