# Notes
- date: Thu Dec 31 03:58:57 UTC 2026 — start.
- Config diff: every inner gateway uses `crypto isakmp policy 10 ... group 14`, except `i3-2`,
  which uses `group 5`. So i3-2's IKE phase 1 should not be compatible with any peer:
  conjecture `no_same_level_tunnels` holds, with witness a = i3-2.
- date: Thu Dec 31 04:02:02 UTC 2026 — DONE. `Company.no_same_level_tunnels` proved in
  `solution/Solution.lean`; `./check.sh` reports "Your solution is okay!".
  Proof: `native_decide` shows every edge of `topology snapshot.configs` initiated by `i3-2`
  has `session.protects = false` (IKE phase 1 has no compatible proposal: group 5 vs 14).
  Then for a = ⟨"i3-2", 3, 2⟩ ∈ innerNetworks, any `TunnelSetup` witness `e` would have
  `e.initiator.host = "i3-2"` and `e.session.protects = true`, a contradiction.
  Nothing remains.
