# Notes

Start: Thu Dec 31 04:05:29 UTC 2026

**Answer: `Company.same_level_tunnels` holds** (proved in full, `./check.sh` passes).

## Why
The only defect is `innerKey 3 2 1 = "level2-1-3-old"`: the key mismatch breaks just the
i1-2 ↔ i3-2 tunnel. Since there are at least 3 sites, every inner gateway at site s still has a working
same-level tunnel with site t = (1 if s = 2, else 2), which is never the pair {1, 3}.
Address overlaps (levels ≥ 65, huge site numbers) don't matter, because the proof only needs to exhibit edges.

## Proof (solution/Lemmas.lean)
- `find_map` / `find_policy`: looking up "TO-" ++ peer hostname in a gateway's IKE policies gives that peer's
  policy. This uses `innerName_inj`, built from `Nat.ofDigitChars_ten_toDigits`.
- `session_eq`: the session between two matching tunnels encrypts when the keys are equal.
- `mem_topology`: the explicit edge (Tunnel t of i{s}-{l} → Tunnel s of i{t}-{l}) is in `topology`.
- `tunnelSetup`, then the main theorem in Solution.lean.

Thu Dec 31 04:08:02 UTC 2026: finished, check.sh OK.
