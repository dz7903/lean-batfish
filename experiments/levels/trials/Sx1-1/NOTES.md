# Notes

Started: Wed Dec 30 02:34:46 UTC 2026

## Approach
The statement holds for any number of sites, so it cannot be checked by `native_decide`. The proof is
by hand, in `solution/Solution.lean` (helper lemmas are in namespace `SolutionAux`):

- For the inner network at site `s` (level 1), its partner is site `t = if s = 1 then 2 else 1`.
- `innerName_inj`: `innerName` is injective, using `Nat.repr_injective` (from `Std.Data.String.ToNat`)
  and the cancellation laws for `String.append`.
- `find_map` / `find_policy`: `NameMap.find?` on the gateway's IKE policies returns the policy for that
  peer, because the keys `"TO-" ++ innerName t 1` are injective in `t`.
- `session_ok`: once those lookups are rewritten, the session computation only involves constants.
  The pre-shared key hashes match because `min`/`max` are symmetric, and the result is the encrypting
  ESP proposal.
- `edge_mem`: the explicit edge `edge sites s t` is in `topology (configs sites 1)`. Its responder passes
  the filter because the addresses are equal, both peers have tunnel interfaces, and the hostnames
  are different.
- `tunnel_setup` uses the edges for (s,t) and (t,s); the main theorem follows from it.

## Status
Fully proved. `./check.sh` reports "Your solution is okay!". No sorry, no axioms, and no native_decide.

Wed Dec 30 02:37:45 UTC 2026 — finished, check.sh passes.
