# NOTES — FatTree.Plain.K4.reach

Started: Wed Dec  9 16:31:12 UTC 2026
Done:    Wed Dec  9 16:53 UTC 2026 — `./check.sh trial plain 4 Reach`: audit ok, comparator
"Your solution is okay!". No sorry, no axioms beyond the permitted ones and native_decide's.

## Approach
1. **Safety (every time).** Each router `i` keeps the block `{dst}` in a finite universe
   `U i` (`KeepsBlock`, library `step_block`). `U` (`Defs.lean`) is computed as the closure
   of edge0_0's connected route under redistribution, export and import (frontier-based, ~4 s
   in the interpreter; 2..2720 routes per router). `blockRouterCheck` for every router is
   checked by `native_decide` (`BlockCheck.lean`). Updates never fail (`stepCheck`).
2. **Liveness, by BFS distance `dd` from edge0_0 (index 12).** `Good i x` (`Step.lean`):
   `x` selects a dst route in `U i`, of AS-path length ≤ `dd i` (any route at 12), that it
   exports (local route, or active in the main RIB), and every dst route of its `bgpBest` and
   main RIB has length ≤ `dd i`.
   - `good_step_12`: an update of edge0_0 whose own old main RIB came from an update selects
     its redistributed route `Lr` (it is a candidate via `localBest_key`/`evictSameSource`,
     and beats the only other route of `U 12`, the connected one, on weight).
   - `good_step_other`: an update of a router `j ≠ 12` reading Good neighbors at distance
     `dd j - 1` is Good: the neighbor's route gets through and resolves (`liveLink`), the
     surviving candidate from the same source is short (`bgpCandidates_from`, session
     remote addresses distinct, `shortLink`), and short routes dominate long ones in `U j`
     (`dominance`, `selectBgp_dominant`); the selected route is active (equal distance and
     metric for every dst route of `U j`).
   - `Main.lean`: invariants via `run_invariant_adm`; "eventually forever" from fairness
     (`Sched.lean`: `eventually_of_active`, `reads_recent`, `exists_forall_fin`); induction on
     the level `d` (all routers with `dd < d` are Good eventually forever); `dd ≤ 4`.

## Files
Defs (definitions + Bool checks), Checks / BlockCheck (native_decide), Helpers (semantic
lemmas), Sched (schedule lemmas), Step (one update), Main (runs), Solution.
