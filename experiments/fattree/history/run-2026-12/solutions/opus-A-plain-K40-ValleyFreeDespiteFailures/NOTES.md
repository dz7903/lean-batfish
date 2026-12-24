# NOTES: FatTree.Plain.K40.valley_free_despite_failures

- date: Wed Dec 23 01:28:53 UTC 2026 (start)
- date: Wed Dec 23 01:45 UTC 2026 — computed checks pass by native_decide; export policy is the identity.
- date: Wed Dec 23 01:52 UTC 2026 — safety invariant proved (Step.lean: inv_update).
- date: Wed Dec 23 02:00 UTC 2026 — one update on a shortest path (Stage.lean: stage_update).
- date: Wed Dec 23 02:05 UTC 2026 — DONE. `Solution.lean` proves the theorem, no sorry;
  `./check.sh trial plain 40 ValleyFreeDespiteFailures` reports "Your solution is okay!".

## Approach

1. **Computed facts** (`Defs.lean`, `native_decide`): per router and per BGP session (eBGP,
   AS numbers, no import policy, export policy `if (call common) exitAccept else exitReject`,
   no communities sent, `allowas` always, advertise-inactive, no add-path, a connected base route
   for each session's next hop, distinct remote IPs), BFS distances `dist` to `edge0_0` along
   sessions (triangle inequality on every session), tiers of routers at distances 1, 2, 3,
   injectivity of AS numbers, `tierOfAs (asNum j) = tier j`, the routes `edge0_0` originates
   for 10.0.0.0/24, and for every edge router 20 link-disjoint shortest paths to `edge0_0`
   (`pathOf`, `pathsCheck`). `stepCheck`/`fwdRouterB` from the library.
2. **Export policy** (`PolicyId.lean`): the peer export policy accepts every route unchanged.
   `Transfer.lean`: shape of exported/imported routes (AS prepended, weight 0, LP 100, ...).
3. **Invariant** (`Inv.lean`, `Step.lean`): every BGP route for the destination at router i is,
   at `edge0_0`, one of its originated routes (empty AS path), and elsewhere a learned route
   whose AS path is the ASes of a walk i ~ j1 ~ ... ~ edge0_0 along sessions; main-RIB routes for
   the destination are base routes (edge0_0) or best BGP paths. `inv_update` + library
   `run_invariant_adm` give it at all times (`Dyn.inv_run`).
4. **Stage** (`Stage.lean`, `OStage.lean`): if a neighbor at distance d-1 holds best paths for the
   destination, all of AS-path length d-1, and the router's own main RIB resolves the session's
   next hop, then its update selects routes for the destination, all of length d (dominance in
   `selectBgp`, walk lower bound via `dist`). `edge0_0` selects its own route once its main RIB
   has the connected route.
5. **Dynamics** (`Dyn.lean`): eventually-forever properties propagate over fresh links
   (`eventually_of_updates`, `reads_eventually`), giving `ev_o`, `ev_step`.
6. **Failures** (`Paths.lean`): 19 failed links cannot hit all 20 link-disjoint paths
   (pigeonhole), so each edge router has an intact shortest path; `chain_ev` (Final.lean)
   propagates stages along it.
7. **Valley-freeness** (`Final.vf_of`): a walk route of length dist (2 in pod 0, 4 elsewhere)
   has tiers [0,1,0] or [0,1,2,1,0].

## Files
PolicyId, Defs, Transfer, Facts, Cands, Inv, Step, Stage, OStage, Dyn, Paths, Final, Solution.
Note: `Defs.lean` takes ~1 min to build (native_decide over the 2000-router model).

## Remaining
Nothing.
