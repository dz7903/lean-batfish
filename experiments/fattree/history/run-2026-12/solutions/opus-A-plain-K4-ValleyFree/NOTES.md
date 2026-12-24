# NOTES — FatTree.Plain.K4.valley_free

- start: Wed Dec  9 18:50:35 UTC 2026

## Approach (19:05)
- Block analysis (`LeanBatfishLib/Lemmas/Model/Blocks.lean`): `Defs.lean` computes, by propagating
  export/import along all simple paths from edge0_0, the finite set `U i` of routes router `i`
  can ever hold for dst (≈18k routes in total, doubled by "phantom" main-RIB exports that the
  library check is conservative about). `blockRouterCheck` passes (native_decide) ⇒ invariant.
- A second block (link /31 prefixes) gives that next hops resolve after a router's first update.
- Stages by hop distance d(i) from edge0_0 (0..4): eventually forever, router i's best dst
  routes are all of AS-path length d(i) (set `S i`), with one selected and exported. Proof per
  router update: a shortest candidate exists (neighbor at d-1), every candidate is in U i with
  length ≥ d(i), shortest beats longer (prefCmp check) ⇒ `selectBgp_dominant`.
- Fair-schedule lemma `Eventually.lean/ev_update`: if all states read satisfy P eventually, Q
  holds eventually for router i.
- Edge routers: all routes of `S i` are valley-free (computed check).

## 19:11 milestone
- Whole proof (Eventually.lean, Helpers.lean, Proof.lean, Solution.lean) compiles with the three
  computed facts of Checks.lean (`chkGlobal`, `chkAll`, `chkVF`) temporarily `sorry`.
- Remaining: evaluate the checks (`native_decide`) — they must all be true and fast enough.

## 19:24 milestone
- Replaced the second block (link prefixes) — its closure under the library's conservative
  main-RIB export check would be ~1M routes — by an admin-distance argument: after an update the
  main RIB's best route for a link /31 has admin 0 (connected, distance 0), BGP candidates have
  distance ≥ 1 (`bgpCandidates_admin`), so it is a base route, which is forwarding.
- Checks split into ChecksG/A/B/C/D/V for parallel builds. Proof compiles with them stubbed;
  now building them for real (earlier eval of the per-router checks: all true, ~8 min).

## 19:28 DONE
- `./check.sh trial plain 4 ValleyFree`: "audit: ok", "Lean default kernel accepts the solution",
  "Your solution is okay!" (clean rebuild ≈ 1.5 min; the checks take ≤ 55 s each, in parallel).
- Files: Defs (computed sets and checks), Helpers (generic lemmas: exports, selectBgp
  uniqueness, localBest, valley-free check), Eventually (fair-schedule lemma), ChecksG/A/B/C/D/V
  + Checks (native_decide facts), Proof (per-router update lemmas), Solution (assembly).
- Nothing remains.
