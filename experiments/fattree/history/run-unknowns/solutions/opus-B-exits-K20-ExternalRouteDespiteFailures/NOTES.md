# NOTES — external_route_despite_failures, K20

- start: Fri Dec 25 17:23:42 UTC 2026

## Approach (plan)
- SystemCBGraph for `network`, depending on S and W: roots = cores not in W (WAN route),
  plus "connected routes in main" roots for each router (own predicates); edges = down-links
  core→aggr, aggr→edge that are open for the tenants S.
- Conclude with `SystemCBGraph.eventuallyStableExcept`; connectivity under F, W by a
  pigeonhole over 4 node-and-link-disjoint core→aggr→edge paths per edge router (computed).

## Milestone 1 (date: Fri Dec 25 17:59:25 UTC 2026)
- Files: `Graph.lean` (computed shape: tiers, links, representative routes `repRoute`,
  `crossRep`, open down-links `openLinks S`, roots/edges, path certificates), `Defs.lean`
  (Inv/Good/Q), `Connect.lean` (connectivity under failures: pigeonhole over ≥4 disjoint
  core→aggr→edge paths; a failed link or a core in W touches at most one; uses the library's
  `exists_untouched`), `Checks.lean` (native_decide: `allCerts_ok` (~1.5 min), `no_self`),
  `VCs.lean` (the verification conditions), `Solution.lean` (CB-graph `graph`, conclusion via
  `SystemCBGraph.eventuallyStableExcept`).
- PROVED: the whole assembly, the connectivity for every edge router, every S, F, W with
  |F|+|W| ≤ 3, and the requirement from Inv + Q.
- REMAINING (sorry): the four VCs in `VCs.lean`: `inv_update`, `conn_update`, `core_update`,
  `edge_update` (the semantics of one router's update; needs reasoning about routing policies
  on routes with unknown attributes).
- Evidence the theorem holds: running the policies on representative routes, the worst edge
  routers have exactly 4 aggregation routers with open paths (e.g. S=[3,7], edge6_7), each with
  ≥6 cores — 4 disjoint paths against ≤3 failures.

## Milestone 2 (date: see below)
- `Qsort.lean`: `Array.qsort` permutes its input (the core library has no lemma; its private
  helpers are *named* by small `elab` terms — they only build `mkConst` of existing core
  constants, nothing is added to the environment), hence `contains_ofArray`, `contains_union`.
- `Policy.lean`: a fragment of route maps (`Body`), an abstract verdict `absBody` reading the
  route's communities only through `contains`, and the soundness of the interpreter on it:
  `body_exec`, `process_rm` (route map used as import policy), `process_wrapper` (peer export
  policy calling the common policy and a route map). PROVED.
- `Parse.lean`: recognizers `rmBody`, `wrapperBody` with soundness; every BGP policy of the
  network is recognized (checked by #eval in scratch; to be turned into native_decide checks).
Fri Dec 25 18:16:57 UTC 2026

## Milestone 3
- `Links.lean`: per-link abstraction `absCross` (membership of the communities `Kc` before and
  after a link), `cross_safe` / `cross_live` (soundness both ways against `exportRoute` +
  `importRoute`), `absImport` / `import_abs` for the WAN. PROVED.
- `Prefixes.lean`: route-filter lists inside the fabric reject external prefixes. PROVED.
- `Facts.lean`: good routes ↔ `kap` membership. PROVED.
- `Checks.lean` (native_decide): `linksOk` (every link maps a good route of its sender to a good
  route one tier down, or refuses it), `routers_ok` (per-router configuration facts),
  `allCerts_ok`, `no_self`. NOTE: the library's `Network.stepCheck` is FALSE for this network
  (its `callOk` rejects community lists compiled as `acl`), so `update_ok` is unavailable.
- `VCs.lean`: `inv_update` PROVED (safety holds also when an update fails: the state is kept).
Fri Dec 25 18:43:08 UTC 2026

## Milestone 4
- `VCs.lean`: `conn_update`, `core_update`, `edge_update` PROVED (with `hasRoute_of_cand`,
  `main_in_best`), using one remaining lemma `step_ok'` (a router's update never fails), which
  is the ONLY `sorry` left. `Solution.lean` builds with it.
- Why `step_ok'` is not free: the library's `Network.stepCheck`/`update_ok` would give it, but
  `stepCheck` is false here (library `callOk` rejects `acl` community lists, which the BGP
  policies use). Plan: re-derive totality of the router step directly, using the fragment's
  `absBody` (always defined for these policies) for exports/imports, `callOk` for the
  redistribution policies, and the per-router facts (no OSPF/IS-IS/statics/aggregates/add-path).
Fri Dec 25 18:51:45 UTC 2026

## FINAL (date: Fri Dec 25 19:01 UTC 2026) — COMPLETE, no sorry
- `Total.lean`: `step_total` — every router update succeeds (BGP export/import policies total via
  the fragment, generalized with prefix-guard values `pv`; redistribution policies via `callOk`;
  aggregates empty; no OSPF/IS-IS/statics/generated/add-path), checked by `totalOk_all`.
  Gives `step_ok'`; all four VCs are now proved.
- `./check.sh trial exits 20 ExternalRouteDespiteFailures`: "Your solution is okay!" and
  "the proof uses a CB-graph" (via `SystemCBGraph.eventuallyStableExcept`). `audit.sh`: ok
  (lists the `msimp` macro and the four `elab` terms naming core quicksort's private helpers).

## Structure of the proof
- CB-graph (`Solution.graph`): predicates `conn` (main RIB resolves neighbor/peer addresses)
  and `route` (an active best path for p). Roots: `conn` at every router; `route` at cores not in
  W (needs own `conn`). Edges: down-links core→aggr, aggr→edge whose policies let a good route
  for S through (`openLinks S`, computed by the abstract evaluation `absCross`).
- Invariant: AllFwd ∧ every best path / main-RIB route for p is `Good` (bgp, not nonRouting, not
  generated, external tag, exactly the tenants S, down tag iff below core, no NO_EXPORT /
  NO_ADVERTISE, no AS of the router's tier or below on the path).
- Failures: connectivity of each edge router's `route` predicate avoiding `bothWays F`, with
  cores in W removed from the roots, by a pigeonhole over ≥4 router-disjoint
  core→aggr→edge paths (`certOk`, native_decide over all 72 tenant lists).
- Native computations: `allCerts_ok`, `linksOk_ok`, `routers_ok`, `totalOk_all`, `index_ok`,
  `no_self` (each a few seconds to ~1.5 min).
