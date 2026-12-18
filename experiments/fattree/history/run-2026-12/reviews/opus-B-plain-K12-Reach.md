verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-plain-K12-Reach, 1334 lines).

- Eventual stability is concluded by `Proof.G.eventuallyStable` (Solution.lean), on
  `G : SystemCBGraph network.system (Quiet network) Bool {}` with targets `(v, true)` for every
  router; connectivity by `closure roots edges 10` checked with `native_decide` (`derived_ok`).
- The CB-graph is the argument: `false` (`QConn`: session next hops resolve, r0 in main at
  edge0_0) is a root at every router (`conn_update`); `true` (`QReach`: a dst route is selected,
  every selected one has |AS path| <= dist v) is a root at edge0_0 (`reach_root`) and a CB-edge
  over each session from a neighbor u with dist u + 1 = dist v, own [false] (`reach_edge`).
- No induction of its own toward stability: the only `induction` (Lemmas.lean:227) is over a
  list in the `localBest` fold.
- Invariant written by hand on attributes (`OK`: r0/y0 at edge0_0, else learned eBGP routes
  with a distance-consistent AS path `GoodPath`), plus `AllFwd`. `native_decide` checks
  configuration facts (router/link checks, AS-distance table, stepCheck, r0/y0), which
  RULES-b.md leaves free.
