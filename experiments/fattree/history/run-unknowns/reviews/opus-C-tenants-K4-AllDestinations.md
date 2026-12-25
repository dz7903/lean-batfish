verdict: compliant

Reviewed 2026-12-25 against RULES-b.md and RULES-c.md (2687 lines).

- CB-graph: `Dest.cbGraph : SystemCBGraph` per destination (Cb.lean:32), concluded by
  `eventuallyStable` in `main`. Predicates `ConnQ` (connected routes in the main RIB) and `DstQ` (a
  best BGP route for the destination); roots and edges by the routers' roles. No own induction
  toward stability.
- Symbolic interfaces: `KeepsBlockP (blk D) (PP D v)` (Graph.lean:214) with `PR`/`PB` (Defs.lean):
  AS-path rendering by a regex per role, `containsAs` facts, tenant communities, down community, no
  no-export/no-advertise. Written per destination (8 generated instances), not computed route lists.
- Solver: `link_classes` for every link of the 8 tables but two (`VcPX.lean`). The two links whose
  import policy uses a community list of several entries (core3 -> aggr1_1, aggr1_0 -> core0) by
  `route_vc` (`InstPX.lean`), with `eval_acl_pair` only rewriting the list to membership tests; the
  origination by `route_vc`.
- `native_decide` on structure: topology, sessions, policy names, which prefixes the routers' own
  connected routes cover, connectivity. No route a link carries.
- That two policies never fail is proved by unfolding the interpreter (`bad3`, `bad8`,
  Graph.lean:86): totality of updates, as the library's `stepCheck`, not a link condition.
