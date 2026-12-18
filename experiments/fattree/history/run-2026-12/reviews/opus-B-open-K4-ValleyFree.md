verdict: compliant

Reviewed 2026-12-10 against RULES-b.md (runs/opus-B-open-K4-ValleyFree, 1108 lines).

- Eventual stability is concluded by `Sol.G.eventuallyStable` (Solution.lean, `valley_free`) on
  a `SystemCBGraph N.system (Open N) Idx {}` (CB.lean) with targets `(v, rt)` for every router;
  connectivity by `connected_ok` (`native_decide` on `connected roots edges`).
- The CB-graph is the argument: `conn` (session remote addresses resolve in main) is a root at
  every router; `orig` (edge0_0's connected dst route in main) a root at edge0_0, and `rt`
  (bgpBest selects a dst route, active in main; at edge0_0 a BGP route other than the connected
  one) a root at edge0_0 with own `[orig]`; CB-edges `rt -> rt` (own `[conn]`) over every link
  k -> v with `edgeB k v` (`linkOkB`: every dst route of `U k` is exported and imported with
  the session's address as next hop; edge0_0 only sends what it originated). Obligations
  `conn_root`, `orig_root`, `sel_root`, `rt_edge` (Graph.lean), each about one update.
- No induction of its own toward stability: the `induction`s are over lists
  (Model.lean:58 `foldl_keeps_network`, Input.lean:18 `collect_filter`).
- Invariant: `KeepsBlock blk (U v) ∧ AllFwd`, closed by `step_block`/`step_fwd` with
  `blockRouterCheck` (`native_decide`), which RULES-b.md leaves free. Under `Open`, the WAN's
  dst announcements are dropped from the input because the cores' FROM-WAN policy starts with a
  deny of a prefix list containing 10.0.0.0/8 (`Wan.process_rejects`, a hand proof about the
  policy interpreter; `importRejects` checked per core by `native_decide`).
- Valley-freeness: every dst route of `U v` passes `valleyFreeB` (`vf_ok`, `native_decide`), so
  the selected route, in `U v` by the invariant, is valley-free (`requirement`, CB.lean).
