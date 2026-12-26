# NOTES — K20 external_route

- date: Fri Dec 25 13:04 UTC 2026 — start. Reading spec, CBGraph, Smt libraries.
- Explored: 4000 down-links (core→aggr, aggr→edge); closed tenant sets per link are one of
  [], [7], [5], [4,6], [8], [3,8], [5,7] (computed by evaluation in a scratch file, only to write a
  literal table). For every S (36 sets of 1–2 tenants) every edge router is reachable core→aggr→edge
  through open links, so the theorem looks true.
- Plan (CB-graph, block = (· == p)):
  * Interfaces P i r = A_tier(r) ∧ ∀ t∈1..8, tenant-t membership = (t ∈ S); A_core: ext, ¬down,
    ¬NO_EXPORT/ADV, no fabric AS token in rendered path (regex reFab); A_aggr: ext, down, ¬NO_*,
    no edge-AS token (reEdge); A_edge: ext, down.
  * One LinkTable (Defs.lean), labels: inv k (attributes), ten k t b (tenant t kept), del k C
    (delivery over a down-link closed to C, literal table Closed.lean). `link_classes` (Links.lean).
  * Q v false = next hops of v's sessions resolve in main; Q v true = a best route for p active in main.
    Roots: (v,false) all v; (core,true) own [false]. Edges: open down-links u→v, prem true, own [false].
  * Connectivity via chains (findChains + chainsOk, native_decide over the 37 tenant bit-vectors).
- First `link_classes` over one table of all 76000 (link, label) entries was killed (exit
  137, memory). Split into tables `tInv`, `tDel`, `tTen t` (Defs.lean); `Links.lean` now runs
  `tInv` alone to measure.
- WAN import condition (field `external` of `BgpBlockP`, cores only): `route_vc` on
  `Bgp.importRoute (configAt snapshot 200) s x` did not finish in 4 min (the kernel/simp unfold the
  500-config snapshot literal), and the session of an external peer is built by `Network.build`,
  which the kernel cannot evaluate, so it is not a literal. Not solved. Options: the staged
  residual (`resolveLink` + `import_sound`) needs a literal residual, which only the library's
  `link_residual` elaborator produces for `transfer` goals.
- `Solution.lean` assembles the proof: `SystemCBGraph` `graph`, conclusion by
  `SystemCBGraph.eventuallyStable`; proved: connectivity (`connected_targets`, chains checked by
  `native_decide` over the 44 tenant bit-vectors, `bitsOf_mem`), the requirement from the
  invariant and the targets' predicates (`requirement`), `edges_ne`. Left as `sorry`:
  `upd_ok` (invariant kept: `step_blockP` with `BlockRouterP` per router), `root_ok`, `edge_ok`.
- `link_classes` on `tInv` alone (8000 entries): 855 classes (ca 185, ac 34, ae 24, ea 612:
  the edges' export maps differ a lot), residuals in 1 s; many classes (from class 5 on, the
  first being edge→aggr) ended with the solver's `unknown` (timeout, default `crush.timeout`, 16
  solver processes at once on a loaded machine). Rerunning with `crush.timeout 60`
  (`Links.lean`; the earlier version is `Links.lean.wip`).
- Elaboration pitfall: any statement mentioning `network.routers[i]'h` with a proof term (or
  `Fin network.size` indexing) makes the elaborator unfold `network` (= `Network.ofSnapshot
  snapshot`) and hit max recursion; work with `network.routers[i]?` or keep `N` generic.

- 14:20 Found a second blocker for liveness: `Network.stepCheck network` is **false** (checked
  by `native_decide`/evaluation). `callOk` rejects every policy that matches a community list of
  several entries (e.g. `FROM-WAN` with `INTERNAL`, `FROM-AGGR5_0` with `BLOCK-AGGR5_0`,
  aggregation routers' `FROM-CORE42`, `FROM-EDGE0_0`), so `update_ok`/`step_ok` cannot show
  that updates succeed. The invariant does not need it (a failed update keeps the state:
  `Glue.upd_generic` handles both cases), but the CB-roots and CB-edges do: a router whose update
  failed keeps its old state, which need not satisfy the conclusion.
- Memory: the container has a 40 GB limit (`memory.limit_in_bytes`); `link_classes` on 8000
  entries uses most of it, so two runs at once are OOM-killed (exit 137). Run tables one by one.

- 14:45 `Solution.lean` builds (`lake build experiments.fattree.runs.trial.Solution`, ~2.5 min,
  mostly `chainsCheck_ok`) with 5 `sorry`s, listed below. `./audit.sh` flags only those.
- 14:50 `tInv` with the `v % 10` groups was OOM-killed even alone (40 GB container limit;
  `memory.max_usage_in_bytes` reached the limit). Split into `tInvCA`, `tInvAE`, `tInvUp`
  (`LinksInvCA/AE/Up.lean`), run one after the other.
- 14:55 The cores' `FROM-WAN` import by the interpreter path: its first three simp steps take
  seconds with the session's fields as hypotheses (`importPolicy = some "FROM-WAN"`, `localAs`,
  `isEbgp`), but the full pipeline (vcgen + simp + crush) did not finish within 10 minutes.

- 15:12 `LinksInvUp.lean` builds: the solver proves, for all 4000 up-links (aggregation→core,
  edge→aggregation, 646 classes, 100 s), that they carry nothing of the prefix from the
  sender's interface. `tInvCA`, `tInvAE` (down-links) with ids abstracted: 10 of 481 and 10 of
  223 classes time out at 300 s (id-abstracted classes of several links); rerun with
  `smt.classes.ids false` (one class per distinct residual): `tInvCA` took > 20 min and ~28 GB.

- 15:40 Stopped the `smt.classes.ids false` run of `tInvCA` (still running after 28 min,
  ~28 GB) to rebuild `Solution` within the budget. `Solution` builds (2.6 min) with the 5
  `sorry`s below; `./check.sh trial exits 20 ExternalRoute` stops at the audit on them.

## Status at the end (Fri Dec 25 15:44 UTC, `date`)

**Not proved.** `Solution.lean` states `FatTree.Exits.K20.external_route` and concludes it from
`SystemCBGraph.eventuallyStable` on the CB-graph `graph` (no other stability argument).

Proved, no `sorry` of their own:
- connectivity of every target (edge router, predicate `true`) for every set of one or two
  tenants: `connected_targets`, `bitsOf_mem`, `chainsCheck_ok` (`native_decide` on
  `chainsCheckIn network`: link-disjoint chain certificates found by the library's
  `findChains`, checked by `chainsOk`);
- the requirement from the invariant and the targets' predicates (`requirement`), `edges_ne`;
- the invariant `KeepsBlockP (blk p) (PI S v)` is kept by every update (`Inv.upd_ok`), **modulo**
  the `sorry` lemmas `tables_inv`, `tables_ten`, `wan_ok` of `Inv.lean`; built from
  `Glue.upd_generic` (a failed update keeps the state), `Glue.router_generic`
  (`BlockRouterP`), `Send.send_ok` (`send` from the link tables), `Checks.netCheck_ok` /
  `net_router` / `net_cfg` (structure, indices and configurations by `native_decide` and
  `config_eq_of_hostname`), `Fabric.fabricList_permits` (external prefixes are not in the
  cores' `FABRIC` list; bit facts by crush on `BitVec 32`).

Left as `sorry`:
1. `tables_inv`, `tables_ten` (Inv.lean): the link tables' conditions. Up-links are done by the
   solver (`LinksInvUp.lean` builds). With the literal
   communities and the unanchored regexes the solver proves most down-link classes (853/855
   of `tInv` in one run); some id-abstracted classes of several links time out, so
   `LinksInvCA/AE.lean` now turn id abstraction off (not finished: > 28 min, ~28 GB). What remains is
   running `link_classes` within the 40 GB memory limit (one table at a time, small tables:
   `LinksInvCA/AE/Up.lean`; `tTen 1..8`, `tDel` likewise) and stating `tables_inv` from the
   three smaller tables.
2. `wan_ok` (Inv.lean): the cores' import from the WAN. Blocked: the staged resolver does not
   support `FROM-WAN`'s community-list match (`Tree.unsupported "a community match expression"`),
   and `route_vc`'s interpreter path on `configAt snapshot 200` did not finish in 10 min: its
   first simp steps take seconds, but unfolding `CommunitySetMatchExpr.eval` of the `.acl`
   (fuel 255) hits max recursion; a lemma evaluating a two-line `.acl` of `hasCommunity (is c)`
   to `s.contains c1 || s.contains c2` would be needed first.
3. `root_ok`, `edge_ok` (Solution.lean): blocked by update failure. `Network.stepCheck network`
   is false: `callOk` (`csmOk`) rejects `CommunitySetMatchExpr.acl`, i.e. every
   `match community L` with a list `L` of several entries (`FROM-WAN`/`INTERNAL`,
   `FROM-AGGR5_0`/`BLOCK-AGGR5_0`, aggregation routers' `FROM-CORE42`, `FROM-EDGE0_0`, ...), so the
   library cannot show that updates succeed, and a router whose update fails keeps its state.
   A proof would need `csmOk` extended to `.acl` (its evaluation is a loop over lines that each
   evaluate without failing) and `callOk`/`process_ok` redone with it.

The theorem itself looks true: every edge router is reachable from the cores through down-links
open to S, for each of the 36 tenant sets (evaluation and `chainsCheck_ok`).

Files: `Closed.lean` (closed tenants per down-link, a literal), `Defs.lean` (interfaces, labels,
tables), `Glue.lean`, `Send.lean`, `Checks.lean`, `Fabric.lean`, `Graph.lean` (CB-graph data and
chain check), `Inv.lean`, `Solution.lean`; `LinksInvUp.lean` runs `link_classes` on the up-links (100 s, passes); `LinksInvCA/AE.lean.wip`,
`LinksDel.lean.wip` are the unfinished runs (renamed so that a plain `lake build` does not start
them together and exceed the memory limit). None is imported by `Solution`.
Fri Dec 25 15:43:05 UTC 2026
