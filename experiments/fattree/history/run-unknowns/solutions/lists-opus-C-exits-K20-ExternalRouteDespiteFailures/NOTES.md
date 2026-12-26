# Notes: FatTree.Exits.K20.external_route_despite_failures

- start: Sat Dec 26 01:04 UTC 2026
- 01:51 approach decided; 02:59 CB-graph proof complete given the solver's conditions
  (`Final.lean`); waiting on the last table (`TblPath`).

## Analysis
- `scripts/analyze.js` parses the configs: for every tenant set S (1 or 2 tenants) and edge
  router, counts aggregation groups i such that aggr_i→edge is open to S and some core of group i
  is open to aggr_i. Minimum is 4 at k=20, so 3 failures (links or missing announcements) are
  tolerated: the theorem is true. (k=4: minimum 2.)
- `scripts/gendata.js` writes `Data.lean`: the tenants each downward link is closed to (data
  only; the solver checks every use of it).

## Proof structure (modules)
- `Defs.lean`: interfaces as predicates on route attributes (`Rt`, `CoreA/CoreB`, `AggrA/AggrB`,
  `EdgeA`), labels `Lbl`, the links of the tables (`specs`).
- `Tbl*.lean`: `link_classes` (SMT solver) for every BGP link:
  - `TblB<t><b>` (16 tables): downward links keep routes in the receiver's interface and keep
    whether they carry tenant t's community (S is a variable, so the tenant bits are labels).
  - `TblPath`: core→aggregation links keep the edge routers' ASes off the path (label: the core's
    AS, so the solver compares literals; with abstracted AS numbers, 200 string disequalities
    timed out).
  - `TblDel`: downward links deliver a route carrying none of the link's closed tenants and whose
    path lacks the receiver's AS (the AS is in the label).
  - `TblUp`: upward links send nothing tagged 65000:1.
- `Defs2.lean`, `Wan.lean`: the cores' WAN imports, three residual programs (checked against all
  cores by `native_decide`), each proved by the solver (`staged_prepare` + `crush`) through
  `import_sound`.
- `Fabric.lean`: `FABRIC` permits no external prefix (bit vectors, by `crush`).
- `Base.lean`: structural facts by `native_decide` (topology, configurations = snapshot's,
  empty OSPF/IS-IS/aggregates, connected routes covering neighbors' addresses, ...).
- `Main.lean`: `send_vc`: from the tables, what a link carries stays in the receiver's interface.
- `Graph.lean`: invariant `KeepsBlockP (· == p) (Intf bs v) ∧ AllFwd`, `BlockRouterP` of every
  router (`step_blockP`, `step_fwd`), CB-roots (`base` everywhere, `route` at cores not in W) and
  CB-edges (`route` over downward links open to S), with their conditions.
- `Conn.lean`: connectivity despite failures: per (S, edge router) four chains core→aggr→edge with
  distinct cores and aggregation routers (`certOk`, `native_decide`); a failed link or missing
  announcement touches at most one chain (`exists_untouched` from the library), so one survives.
- `Final.lean`: the `SystemCBGraph` and `eventuallyStableExcept`; `Solution.lean` plugs in the
  solver's conditions.

## Findings / dead ends
- Numeric ∀-facts on AS paths time out once link_classes abstracts AS numbers; regex facts work
  for links but need a numeric→regex lemma at the WAN boundary (InOrder is numeric). Used ground
  `containsAs` facts over the 200 edge ASes (and 200 aggregation ASes for cores) instead.
- Per-link `link_vc` theorems are too slow (each evaluates the snapshot in the interpreter, and
  theorems elaborate sequentially).
- Building all tables takes ~25 min on 16 cores.

## Status (03:33)
- Built and checked: all modules except `TblPath` and `Solution` (which imports it): the 16 tenant
  tables, `TblDel`, `TblUp`, `Wan`, `Fabric`, `Base`, `Main`, `Graph`, `Conn`, `Final`
  (`Final.final` proves the theorem's statement from `LinksOk` and `WanOk`), and `Solution`'s
  `bitsOk`/`wanOk` were checked against the built modules.
- `TblPath` (1315 classes, labels = the core's AS) was still building at 03:33 (~290 CPU-min):
  each class carries 200 ground path facts. If it does not finish, the remaining step is only
  this table; a cheaper variant would restrict an aggregation router's path facts to the 10 edge
  ASes of its own pod (label: core AS and receiver's pod).
- `audit.sh` passes on the folder.

## Status (03:52, end of budget)
- `TblPath` still building (406 CPU-min, no error reported yet). `Solution.lean` is complete and
  states the theorem; it builds once `TblPath` does (`lake build
  experiments.fattree.runs.trial.Solution`). Not yet run: `./check.sh trial exits 20
  ExternalRouteDespiteFailures` (needs `Solution` built).
- Risk: if some `TblPath` class times out in the solver, the fix is the per-pod variant above.
- Hand-review note: a few `native_decide` checks in `Base.lean` look at the routers' base routes
  (connected/local routes of the configured interfaces): their networks lie in the fabric's blocks
  and cover the neighbors' addresses, and their flags. These are facts about the configured
  interfaces, not about routes the routing system computes.
