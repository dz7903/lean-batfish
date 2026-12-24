# NOTES — FatTree.Guarded.K12.valley_free

- 2026-12-18 06:22 start (date run at start).
- 07:07 interfaces, link table, link classes, render lemma, structural checks written.
- 07:39 all modules compile; 07:41 `./check.sh trial guarded 12 ValleyFree` passes
  (audit ok, comparator ok, CB-graph found, solver used).
- 07:43 connectivity switched to the library's computed `closure` (one `native_decide`);
  check passes again.
- 07:51 clean rebuild from an empty build folder: `./check.sh trial guarded 12 ValleyFree`
  passes (8.5 min, mostly the solver in `Links`).

## Status

**Proved.** `FatTree.Guarded.K12.valley_free` in `Solution.lean`, no `sorry`, axioms
`propext`, `Quot.sound`, `Classical.choice`, `Crush.crushSorry` and `native_decide`'s.

## Approach

A `SystemCBGraph` on `network.system` (`CB.lean`, `graph`), conclusion from
`SystemCBGraph.eventuallyStable`.

- **Invariant** (`Inv.lean`): `KeepsBlockP block (P v)` with `block = (· == dst)` and
  `P v = Iface (roleOf v)`. Roles (`Defs.lean`): `e00` (edge0_0), `a0` (aggr0_*), `c i` (cores
  of group i), `e0` (edge0_x, x≠0), `a i` (aggr<p>_i, p≠0), `e p` (edges of pod p≠0).
  `Iface` is a predicate on attributes: the AS-path rendering is one of finitely many literal
  strings (`Paths`, a disjunction of equalities), plus communities (65000:1 DOWN present or
  absent, no-export/no-advertise absent), `generated`, `nonRouting`, and for e00
  `receivedFrom = self` and "has BGP attributes or is connected".
  Kept by `step_blockP` from `BlockRouterP` per router:
  - structural fields from one `native_decide` (`Checks.lean`, `checks_ok`): statics,
    generated routes, OSPF/IS-IS absent, announcements/aggregates outside the block, no
    external peers, no add-path, base routes outside the block except edge0_0's connected
    10.0.0.0/24, connected routes for every neighbor address, multipath off, roles/parents;
  - `send`: the links' verification conditions, all by the SMT solver with `link_classes`
    (`Links.lean`): `tableA` by classes (identifiers abstracted), `tableB` (aggr0_i→edge0_x
    keep links, whose abstracted class timed out) with `smt.classes.ids false`;
    `LinksAll.lean` combines them into `links_vc`;
  - `origination`: only edge0_0 redistributes a non-BGP route; its redistribution policy is
    verified by `route_vc_prepare` + `crush` (`e00_redist`), on the snapshot's literal
    configuration (`cfg_e00`, from `config_eq_of_hostname`).
- **Converged predicates** (`CB.lean`): `Q v false = ConnQ` (main RIB resolves every BGP
  neighbor's address; edge0_0's main RIB holds its connected route to dst), `Q v true = SelQ`
  (bgpBest has a dst route active in the main RIB; for edge0_0 one with BGP attributes).
  Roots: `ConnQ` for every router (any update), `SelQ e00` from `ConnQ e00` (redistribution
  delivers, `e00_redist_some`). Edges: `parentOf v → v` (parent selected ⇒ link delivers, by
  the solver's deliver VC ⇒ candidate ⇒ selection ⇒ active in the main RIB). Connectivity:
  `closure roots edges 7` contains every `(v, true)` (`native_decide`).
- **Requirement**: `SelQ` gives a selected route; every selected dst route is in `P v`;
  `paths_spec` (`PathsSpec.lean`, via `render_eq_nums` in `Render.lean`: a rendering of single
  AS numbers determines the path) gives the AS list, and the checks give its tiers are
  up-then-down (`vfCheck`).

## Files
`Defs` (roles, interfaces, link table), `Links` (solver, ~8 min), `LinksAll`, `Render`,
`Lists`, `PathsSpec`, `Checks`, `Lemmas` (generic update lemmas), `Inv`, `CB`, `Solution`.
`/tmp/gen/*.sh` generated `Paths`, `listsOf` and `paths_spec` (bash; not part of the build).

## Notes for review
- `native_decide` checks: topology, configuration literals (including the prefixes,
  distances and flags of the base/connected routes of the configurations), tiers of the
  literal AS lists of the interfaces, the CB-graph's closure. No route of a run is decided.
- `decide` in `PathsSpec`: equalities of literal strings and list membership.
- `rc_facts` (Inv.lean) is a local tactic macro that only unpacks `routerCheck`.
