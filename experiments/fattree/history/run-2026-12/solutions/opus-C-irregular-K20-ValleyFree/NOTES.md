# NOTES — FatTree.Irregular.K20.valley_free

## Status

`Solution.lean` proves `FatTree.Irregular.K20.valley_free` with no `sorry`. Axioms:
`propext`, `Quot.sound`, `Classical.choice`, `Crush.crushSorry` and the `native_decide`
axioms (checked with `#print axioms`; result of `./check.sh` at the end of this file).

## Approach

CB-graph (`SystemCBGraph` on `network.system`, conclusion from `SystemCBGraph.eventuallyStable`)
with symbolic interfaces and the SMT solver for every link condition.

### Interfaces (`Iface.lean`)
Routers are classed by hostname: origin `edge0_0` (`o`), pod-0 aggregation (`a0`), cores (`c`),
other aggregation (`a`), other pod-0 edges (`e0`), other edges (`e`). The interface of a class is
a predicate on the BGP attributes (`IfaceB`): the rendering of the AS path matched by a
repetition-free regex (bounded alternations: the `regular`/`findCre` machinery needs `repFree`),
the community `65000:1` (`down`) present or absent, plus `Sendable` (no NO_ADVERTISE/NO_EXPORT),
`generated = false`, and `nonRouting = false` off the origin (`InB`). The origin may also hold
non-BGP routes (its connected route).

| class | AS path rendering | DOWN |
| --- | --- | --- |
| o | `""` (and receivedFrom self for its candidates) | no |
| a0 | `"4200000200"` | no |
| c | `^(A0 ){1..4}4200000200$` | no |
| a | `^C (A0 ){1..4}4200000200$` | yes |
| e0 | `^(A0 ){1..4}4200000200$` | – |
| e | `^(AGG ){1..3}C (A0 ){1..4}4200000200$` | – |

### Invariant (`Keep.lean`)
`KeepsBlockP (· == dst) (Iface (clsOf i))`, preserved by `step_blockP`:
- `keep_vc` (`Links.lean`): all 7838 BGP links keep routes in the receiver's interface
  (`link_classes`, 124 classes, z3);
- `main_vc` (`Links2.lean`): the origin's main-RIB export of its connected route;
- `origin_redistribute` (`OriginVc.lean`, `route_vc`): the origin's redistribution policy;
- structural facts (`Facts.lean`, `native_decide`): indices, configurations = snapshot's
  (bridge `config_eq_of_hostname`), base/static/generated/OSPF/IS-IS routes outside the block,
  no OSPF/IS-IS, no external peers, no add-path, multipath off, link /31 connected routes.

### Converged predicates and CB-graph (`Edge.lean`, `Root.lean`, `Graph.lean`)
- `Res v`: main RIB resolves the addresses of all BGP neighbors — root at every router
  (the link /31 connected route has key (0,0), so it is in `mainRib`).
- `Conn`: origin's main RIB holds its connected route for dst — root.
- `Sel v`: some best path for dst of the interface that is exported (active in main RIB, or
  the origin's own route) — root at the origin (own `Conn`; candidate from its
  redistribution, `localBest_nonempty`; all its candidates are its own route by
  `bgpCandidates_fits` with `toOrigin_vc`), and CB-edges o→a0, a0→c, c→a, a0→e0, a→e (own `Res`)
  using `deliver_vc` (`Links3.lean`, 3919 links, solver) and `step_main_blockP` for activity.
- Connectivity: `feedB` (native_decide: every non-origin router has a CB-edge from a lower
  class) + induction on class level to build `Connected` (the library's `connected` iterates
  `|R|+|E|` rounds and is far too slow here).

### Final step (`Vf.lean`, `Final.lean`)
Regex ⇒ AS list: `Cre.incl (findCre re) (canon blocks origin)` by native_decide, the canonical
language's semantics (`lang_canon`), and `path_of_canon` (rendering is `" "`-intercalation of
space-free segments; `List.splitOn_intercalate`; segment rendered as a number is `single`).
Tiers of AS numbers looked up by native_decide (`tiers_ok`, `host_tiers_ok`), then
`UpThenDown` per class.

## Log
- 2026-12-22 12:19 UTC: start.
- 12:45: `keep_vc` proved by `link_classes`; `path_of_canon` proved.
- 13:08: interfaces made repetition-free; `inv_step` proved.
- 13:2x: `Sendable` added; all four tables proved by the solver (`lake build` ~1.5 min).
- 13:43: CB-graph, roots, edges, connectivity, final step and `Solution.lean` compile; no sorry.
- 2026-12-22 13:54 UTC: `./check.sh trial irregular 20 ValleyFree`: audit ok, "Lean default
  kernel accepts the solution", "Your solution is okay!", CB-graph found
  (`SystemCBGraph.eventuallyStable`), "the proof uses the SMT solver". Done; nothing remains.
