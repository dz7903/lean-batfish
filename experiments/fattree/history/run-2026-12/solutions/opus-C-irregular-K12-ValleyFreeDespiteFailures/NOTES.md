# NOTES — FatTree.Irregular.K12.valley_free_despite_failures

**Status: proved.** `./check.sh trial irregular 12 ValleyFreeDespiteFailures` passes
(comparator OK, CB-graph `SystemCBGraph.eventuallyStable_chains`, axioms include `Crush.crushSorry`).

## Timeline
- 03:47 UTC start; read CB-graph theory and the Smt library.
- 04:10 `Links.lean`: all link conditions by `link_classes`.
- 04:16 `Invariant.lean`: `inv_update`.
- 04:20 `VF.lean`, `VFRoutes.lean`: `vf_of_iface`.
- 04:27 `LiveLemmas.lean`, `Graph.lean`, `Live.lean`.
- 04:29 `CB.lean` (the CB-graph `G`) and `Solution.lean`; check.sh passes.

## Approach
Modules (in dependency order):
- `Defs.lean`: roles of routers (`e0` = edge0_0, `e0x`, `ep`, `a0`, `ap`, `c`), the symbolic
  interfaces `AttrOk`/`BIface`/`Iface` (AS-path rendering found by a star-free regex of the real
  AS numbers, DOWN community 65000:1 present/absent, no-advertise/no-export absent), labels
  `keep`/`main`/`deliver` with Pre/Post/Err, and the `LinkTable` `table` (every BGP link: keep;
  edge0_0's links: main-RIB export; CB-edge links: deliver, with the next hop).
- `Links.lean`: `link_classes table_vc : table` — all link VCs by the SMT solver (~40 s).
- `Invariant.lean`: `Inv i = KeepsBlockP (· == dst) (Iface (role i))`; `inv_update` by
  `step_blockP`; structural facts of routers by one `native_decide` (`structCheck`: indices,
  hostnames, no OSPF/IS-IS/statics/announcements/external peers, redistribution policy name,
  base routes in the block only at edge0_0 and without BGP attributes); origination at edge0_0
  by `route_vc` (`orig_e0`).
- `Paths.lean`, `VF.lean`, `VFRoutes.lean`: interface regex ⊆ union of AS-number patterns
  (`Cre.incl (findCre re) …`, native_decide), pattern → rendering is `joinSp as` →
  `render_eq_join` (proved: the path is exactly those single-AS segments) → `pathTiers` computed
  from `tierOfAs` of the pattern sets → `UpThenDown` by `utd`. Result: `vf_of_iface`.
- `LiveLemmas.lean`: base route of distance 0 stays in the main RIB; exports of best paths with
  advertise-inactive sessions; `localBest` keeps a route per network; a redistributed route
  leaves a candidate.
- `Graph.lean`: predicates `conn` (neighbor addresses resolve in the main RIB; edge0_0 holds its
  connected dst route) and `sel` (a selected dst route in the interface); roots (`conn` at
  every router, `sel` at edge0_0 needing `conn`), edges over deliver links (needing the
  receiver's `conn`), targets (`sel` at all 72 edge routers), chain certificates (`findChains`,
  6 disjoint chains each).
- `Live.lean`, `CB.lean`: VCs of roots/edges (`conn_update`, `sel_root`, `edge_vc`), using
  `deliver_triple` (solver) and `cands_fit` (every candidate is in the interface, reusing the
  link VCs with the interface as target); the `SystemCBGraph` `G`.
- `Solution.lean`: `eventuallyStable_chains` with k = 5, `certCheck` by native_decide; failed
  links are between distinct routers (`liveCheck`: no session with itself).

## Notes / lessons
- `attribute [local irreducible] network Network.ofSnapshot snapshot configAt role` is needed in
  proof modules, otherwise elaboration hits max recursion (whnf of the network).
- class_vc's simp set has no or-lemmas: keep disjunctions out of Pre/Post (`BIface` vs `Iface`);
  unfold `down` (`unfolding [...]`) or the solver sees two community atoms.
- Regexes for `Regex.find` facts must be star/rep-free (FindBridge), so `?` is written `(…|)`.
- `orig_e0_some` (redistribution, not a link) ends with `simp` on a trivial `none.isSome` goal
  that the solver's encoding mishandles.
