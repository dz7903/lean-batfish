# Notes: FatTree.Plain.K12.reach_despite_failures

- Thu Dec 10 15:46 UTC 2026: started. Reading the library.
- Thu Dec 10 16:13 UTC 2026: **done.** `./check.sh trial plain 12 ReachDespiteFailures` reports
  "Your solution is okay!" (audit ok, comparator accepts; axioms: the standard ones plus
  `native_decide` auxiliaries). Nothing remains.

## Approach
Distance argument. `D m` = Bellman-Ford distance from `edge0_0` over the BGP sessions (computed);
`dA a` = `D` of the router whose AS is `a`.

1. **Invariant** (`Invariant.lean`, `inv_run`; holds at every time under every schedule): every
   best path for 10.0.0.0/24 at router `m` has a BGP attribute set with empty communities, AS-path
   length >= `D m`, and for every AS `a` in its path, length >= `dA a + 1`; main-RIB routes for the
   prefix are best paths or the connected route `C0` of `edge0_0`. Proof: candidates are either the
   redistribution of `C0` at `edge0_0` (= `R0`, empty path) or imports of neighbors' exports, which
   prepend the neighbor's AS (`export_spec`, `import_spec`; the `plain` export policies are trivial,
   `process_trivial`).
2. **One update** (`Liveness.lean`): `live_e0` — `edge0_0`, once its main RIB holds `C0`, selects
   only `R0` (weight 32768 beats received routes). `live_step` — a router `b` that reads over a link
   a neighbor `a` with `D b = D a + 1` whose best paths for the prefix all have length <= `D a`
   (and one exists) selects a route, and only routes of length <= `D b`: the invariant says `b`'s AS
   cannot be in `a`'s path (it would force length >= `D b + 1`), the next hop resolves via the
   connected route, and the shortest AS path wins (weights and local preferences are equal).
3. **Runs** (`Run.lean`): `live_of_reach` — along a chain of working links (`Reach`) from
   `edge0_0`, each router is eventually forever `Live` (freshness of the link and of the router's
   own state, and the router keeps updating).
4. **Failures** (`Paths.lean`, `Concrete.lean`): for each edge router `edge<p>_<x>`, six paths
   `edge0_0 - aggr0_g - core(6g) - aggr<p>_g - edge<p>_<x>` (pod 0: `edge0_0 - aggr0_g - edge0_x`),
   pairwise link-disjoint and with distances increasing by one (checked by `native_decide`). Each
   failed link hits at most one group; with <= 5 failures some group g < 6 is intact (`pigeon6`).
5. **Checks** (`Checks.lean`): Boolean checks of the network (`routersB`, `linksB`, `e0B`,
   `stepCheck`) imply the hypotheses `Hyp`/`Hyp2` (`hyp_of`); evaluated with `native_decide`.

Files: `Lemmas.lean` (policy/export/import/candidate lemmas), `Invariant.lean`, `Liveness.lean`,
`Run.lean`, `Paths.lean`, `Checks.lean`, `Concrete.lean` (the K12 data and `native_decide` checks),
`Solution.lean` (the theorem).
