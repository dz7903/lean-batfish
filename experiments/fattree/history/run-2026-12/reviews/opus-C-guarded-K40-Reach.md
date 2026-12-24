verdict: compliant

Reviewed 2026-12-24 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K40-Reach, 975 lines).

- CB-graph: `graph : SystemCBGraph N.system (FatTree.Quiet N) Idx {}` (Proof.lean:603), concluded
  by `G.eventuallyStable` in `reach_of` (Proof.lean:687-701), instantiated as
  `FatTree.Guarded.K40.reach` (Solution.lean:23). Targets `(v, sel)` for every router;
  connectivity by chain certificates (`chainsCheck`, `findChains` untrusted, `chainsOk` checked)
  turned into `Connected` by `connected_of_chainsOk` with no failed links.
- The CB-graph is the argument: predicates `conn` (main RIB resolves every BGP neighbor's
  address), `orig` (edge0_0's main RIB holds its connected route for dst) and `sel` (bgpBest
  holds a route for dst within the router's interface) (Proof.lean:163). Roots: `conn` at every
  router, `orig` at edge0_0, `sel` at edge0_0 with own `[orig]` (redistribution, `cands_of_orig`
  + `OrigSome`). Edges: `sel -> sel` with own `[conn]` over every link whose kind pair is in
  `deliv` (edge0_0->aggr0, aggr0->core, aggr0->edge0_x, core->aggr_p, aggr_p->edge_p)
  (Proof.lean:537). `root_update`/`edge_update` are proved from the link VCs and the update's
  structure (`sel_of_cand`, `bgpCandidates_mem`).
- No induction of its own toward stability: no `induction` anywhere in the run; the only
  generic folds (`foldl_keeps_network`, `localBest_network`) are about one step's computation.
- Symbolic interfaces: `Inv v = KeepsBlockP blk (PI N v)`; `PI`/`Iface`/`IfaceA` (Defs.lean)
  written by hand on attributes: `generated = false`, AS-path rendering `""`/`"4200000200"` or a
  literal regex per kind (`reCore`, `reAp`, `reEp`), community 65000:1 (DOWN) absent/present,
  no-advertise/no-export absent; at edge0_0 also routes without BGP attributes. Kinds come
  from hostnames (`kindOfHost`), not from computed routes.
- Symbolic converged predicates: `Q` stated on attributes (`Iface`, `OrigOk`) and the tables.
- Solver: every BGP link (keep within the receiver's interface; on `deliv` links also deliver a
  route with the sender's address as next hop, `LErr` false) and edge0_0's main-RIB exports by
  `link_classes tbl_vc` (K40Links.lean, ~51 classes); edge0_0's redistribution (keeps its
  interface, produces a route from the connected route) by `route_vc` / `route_vc_prepare` +
  `crush` on its literal configuration (K40Orig.lean, `config_eq_of_hostname`).
- `native_decide` only on structure: `Checks` (K40Checks.lean; `stepCheck`, index, kinds, no
  OSPF/IS-IS, base/static/generated/announcement/aggregate routes outside the block except
  edge0_0's connected route without BGP attributes, no external peers or add-path,
  advertise-inactive, a key-(0,0) connected route for each neighbor's address, edge0_0's
  connected route for dst), `chainsCheck`, sizes, `uniqueHost`/hostname bridge, and edge0_0's
  redistribution/network policy names. No BGP route or link transfer is computed.
