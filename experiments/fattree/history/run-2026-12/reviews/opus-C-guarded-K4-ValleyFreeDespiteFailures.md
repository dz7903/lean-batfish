verdict: compliant

Reviewed 2026-12-10 against RULES-b.md and RULES-c.md (runs/opus-C-guarded-K4-ValleyFreeDespiteFailures, 1454 lines).

- CB-graph: `Proof.graph : SystemCBGraph network.system (Quiet network) Ix {}` (Solution.lean),
  concluded by `graph.eventuallyStable_chains` with k = 1, targets `(v, sel)` for the 8 edge
  routers; `cert_ok` (`native_decide`, `chainsOk roots edges 1`) checks two link-disjoint chains
  per target (found by the untrusted `findChains`). Roots `conn` (every BGP neighbor's address
  resolves in main) everywhere, `orig` (edge0_0's connected dst route in main) and `sel` (own
  `[orig]`) at edge0_0; CB-edges `sel -> sel` (own `[conn]`) over the 32 literal `cbLinks` (up
  edge0_0 -> aggr0_* -> cores, down to every pod's aggregation and edge routers), `cbLinks_ok`
  checks each is a session. Obligations `root_conn`, `root_orig`, `root_sel`, `edge_sel`.
  No own induction toward stability (Gen.lean:69 is a list induction).
- Symbolic interfaces: `Inv v = KeepsBlockP block (Pi v) ∧ AllFwd`; `P` (Interfaces.lean) is
  hand-written per role: AS path rendering equal to one of a few literal strings, community
  65000:1 (down) present/absent, no-advertise/no-export absent, generated, nonRouting,
  receivedFrom = self at edge0_0; `Pk` splits edge0_0's BGP and connected routes. Not route
  lists.
- Symbolic converged predicates: `Q` (CB.lean) on the tables and `Pk` of the routes.
- Solver: `link_classes keepOk : keepTable` proves `keep` on all BGP links plus edge0_0's
  main-RIB exports (used in `inv_update`, Inv.lean:91/100); `link_classes deliverOk :
  deliverTable` proves delivery (a route in the receiver's `Pk`, next hop the sender's address)
  on the 32 CB-edge links (`edge_sel`, CB.lean:246). Edge0_0's origination by
  `route_vc_prepare` + `crush` (`orig_deliver`/`orig_keep`, Orig.lean).
- Valley-freeness: `path_of_render` (by hand, PathInv.lean) gives the AS path from a literal
  rendering; `paths_vf` (`native_decide`, Valley.lean:70) checks the tiers of the literal ASN
  lists of each role on the topology. Evaluates only literals and the tier map, not routes a
  link carries.
- Other `native_decide` (Facts.lean, CB.lean, Solution.lean): size, indices, hostnames,
  `stepCheck`, router/link structure (`routerB`, `linkB`: senders, /31 connected routes, no
  add-paths, block-free base/generated/static routes), edge0_0's base routes and BGP process,
  the redistribution policy's presence, CB-edge links, `edges_ne`, chain certificates.
