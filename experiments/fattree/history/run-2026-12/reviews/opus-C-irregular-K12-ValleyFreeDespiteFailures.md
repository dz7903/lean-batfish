verdict: compliant

Reviewed 2026-12-22 against RULES-b.md and RULES-c.md (runs/opus-C-irregular-K12-ValleyFreeDespiteFailures, 1537 lines).

- Eventual stability by `G.eventuallyStable_chains` (Solution.lean) with k = 5 on
  `G : SystemCBGraph network.system (Quiet network) Pred {}` (CB.lean:161); six link-disjoint
  chains per target found by `findChains` and checked by `chainsOk` under `native_decide`
  (`certCheck`); failures handled by the chains, not by the proof.
- The CB-graph is the argument: predicates `conn` (neighbor /31s resolve; edge0_0 holds its
  connected dst route) and `sel` (a selected dst route in the interface). Roots: `conn` at every
  router, `sel` at edge0_0 with own `[conn]`. Edges: `sel u -> sel v` with own `[conn]` over every
  BGP link whose roles satisfy `deliverKind` (e0->a0, a0->c, c->ap, ap->ep, a0->e0x); targets
  `sel` at every edge router. Obligations `conn_update`, `sel_root`, `edge_vc` (CB.lean).
- No induction of its own toward stability: inductions are over lists (`foldl_keeps`,
  LiveLemmas.lean:77) and over the AS-path/pattern relation `Rel2` (VF.lean:165,
  VFRoutes.lean:78).
- Symbolic interfaces: `Inv i = KeepsBlockP (· == dst) (Iface (role i))`, `AttrOk` written by
  hand per role: AS-path rendering matched by a literal regex, DOWN community 65000:1
  present/absent, no-advertise/no-export absent. Converged predicates on attributes and tables.
- Solver: every link by `link_classes table_vc` (keep on all BGP links, main-RIB export from
  edge0_0, deliver with next hop on CB-edge links); origination at edge0_0 by `route_vc` /
  `route_vc_prepare` + `crush`; `deliver_triple` for the CB-edges.
- `native_decide` only on structure: `structCheck` (indices, hostnames, no IGP/statics/
  announcements, redistribution policy name, base routes), `liveChecks` (stepCheck, no
  self-sessions, advertise-inactive, connected /31s of neighbors, edge0_0's connected dst
  route), `pathCheck`/`tierCheck` (regex inclusion in AS-number patterns, tiers of AS numbers,
  up-then-down of the patterns), the chain certificates.
