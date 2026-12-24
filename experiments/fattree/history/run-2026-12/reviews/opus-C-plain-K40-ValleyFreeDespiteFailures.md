verdict: compliant

Reviewed 2026-12-24 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K40-ValleyFreeDespiteFailures, 1911 lines).

- CB-graph: `G : SystemCBGraph network.system (Quiet network) Bool {}` (Graph.lean:65),
  concluded by `Sol.G.eventuallyStable_chains` in `valley_free_despite_failures`
  (Solution.lean:116-120) with k = 19 and F0 = F. Failures are handled by the CB-graph:
  targets `(v, true)` for every edge router, one chain per CB-edge into the target, climbing
  back to edge0_0's root (`cert`, `climb`); only `chainsOk` is trusted (`chainsChk_ok`).
- The CB-graph is the argument: predicates `false` = `Conn` (main RIB resolves the sessions'
  peer addresses, holds the router's configured dst routes) and `true` = `Sel` (a BGP dst route
  in `bgpBest`, every dst route in main/best is exactly `dist` long) (Sel.lean:20-27). Roots:
  `Conn` everywhere (`conn_step`), `Sel` at edge0_0 with own `[false]` (`sel_o`, origination
  from its connected route). Edges: `Sel -> Sel` with own `[false]` over every link from
  distance d to d+1 (`edgesOf`, `sel_edge`, Edge.lean:148).
- No induction of its own toward stability: the only `induction` (Update.lean:80) is over a
  list, for the fold of `localBest`.
- Symbolic interfaces: `Inv v = KeepsBlockP blk (P v)` with `P = Iface (kind v)`; `Iface`/`IfX`
  written by hand on attributes (not generated, protocol bgp, weight 0, local pref 100,
  learned, no NO_ADVERTISE/NO_EXPORT, length >= dist, `containsAs` edge0_0's AS, a literal
  shortest-path regex when exactly `dist` long; edge0_0: empty rendering). Kinds from
  hostnames (`kindOfHost`), distances by a literal table.
- Symbolic converged predicates: `Conn`/`Sel` on attributes and the routers' tables; `Conn`
  names the router's configured base routes (configuration, not propagated routes), as in
  earlier accepted reviews.
- Solver: every link by `link_classes` (Vcs.lean): `inv_ok` over `invTable` (every link,
  incl. edge0_0's main-RIB export) and `del_ok` over `delTable` (links one step further from
  edge0_0 deliver a shortest route with the sender as next hop; `smt.classes.checked`).
  Selection by `dominates_vc` (`dom_ok`), edge0_0's origination by `route_vc` (Orig.lean),
  path decoding of shortest renderings by `crush` (Paths.lean).
- `native_decide` only on structure: `allChk` (index, no OSPF/IS-IS/external peers/multipath,
  statics/generated/aggregates/announcements outside the block, only edge0_0 has a configured
  dst route, /31 connected routes for session peers, no add-path, advertise-inactive, distinct
  peer addresses, hostname bridge), `stepCheck`, size, edge0_0's kind/policy names/configured
  connected dst route (`baseO`), `chainsChk`, edge-router kinds, regex-language inclusions and
  AS-tier tables (Valley.lean, Paths.lean). No BGP route or link transfer is computed.
