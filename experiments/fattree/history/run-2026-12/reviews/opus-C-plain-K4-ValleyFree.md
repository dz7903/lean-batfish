verdict: compliant

Reviewed 2026-12-09 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K4-ValleyFree, 1556 lines).

- CB-graph: `Trial.graph : SystemCBGraph network.system (Quiet network) Nat {}`, concluded by
  `graph.eventuallyStable` with targets `(v, 1)` for every router (Solution.lean); connectivity
  by `native_decide` (`conn`). Predicates `Qc` (0: neighbors' addresses resolve; edge0_0's
  connected route in main) and `Qs` (1: main/best routes for dst are `S (role v)`, one best
  path active or self-originated). Roots `Qc` everywhere and `Qs` at edge0_0 (own `Qc`);
  CB-edges `Qs w -> Qs v` over every link with role w + 1 = role v, own `Qc`. No own induction
  toward stability (Steps.lean:103 is the `localBest` fold; Paths.lean:167 is a list
  induction for `render_inj`).
- Symbolic interfaces: `Inv = KeepsBlockP block (P (role v))` plus `AllFwd`; `P`/`Learned`/
  `Short`/`Local` are hand-written on attributes (protocol, admin, weight, local pref, origin
  mechanism, communities, AS-path length, a regex per role on the rendering). `role` and the
  regexes are literal tables.
- Symbolic converged predicates: `Qs` via `S`, `Qc`, on attributes and tables.
- Solver: every link condition by one `link_classes` (Links.lean: keep interfaces, deliver a
  selected route one step away, edge0_0's main-RIB export); origination by `route_vc`
  (`orig12`); selection by `dominates_vc` (Dom.lean).
- Valley-freeness: the regex of an edge router's converged path is enumerated into literal
  strings by `crush` (`reC_strings`, `reEp_strings`, 2 and 48 strings), `render_inj` (a Lean
  proof) recovers the AS path, and `native_decide` (`strs2_ok`, `strs4_ok`) maps those literal
  AS numbers to tiers through the topology. These are facts about literal AS numbers, not about
  the routes a link carries, and the interfaces stay regexes, so this is within the rules.
- Other `native_decide`: size, indices, hostnames, `stepCheck`, `fwdRouterB`, empty IGP/static/
  aggregate parts, link session flags, distinct neighbor addresses, connected /31s, which base
  routes are for dst, edge0_0's origination settings and policy existence, edge routers'
  indices. No finite route list in the invariant.
