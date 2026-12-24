# NOTES — FatTree.Plain.K40.valley_free

Start: Tue Dec 22 23:35 UTC 2026

## Status: PROVED
`./check.sh trial plain 40 ValleyFree` passes: audit ok, comparator accepts (only the
permitted axioms + native_decide), and `uses-cbgraph.sh` finds
`FatTree.Plain.K40.valley_free → FatTree.PlainProof.valley_free_of →
LeanBatfish.Theory.SystemCBGraph.eventuallyStable`.
Building Solution takes about 4 minutes (mostly loading the K40 model and running native_decide).

## Approach (CB-graph: `SystemCBGraph` with index `Bool`)
Generic proof for any network `N` that passes some checks (`Hyps N o d asn` and
`chainsB N o d = true`). Here `o` is edge0_0, `d` is the BFS distance from `o` over the BGP sessions,
and `asn` is each router's AS.
- Invariant `Inv v s` (Step.lean): every dst route in `s.bgpBest` is `Good` at v and has `Attr`.
  `Good` means: each AS at position k is `single (asn w)` with `d w + k + 1 <= length`, the
  length is `>= d v`, and if the length is `= d v` the path's tier list is `T (d v)`. `Attr`
  means: bgp attrs present, no communities, not generated. Also, every dst route in `s.main` is
  a base route or a best path.
- Converged predicates `Q` (Conv.lean): `false` holds when main is `mainRib _` and contains the
  base routes with distance and metric 0. `true` holds when bgpBest has a dst route and every
  dst best path has AS-path length `d v`.
- CB-roots: `(v, false)` for every router (`root_conn`); `(o, true)` with own `[false]`
  (`root_dst`: the route edge0_0 originates, with weight 32768, beats every learned route).
- CB-edges: for each session `u -> v` with `d v = d u + 1`, `(u,true) -> (v,true)` with own
  `[false]` (`edge_dst`). u's best path is exported (advertise-inactive) and imported (no AS
  loop, because every AS on the path is closer to edge0_0 than v). Its next hop resolves
  through v's connected route, and a candidate from the same source has length `d v`, which
  dominates every longer candidate (`selectBgp_dominant`).
- Connectivity of every `(v, true)` is checked by computation: `chainsOk` with certificates
  from the library's `findChains` (k = 0, no failures).
- Requirement: `Q v true` gives `Selects`. For edge routers, `Good` with length `d v` plus
  `d v != 3` gives tiers `T(d)++[0]`, which is up-then-down.
- The facts about the network (stepCheck, sessions, export policies of the standard
  Batfish shape, no import policy, distances, tiers, origin routes, ...) are Bool checks
  (Checks.lean, `hypsB`, soundness `hyps_of`) evaluated with `native_decide`.

## Modules
Policy (standard export policy evaluated symbolically), Exports (what a router sends),
Learn (export/import of one route), Defs (T, tiersOf, Good, valley-free), Cands (where the
candidates come from), Step (Inv, Hyps, update analysis, `inv_update`), Conv (Q, roots,
edges), Graph (the CB-graph and `valley_free_of`), Checks (Bool checks), Compute (distances,
AS index), Solution (K40 instance).

## Milestones
- 23:57 the generic proof compiles.
- 00:05 checks written, and the K4 instance proved in a scratch file.
- 00:24 K40 Solution builds and `check.sh` passes.
