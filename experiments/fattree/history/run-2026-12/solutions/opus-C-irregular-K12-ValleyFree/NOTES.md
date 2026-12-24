# FatTree.Irregular.K12.valley_free — notes

Start: Sat Dec 19 02:49:40 UTC 2026

**Status: proved.** `./check.sh trial irregular 12 ValleyFree` passes (audit ok, comparator
accepts, CB-graph found: `SystemCBGraph.eventuallyStable`, axioms include
`Crush.crushSorry`).

## Approach

* The destination 10.0.0.0/24 is originated by edge0_0 alone (a `network` statement). Its
  routes go edge0_0 → aggr0_j → the cores of group j → aggr p_j (p ≠ 0) → edge p_x, and
  aggr0_j → edge0_x. Every core keeps its link to aggr0_{c/6} (the 17 missing core–aggr links
  are elsewhere), so each aggr p_j still has 5 or 6 cores.
* **Interfaces** (`Iface.lean`, used through `KeepsBlockP` with block = the destination
  prefix): for each router, the AS-path rendering is one of finitely many literal strings
  (`paths`, written out from the configurations: AS numbers, prepends of drained aggregation
  routers, core groups), plus DOWN (65000:1) absent going up / present going down,
  no-advertise / no-export absent, nonRouting = false, generated = false. edge0_0 may also hold
  its connected subnet (no BGP attributes). Every listed rendering is a valley-free path.
* **Link conditions** (`Links.lean`): one `LinkTable` with every BGP link (1700 entries:
  each session, plus the direct main-RIB exports of edge0_0), labelled `deliver` (every route
  of the sender's interface arrives in the receiver's interface, next hop = sender address),
  `block` (nothing gets through) or `keep`. All proved by `link_classes` with cvc5
  (`crush.backend "cvc5"`, timeout 120 s; z3 timed out on the string goals). ~290 classes,
  1–2 minutes. Links core → aggr0_j are labelled one by one (`tag`): their merged class
  (abstracted core AS, repeated AS of the drained aggr0_1 in the path) timed out.
* **Origination** (`Origin.lean`): `route_vc` on `Bgp.redistribute` with edge0_0's literal
  snapshot configuration (`config_eq_of_hostname`), solver for what is left.
* **CB-graph** (`Graph.lean`, `SystemCBGraph`, index `conn | sel`):
  `conn` = the main RIB resolves every BGP neighbor's address (and edge0_0's main RIB holds its
  connected subnet); `sel` = the router selects a BGP route for the destination that it
  advertises (active in the main RIB, or its own). Roots: `conn` at every router (connected
  /31s have distance 0, metric 0 and win the main RIB), `sel` at edge0_0 (own `conn`). Edges:
  `sel` at u → `sel` at v over every `deliver` link, own `conn` at v. Conclusion:
  `SystemCBGraph.eventuallyStable` with targets `sel` at every router; connectivity checked
  by `closure` (8 rounds).
* **Valley-free** from the interface: `Render.lean` inverts `AsPath.render` on paths of single
  ASes (segment renderings have no space and are not empty), so a route whose rendering is a
  listed string has exactly that list of ASes; their tiers are checked by evaluation.
* `Graph.lean` is generic in the network `N` with `Facts N` as hypothesis (stating lemmas
  with the concrete `network` made elaboration unfold the network); `Solution.lean` proves
  `Facts network`.

Files: `Iface` (interfaces), `Links` (link VCs, solver), `Origin` (origination VC, solver),
`Render` (rendering → AS list), `Update` (localBest / mainRib / selectBgp / exports lemmas),
`Graph` (invariant, CB-graph, conclusion), `Solution` (`network` meets `Facts`).

## What `native_decide` checks (no route of the interfaces involved)

* `routerFacts`: index, no OSPF/IS-IS, no statics/generated/aggregates/announcements/external
  peers in the block, no add-path, exportBgpFromBgpRib, no multipath, link senders in range,
  each neighbor address covered by a connected base route (distance 0, metric 0; the
  configuration's own connected routes), base routes outside the block except edge0_0's
  connected subnet, edge0_0's neighbors are aggr0 routers; agreement of the role/kind tables.
* `stepCheck` (updates never fail), edge0_0's redistribution policy names, hostname and
  uniqueness for the snapshot bridge.
* the renderings of the tables parse back to AS lists and are valley-free (tiers by
  `tierOfAs`), the CB-graph's connectivity, and the `covered` check of `link_classes`.

## Log

* 03:01 design settled; `link_classes` calibrated on 3 links (cvc5, ~3 s).
* 03:27 `Links.lean` builds: all link conditions proved by `link_classes`.
* 03:41 whole proof compiles.
* 03:43 `./check.sh trial irregular 12 ValleyFree` passes (exit 0).
