# VF despite failures, K4 open — notes

- 2026-12-10 06:40 start.
- 07:10 link VCs, invariant, model lemmas proved.
- 07:08–07:11 (clock as reported by `date`) whole proof assembled; `vf_of_P` proved;
  `./check.sh trial open 4 ValleyFreeDespiteFailures` passes (audit ok, comparator ok, CB-graph
  `SystemCBGraph.eventuallyStable_chains` found, axioms include `Crush.crushSorry`).

## Status: DONE — the theorem is proved, no sorry.

## Modules
- `Iface.lean` — interfaces `P i` (router index: aggr p_i = 2p+i, core c = 8+c, edge p_x = 12+2p+x):
  predicates on a route's attributes: `generated = false`, no NO_ADVERTISE/NO_EXPORT, the AS-path
  rendering equal to one of a few literal strings, and membership of community 65000:1 (DOWN).
- `Tables.lean` — the link VCs by the SMT solver with `link_classes` (no id abstraction, one class
  per link): `keepTable` (every BGP link: a route of the sender's interface, transferred, is in the
  receiver's interface and has BGP attributes), `mainTable` (edge0_0's main-RIB route exported
  directly, `transferMain`), `deliverTable` (the links the CB-graph uses: a route of the sender's
  interface gets through, next hop = session remote IP, network = dst). ~50 s.
- `Vcs.lean` — redistribution at edge0_0 (keep, and deliver from the connected route) and the WAN
  import at the cores (nothing for the destination), by `route_vc_prepare` + `crush`.
- `Facts.lean` — native_decide facts that mention no BGP-carried route: sizes, indices, hostnames
  (bridge `cfg_eq`: router config = snapshot literal config), `stepCheck`, `fwdRouterB`, and a
  structural check `structB` (no OSPF/IS-IS/statics/generated/aggregates/announcements, session
  flags, WAN import policy name, and the connected (base) routes for the destination).
- `Inv.lean` — invariant `Inv v x := KeepsBlockP block (P v) x ∧ AllFwd x`, block = dst;
  `blockRouter` builds `BlockRouterP` from the VCs; `inv_update` via `step_blockP` + `step_fwd`.
- `Steps.lean` — model lemmas: `exports_mem'` (advertise-inactive sessions), `localBest_net`,
  `mem_mainRib_of_zero`.
- `CB.lean` — predicates `conn` (session addresses resolve in main RIB), `own` (edge0_0's main RIB has
  its connected dst route), `sel` (bgpBest has a dst route with BGP attrs). Roots: `conn` everywhere,
  `own` and `sel` (own: [own]) at edge0_0. Edges: `sel` over up/down links (`downB`), own [conn].
- `VF.lean` — `vf_of_P`: the rendering is one of `strs i` (`P_strs`), the rendering of a path of
  single ASes determines the path (`render_inj`, proved), tiers checked on the literal paths.
- `Solution.lean` — `SystemCBGraph`, targets = `sel` at the 8 edge routers, chain certificates
  (`findChains`, checked by `chainsOk` with k = 1 by native_decide), `eventuallyStable_chains`
  with F₀ = F.

## Judgment calls for the hand review
- native_decide on the routers' *base* routes (connected/local routes from interface configuration):
  only configuration literals; no BGP-carried route is decided by computation.
- `paths_ok` decides facts about literal AS paths (renderings, tiers), not routes.
