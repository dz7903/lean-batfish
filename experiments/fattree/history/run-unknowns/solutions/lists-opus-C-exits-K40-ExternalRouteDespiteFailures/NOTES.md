# NOTES — K40 `external_route_despite_failures`

**Status: INCOMPLETE.** `Solution.lean` states the theorem and derives it from the CB-graph
theorem `SystemCBGraph.eventuallyStableExcept`. Everything is proved except two facts about the
cores' import of the WAN announcement, left as `sorry`: `wan_import_fits` (what a core imports
from the WAN in the block fits the core interface) and `wan_accepts` (an announcement of `p` in
good order is imported, next hop the WAN neighbor). `check.sh` will reject the solution because of
them.

## Timeline
- Sat Dec 26 08:53 UTC 2026 — start.
- 09:06 — exploration done, design fixed, `link_classes` prototyped in scratch.
- 09:25 — `Topo`, `Incoming`, `Graph` (connectivity despite failures) build without sorry.
- 10:06 — `Iface`, `Links`, `Vc*` (solver tables), `Cb` written.
- 10:20 — `Step` (updates keep the invariant, from the tables + WAN fact) builds.
- 10:50 — `Has`, `Root` (conn + WAN roots), `Edge` (CB-edges via the deliver table) build;
  only the two WAN facts remain `sorry`. Keep tables all built; up and deliver tables split in 8
  parts each (whole tables were killed, exit 137) and rebuilding two at a time.
- 11:08 — `Cb`, `Step`, `Has` built with all their `native_decide` checks.
- 11:27 — all link tables built (keep ×16, up ×8 parts, deliver ×8 parts); `Solution` builds
  with exactly two `sorry` (`wan_import_fits`, `wan_accepts`).
- 11:33 — checks: `audit.sh` rejects only the two `sorry`; `uses-cbgraph.sh`: "the proof uses a
  CB-graph" (`SystemCBGraph.eventuallyStableExcept`); `uses-solver.sh`: axioms include
  `Crush.crushSorry` (and `sorryAx`). `check.sh` stops at the audit (the two `sorry`).

## Design (files)

* `Topo.lean` — tiers (`tierN`), configurations (`cfgOf = configAt snapshot`), all BGP links,
  down links, and `closedOf` (probing, used only offline to generate `Incoming.lean`).
* `Incoming.lean` — generated literal: for each router, its down links with the tenants each is
  closed to (5 kinds: [], [5,8], [5], [6], [2,3]). Only labels: every use is checked by the
  solver (`deliver` table) or by `native_decide` structural checks.
* `Graph.lean` — CB-graph roots/edges, index `0` = *conn*, `1` = *has*:
  `connRoots` (every router, from nothing), `wanRoots W` (cores ∉ W, own `[0]`),
  `edgesN S` (down links open to S, own `[0]`). Certificates: 8 chains core→aggr→edge with
  pairwise disjoint links, including the core's own link `(c,c)` standing for its WAN
  announcement. `connected_of_cert`: with |F₀|+|W| ≤ 7 one chain survives (`exists_untouched`)
  and gives `Connected` in the graph avoiding the failed links. PROVED.
* `Defs.lean` — `block p`, interface `P S i = Base (tier i) ∧ ForTenants S`, `Inv`, `Qc`,
  `norm S`, `targets` (edge routers, index 1).
* `Cb.lean` — `certs_ok` (native_decide over the 36 tenant sets × 800 edge routers),
  `connected_targets`, `requirement_of` (requirement from invariant + targets). PROVED
  (last build failed only on a linter timeout, now disabled; being rebuilt).
* `Iface.lean` — attribute predicates for the solver: communities by literal membership
  (`extC` 65003:1, `downC` 65000:1, `tenC t`, NO_EXPORT/NO_ADVERTISE absent), AS paths by
  regexes on the rendering (`reFab` = `42` + 8 digits at cores, `reLow` = `42000` + 5 digits at
  aggregation routers), nonRouting/generated false.
* `Links.lean` — the link tables: `keep k t b` (16 labels: tenant `t` membership `b` and the
  base interface preserved over down links), `up` (down-marked routes not sent up), `deliver k C g`
  (a route without the closed tenants `C` is delivered with the sender's address as next hop, no
  error; `g` = receiver group, see below).
* `VcKeep1..8.lean`, `VcUp0..7.lean`, `VcDeliver.lean` — one `link_classes` each (the solver).
  `VcAll.lean` gathers `keep_all`, `up_all`.
* `Step.lean` — `send_fits` (from the tables: 8 keep triples combined into `ForTenants S`, or
  the up triple), `blockRouter` (all fields of `BlockRouterP` from structural `native_decide`
  checks + `send_fits` + the WAN hypothesis), `inv_update_of` (`update_ok`, `step_blockP`,
  `step_fwd`). PROVED modulo the WAN hypothesis.
* `Has.lean` — `has_of_cand`: a BGP candidate for `p` in an update gives `Qc p v 1` of the new
  state (`bgpStep_cands`, `selectBgp_nonempty`, `mainRib_nonempty`, base routes outside `p`,
  no multipath). PROVED.
* `Root.lean` — `conn_update` (base routes hold each neighbor's subnet, `resolvable_mainRib`),
  `root_update_of` (WAN root: `bgpCandidates_mem` + `wan_accepts` + `has_of_cand`). PROVED
  modulo `wan_accepts`.
* `Edge.lean` — `edge_update_of`: `exports_mem`, the `deliver` table (`through_of_triple`),
  `resolvedIn` from *conn*, `bgpCandidates_mem`, `has_of_cand`. PROVED.
* `VcDel.lean` — gathers the 8 deliver parts.

## Findings
* `link_classes` cost: one label on the 32000 down links ≈ 391 classes, ~5 min. 16 keep labels
  are needed (the per-tenant formulation is the only one where Pre/Post do not need to relate
  input and output); total build of the tables ~30 min with 10 parallel processes.
* `deliver` needed (1) literal tenant communities (`tenC` by cases, `NoneOf` by recursion) and
  (2) small sets of receiver ASes per class: the import loop check needs the solver to see that
  the receiver's AS (a class identifier ranging over a set of decimal strings) is not on the
  path; with 800 values z3/cvc5 time out, with ≤ 40 it is instant (`groupOf`).
* Some keep classes time out at the default `crush.timeout` under load (sets of 400 core ASes in
  the `reLow` postcondition); rebuilt with `crush.timeout 60`.
* Lean processes were killed (exit 137): the container has a 43 GB memory limit (cgroup), so at
  most 2 `link_classes` modules can build at once; the up and deliver tables were also
  split (`VcUp0..7`, `VcDeliver0..7`).
* Writing `network.routers[i]` with a proof term, or mixing a constant `n := network.size` with
  `network.size` in types, makes the elaborator evaluate the network (Nat offset unification
  evaluates both sides): `n` is a notation for `network.size`, and
  `R i := network.routers[i.val]'(by with_reducible exact i.isLt)`.

## What remains (not proved)
1. `wan_import_fits` and `wan_accepts` (the WAN import at the cores): plan was `Staged.import_sound` with the
   cores' common import residual (FROM-WAN is the same on every core; check by computation),
   its condition by the solver. Two gaps: (a) the core interface's regex on the AS path must be
   derived from `InOrder` (all ASNs < 4200000000), a lemma about `Regex.find` on renderings
   that I did not prove; (b) the FABRIC prefix-list test on the symbolic prefix must be
   related to `External p` (different containment functions).

## Building
The container's memory limit (43 GB) lets at most two `link_classes` modules build at once;
`lake build experiments.fattree.runs.trial.Solution` from scratch runs them in parallel and some
get killed (exit 137). Build `VcKeep1..8`, `VcUp0..7`, `VcDeliver0..7` two at a time first
(each ~2–6 min), then `Solution` (the rest takes ~15 min, mostly `native_decide` checks run by
the interpreter).

## Is the theorem true?
I found no evidence against it: every link condition the proof needs was proved by the solver
on all 64000 sessions, and every edge router has 8 link-disjoint open chains from distinct cores
for every tenant set, so 7 failures/missing announcements leave one. The gap is only in the proof
of the WAN-import facts, which hold by the FROM-WAN policy (deny internal marks and fabric
prefixes, add 65003:1) and `InOrder`/`External`.
