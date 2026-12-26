# Notes: FatTree.Exits.K4.external_route_despite_failures

Started: Fri Dec 25 11:01 UTC 2026

## Facts about the k4 network
- Router index = position in snapshot configs: 0..7 aggr (aggr{p}_{i} = 2p+i), 8..11 core0..3,
  12..19 edges (edge{p}_{x} = 12+2p+x).
- Closed links (from route maps): aggr0_1–core3 closed to {2,7}; aggr1_0–core1 and aggr2_0–core1
  closed to {7}. Nothing else.
- Routes for an external prefix only go WAN → core → aggr → edge (DOWN tag stops them going up).
- Every edge has two link-disjoint, core-disjoint paths (via aggr p_0 from core0, via aggr p_1
  from core2), whatever S is, so 1 failure (link or missing announcement) is tolerated.

## Plan
- block = (· == p); Inv v = KeepsBlockP block (P v) ∧ AllFwd, with P v = C v (S-free, symbolic:
  ext tag, down tag, nonRouting, generated, containsAs facts) ∧ tenant memberships = (t ∈ S).
- Link VCs by `link_classes` with labels (kind, u, v): common / tenant (t,b) / deliver.
- CB-graph: I = Bool-ish: `conn` (next hops of neighbours resolve; root with no own) and `sel`
  (bgpBest has an active route for p). Roots: `sel` at cores ∉ W (own = conn); edges u→v
  for down links open for S (own = conn).
- Case W = [] → `eventuallyStable_chains` k=1; case W=[w], F=[] → chains with k=0.

## Log
- 11:14 `Links.lean`: all 1120 link VCs (64 links × common/16 tenant/deliver labels) proved by
  `link_classes` (smt.classes.ids off, ~2 min).
- 11:44 Library's `stepCheck` is false (callOk does not handle `match ip address prefix-list` in
  FROM-WAN). Wrote `Total.lean`: step totality from a semantic policy condition (`SemOk`).
- WAN import VC: `route_vc` hangs (resolve_regexes traverses the shared term, vcgen on the
  community acl). Working on a custom pipeline with lemmas rewriting literal community acls.
- 12:00 `Wan.lean`: WAN import VCs (keeps + delivers, 4 cores) by crush, custom pipeline
  (`acl_cons` rewrites community acls; `tri_ite` splits the program). `Sem.lean`: SemOk for all
  configs (FROM-WAN totality by unfolding). `Menu.lean`: Announced → menu (FABRIC prefix list vs
  External, bit lemmas). `Step.lean`: update never fails, `inv_update` proved.
- 12:05 `Conds.lean`: `conn_update` (any update resolves the neighbours' addresses),
  `sel_update` (a candidate for p ⇒ an active best route for p). `Cands.lean`: candidates at
  cores ∉ W from the WAN (`wan_delivers*`) and below from a neighbour over an open down link
  (`linksVc` deliver label). Remaining: CB-graph assembly + chain certificates + final theorem.
- 12:08 `Graph.lean` (roots/edges/targets, chain certificates by native_decide) and
  `Solution.lean` (`Sol.cbg : SystemCBGraph`, theorem via `eventuallyStable_chains`).
- 12:10 `bv_decide` adds axioms comparator rejects; replaced by a BitVec lemma (`bits_gen`).
  **`./check.sh trial exits 4 ExternalRouteDespiteFailures` passes**: comparator OK, CB-graph
  found (`SystemCBGraph.eventuallyStable_chains`), axioms include `Crush.crushSorry`.

## Status: DONE (proved, checked)

## Module map
- `Defs.lean`: S-free interfaces `C u` (ext tag, no NO_EXPORT/NO_ADVERTISE, nonRouting/generated
  false, DOWN tag below the cores, `containsAs` facts for the ASes below), `closed` links, the
  `LinkTable` of all BGP links with labels common / tenant (t,b) / deliver.
- `Links.lean`: `linksVc`, all link VCs by `link_classes` (solver).
- `Wan.lean`: the cores' WAN import VCs (keeps C + same tenants; delivers) by `crush`.
- `Total.lean`, `Sem.lean`: updates never fail (semantic policy totality; FROM-WAN unfolded).
- `Facts.lean`: structural facts (native_decide, no routes).
- `Inv.lean`, `Menu.lean`, `Step.lean`: invariant `Inv` (KeepsBlockP with `PS S = C ∧ Ten S`,
  plus AllFwd) and `inv_update`.
- `Conds.lean`, `Cands.lean`: root/edge conditions (`conn_update`, `sel_update`, `core_cand`,
  `edge_cand`).
- `Graph.lean`: roots, edges (depend on W and on whether tenants 2/7 are in S), targets, chain
  certificates (`chains_noW`: 2 disjoint chains; `chains_oneW`: 1 chain for each missing core).
- `Solution.lean`: the CB-graph and the theorem (case W = [] with ≤1 failed link, k = 1; case
  W = [w] with no failed link, k = 0).
