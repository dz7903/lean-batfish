# NOTES — Company.Regions.K4.external_route

**Status: proved.** `./check.sh trial regions 4 ExternalRoute` passes (audit ok, comparator: "Your
solution is okay!", uses-cbgraph: `PrefixProof.eventuallyStable` → `SystemCBGraph.eventuallyStable`).
No sorry, no axiom; `native_decide` for the computed checks.

## Timeline
- 07:22 start.
- 07:50 abstract evaluator of route maps proved sound (Policy, PolicySound); qsort permutes (QSort).
- 07:57 `Regex.ends` ↔ relational semantics (RegexSem).
- 08:08 derivatives, matcher, product-automaton check of regexes on rendered paths (Deriv, Matcher, Explore).
- 08:16 computed checks on the network (Checks), all true.
- 08:20 link_fits (Link); 08:23 edge_ok (Edge), gateways (Root).
- 08:25 Solution assembled; check.sh passes.

## Approach (CB-graph via `PrefixProof`)
- Interface `Pt p t i r` (Link.lean): BGP route for `p`, not generated, routing; AS path
  `Nl ++ 64500 :: asns` with `Nl` ASes of routers of higher tiers than `i` and `asns` the WAN's
  (0 < a < 4200000000, class `t` only: `WanOK`); `65003:1` present; `65000:1` present iff `i` is not a
  gateway; no NO_ADVERTISE/NO_EXPORT.
- `root i` = `rootOK t i` (gateways whose WAN import accepts every class-`t` announcement; gw0 is
  not a root for t ∈ {1,5} because its KNOWN list splits classes 1 and 5 over several lines), `edge`
  = `edgeOK t` (every route of the sender's interface crosses the link). `Network.reaches … 4`
  (library, computed) covers every branch for every class.
- Conditions per link/gateway are Boolean checks (Checks.lean, Root.lean) run with `native_decide`
  over all t ∈ 1..6, and proved sound:
  - **Route maps**: `aexec`/`acallList` (Policy.lean) evaluate a policy with an oracle for its
    observations (AS-path lists, community matches, prefix lists; unknown → both branches) and record
    its writes; `sound_all` (PolicySound.lean) relates it to the interpreter.
  - **Regexes**: `ends_iff` (RegexSem) gives `Regex.ends` a relational semantics for regexes whose
    repetitions have bodies of length ≥ 1 and are unbounded or at most once; Antimirov derivatives
    (Deriv) and an unanchored matcher (Matcher, `find_eq_mrun`) decide `Regex.find` on digit/space
    strings; `find_rel_of_check` (Explore) proves `find R1 (render (N ++ 64500 :: asns)) = / ⇒
    find R2 (render (64500 :: asns))` for all network-AS prefixes `N` and WAN tails from a closed
    set of product states computed by BFS. Every regex of the configurations is compared with
    `classRegex` of its class (`table`, `tableOK`), INTERNAL-AS with a never-matching regex on WAN
    paths (the tail automaton excludes 10-digit tokens `42…`, i.e. ASes ≥ 4200000000).
  - Communities through `CommunitySet.ofArray` need `Array.qsort` to permute (QSort.lean).
- QSort.lean defines three small `elab`s that look up private helpers (of core and LeanBatfish:
  `Array.qsort.sort`, `Regex.union`, `Regex.iterate`, `String.intercalate.go`, …) by name and pass
  them to `unfold`/`simp only`; audit lists them "to read by hand". No environment changes beyond
  the equation lemmas those tactics generate.

## Files
Policy, PolicySound, SimpAttr, QSort, RegexSem, Deriv, Matcher, Explore, Checks, OracleSound,
Transfer, Link, Edge, Root, Solution. `scripts/topo.js`: the first reachability estimate from the
configs (not used by the proof).
