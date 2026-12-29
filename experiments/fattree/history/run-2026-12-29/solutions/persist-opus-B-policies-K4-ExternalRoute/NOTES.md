# NOTES — K4 external_route

Start: Tue Dec 29 18:46 UTC 2026

## Approach
- Conclude with `PrefixProof.eventuallyStable` (CBGraph/Bgp), roots = gateways, target = branches.
- Interface `P i r` (tier-based): network p, BGP, externalTag ∈, OfService s, downTag ∈ iff not gateway,
  no NO_EXPORT/NO_ADVERTISE, path = (pre ++ 64500 :: asns) with pre ⊆ ASes of higher tiers, base in order & of class t.
- link_fits / edge_ok via an abstract (nondeterministic) evaluator of the Cisco route-map fragment, proved sound
  against `Policy.exec/eval`, evaluated by native_decide per link and per (t,d,s).
- Atoms: prefix lists (octet abstraction), community lists (membership), AS-path lists (regex lemmas on token strings).

## Log
- 18:53 concrete BFS with representative routes: every router reached for all 48 (d,t,s).
- 19:05 exploration (scratch, /tmp): abstract evaluation per link with all AS-path lists unknown already preserves
  the interface on every link (no upward acceptance); edges need AS-path facts: class-u regexes false on class-t
  paths (t≠u), `.*` true, `B[0-9]{k}$` false for t=2, hub-style CLASS-2 list false for t≠2. With these, all 48
  (d,t,s) reach every branch.
- Private `union`/`iterate` of `Regex.lean` are opaque to the elaborator; workaround: copies + equations proved by
  `rfl` under `set_option smartUnfolding false`.
- 19:20 `Absint.lean` (abstract evaluator) + `AbsSound.lean` (soundness, `sound_le`) compile, no sorry.
- 19:40 `Rx.lean`: regex matcher equations (copies of private helpers), membership lemmas, builders
  checked against `Regex.parse` by computation, positional characterizations of the class regexes
  (both directions) and soundness of every config regex; split lemmas for `π ++ w` (network ASes in front of
  the announced path). Remaining: PiOk/WOk from the rendered AS path, INTERNAL-AS, prefix lists, assembly.
- 19:55 `Know.lean` (regex knowledge, AS-path lists), `Pfx.lean` (prefix lists by first octet), `Comm.lean`
  (membership in `CommunitySet.ofArray`: quicksort copy proved equal by `rfl`, permutation proof), `Net.lean`
  (computations; `allChecks_ok`, `staticChecks_ok` by native_decide: every link keeps the interface, gateways
  import the WAN route, roots reach all branches for all 48 (t,d,s)).
- 20:03 `Glue.lean`: export step done; next import step, link_fits/edge_ok, WAN, PrefixProof assembly.
- 20:07 **DONE.** `Solution.lean` proves `Company.Policies.K4.external_route`, no sorry.
  `./check.sh trial policies 4 ExternalRoute`: audit ok, comparator "Your solution is okay!",
  CB-graph found (`PrefixProof.eventuallyStable` → `SystemCBGraph.eventuallyStable`).

## Structure of the proof (files in this folder)
- `Solution.lean`: `prefixProof` (a `PrefixProof` with interface `PI`, roots = gateways, edges = `edgeB`),
  conclusion from `PrefixProof.eventuallyStable`; requirement derived from `PI` (+ `class_full`).
- `Absint.lean`/`AbsSound.lean`: nondeterministic abstract evaluator of the route-map fragment
  (ifThen/traceable/returns/exits/set LP/metric/community additive; conj/disj/not/call; prefix lists,
  community lists and ACLs, AS-path lists), soundness `sound_le` (concrete run succeeds with a listed
  outcome; state changes only output LP/metric/communities).
- `Rx.lean`: regex matcher semantics (copies of private helpers, `rfl` under `smartUnfolding false`),
  positional characterization of class regexes, soundness/completeness of config regexes on
  `π ++ w` (network ASes in front of the announced path), token lemmas, INTERNAL-AS on WAN paths.
- `Know.lean`: regex knowledge per class, AS-path list values (`permits_know`, hub-style CLASS-2 list,
  KNOWN-style all-permit lists), `class_full`.
- `Pfx.lean`: prefix lists decided per first octet over a class of destinations.
- `Comm.lean`: `CommunitySet.ofArray` membership (quicksort copy equal by `rfl`, permutation proof).
- `Net.lean`: computations and the two `native_decide` facts (`staticChecks_ok`, `allChecks_ok`).
- `Glue.lean`/`Wan.lean`: export/import steps, `link_fits`, `link_delivers`, `wan_import`.
