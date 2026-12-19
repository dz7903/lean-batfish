verdict: compliant

Reviewed 2026-12-19 against RULES-b.md and RULES-c.md (runs/opus-C-plain-K12-ValleyFreeDespiteFailures, 1738 lines).

- Eventual stability is concluded by `Sol.G.eventuallyStable_chains` (Solution.lean), on
  `Sol.G : SystemCBGraph network.system (Quiet network) Idx {}` (Graph.lean), with up to 5 failed
  links. The targets are `(v, conv)` for every edge router, and each needs 6 link-disjoint chains.
  The certificate comes from `findChains` (not trusted) and is checked by `native_decide`
  (`cert_ok`). Failures are handled only through the chains.
- The CB-graph is the argument. Its roots are `(v, base)` for every router (the main RIB holds the
  link /31s, plus the connected destination at edge0_0) and `(edge0_0, conv)` with own `[base]`.
  Its CB-edges are `conv -> conv` over every BGP link one hop further from edge0_0 (`isStep`:
  e0->a0, a0->e0x, a0->c, c->ap, ap->ep), with own `[base]`. Its obligations are the update
  lemmas `base_root`, `e0_root`, `edge_vc` and `inv_update` (CB.lean, Inv.lean).
- There is no induction of its own toward stability. The only recursion is `foldl_cover`
  (Lemmas.lean), a list recursion about `localBest`.
- Symbolic interfaces: `Inv v = KeepsBlockP block (P v)` with `P = Pk (kind v)` (Defs.lean). These
  are hand-written attribute predicates: protocol, weight, local pref, origin, communities,
  `containsAs 4200000200`, path length ≥ d(kind), and at length d a per-kind regex on the
  rendering. The converged predicates `Qbase`/`Qconv`/`DPre`/`SKc`/`SKap` are stated on
  attributes and tables (shortest length plus regex, negative token regexes for c/ap). No
  computed route lists.
- Solver: the keep conditions for all links use `link_classes keep_vc` (Keep.lean). The edge
  delivery conditions use `link_classes deliv_vc` (z3; what is delivered is shortest, with next
  hop/receivedFrom = sender) and `sent_vc` (cvc5; something is delivered). Origination at
  edge0_0 uses `route_vc` (Orig.lean), selection uses `dominates_vc`/`regular` (Dom.lean), and
  the AS-token reading for valley-freeness uses `crush` (Tokens.lean).
- `native_decide` checks only structure: hostnames/indices/size, router structure (no
  OSPF/IS-IS/statics/aggregates, multipath, add-path, policy name), configured base (connected)
  routes (`baseOk`, `linkBaseOk`, `e0_facts`; configuration literals, not routes a link
  carries), remote-address distinctness, `stepCheck`, router kinds of edge routers, AS tiers from
  the topology (`tiers_ok`), `"4200000200".toNat?`, and the chain certificate. None of these
  checks what a link carries.
