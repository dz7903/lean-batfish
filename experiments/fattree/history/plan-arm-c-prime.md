# Arm C′: agents required to write symbolic proofs with the SMT solver

A follow-up to arm C (`plan-arm-c.md`), kept as its own record. In arm C the agents were told
about the SMT library and invited to use it; none did, because the route sets of these networks
are small enough to compute (`plan-arm-c.md` §7). Arm C′ requires the method, and measures what
it costs an agent to carry it out.

## 1. Question

Can an agent prove R and RF at 4, 12 and 20 pods when it must:
- write the interfaces I (the routes each router may hold) and the converged predicates Q of the
  CB-graph symbolically, as predicates on routes' attributes;
- discharge every verification condition about routes with the SMT solver, as the library
  provides it (`link_vc`, `route_vc`, `crush`; no new lowerings)?

And at what cost, against arm C's reference proofs (written the same way) and arms B and C
(free to compute route sets)?

## 2. Arm C′

Arm C's image, library, budget and cells, with these changes:
- **Prompt.** Arm C's SMT paragraph, with the suggestion replaced by the requirement
  (`harness/prompt.py`, `SMT_REQUIRED`).
- **Rules.** `RULES.md` gains a section for arm C′ (`harness/files/RULES-cp.md`): symbolic
  interfaces through `KeepsBlockP`, symbolic converged predicates, VCs about routes by the
  solver, `decide`/`native_decide` only on facts that mention no route.
- **Audit.** It also forbids the finite-list invariant and its checks: `KeepsBlock`,
  `step_block`, `blockRouterCheck`, `keepsBlock_iff`, `keepsBlock_always`, `BlockSets`,
  `BlockRouterP.of_check`.
- **Solver use.** `check.sh` also requires the theorem's axioms to include
  `Crush.crushSorry` (`uses-solver.sh`). The audit still forbids naming it, so it can only come
  from a solver run.
- **Hand review.** Every accepted solution is read against the rules: an interface that is
  membership in a computed list, or a `native_decide` about routes, makes the trial not
  accepted.

The image `lean-batfish/ft-arm-cp` is arm C's with the rules, the audit and the grading script
replaced and `ARM=Cp` set (`harness/Dockerfile.cp`, built by `harness/build-cp.sh`).

## 3. Reference answers

Arm C's references (`reference-c/`, `plan-arm-c.md` §5) are written this way: one AS-path regex
per router plus the `DOWN` community as interfaces, one solver VC per BGP link (66, 1,734 and
8,010), and `native_decide` only on structure (`allChecks`) and regex parsing. They are the
references of arm C′. `harness/selfcheck-cp.sh` checks that:
- the stricter audit accepts them at 4, 12 and 20 pods and rejects arm C's six finite-list
  solutions;
- grading accepts them at 4 pods and finds the solver's axiom;
- `uses-solver.sh` rejects a correct proof without the solver (arm C's 4-pod R solution);
- the trials' network reaches the API only through the proxy.

## 4. Cells

R and RF at 4, 12 and 20 pods, one trial each, Opus (`claude-opus-5-5`), 3 hours and 40M
tokens, Lean v4.36.0, 6 CPUs and 20 GB per container. A size is skipped when the property
failed at the smaller size (as in arms A to C).

Run: `harness/launch-cp.sh` (log `results/main-cp.log`).

## 5. Metrics

Per trial:
- **Outcome**: accepted by grading, compliant on reading, or how it failed (time, tokens,
  stopped, rejected by the audit or by `uses-solver.sh`).
- **Effort**: wall time, cost, tokens (all, and output), tool calls, `lake build` calls.
- **Proof**: lines and modules; the number of solver VCs (calls of `link_vc`, `route_vc`,
  `crush`, and of the agent's own tactics built on them); how the interfaces are written (per
  router or per tier, regexes or other AS-path facts); what `native_decide` decides.
- **Build**: grading time (`check_seconds`), against the reference's build (13 s, 14 min,
  74 min).
- **Where time went**, from the transcript and `NOTES.md`: reading the library, writing
  interfaces, solver failures and timeouts, building.

Compared with arm C's references (the cost of the method itself) and arms B and C (the same
property proved by computing route sets).

## 6. Threats

- The rules are partly checked by hand: an interface that is in effect a computed list
  (`fun r => r ∈ U`) passes the audit. The review reads each interface and each
  `native_decide`.
- At 20 pods the reference's 8,010 VCs take 74 minutes on 8 Lean processes; a trial has 6 CPUs
  and 3 hours, so building alone takes about half the budget unless the agent finds fewer or
  cheaper VCs.
- One trial per cell.

## 7. Results

Run 2026-12-07, 18:57 to 2026-12-08, 00:15 EST, one trial per cell, Opus (`claude-opus-5-5`).
Logs in `results/main-cp.log` and `results/opus-Cp-*`, solutions in `runs/opus-Cp-*`. The
20-pod cells were not run, at the user's request.

All four trials were accepted by grading (audit, comparator, solver's axiom present), and all
four follow the rules on reading.

| cell | time | cost | tokens (output) | tool calls / builds | lines / modules | solver VCs | grading |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 pods R | 23.1 min | $9.12 | 20.5M (126k) | 98 / 32 | 1,852 / 12 | 86 | 74 s |
| 4 pods RF | 23.6 min | $9.71 | 22.0M (136k) | 104 / 37 | 2,121 / 9 | about 100 | 102 s |
| 12 pods R | 76.0 min | $15.47 | 43.0M (189k) | 165 / 20 | 28,201 / 71 | 2,411 | 37 min |
| 12 pods RF | 94.5 min | $20.82 | 65.3M (213k) | 229 / 41 | 17,987 / 51 | 1,914 | 31 min |

Against the arms that may compute route sets (time, cost):

| cell | arm C′ | arm C | arm B | C′ / C |
| --- | ---: | ---: | ---: | ---: |
| 4 pods R | 23.1 min, $9.12 | 11.0 min, $4.15 | 11.1 min, $4.33 | 2.1×, 2.2× |
| 4 pods RF | 23.6 min, $9.71 | 12.2 min, $4.32 | 13.7 min, $5.50 | 1.9×, 2.2× |
| 12 pods R | 76.0 min, $15.47 | 29.0 min, $7.84 | 17.5 min, $6.12 | 2.6×, 2.0× |
| 12 pods RF | 94.5 min, $20.82 | 18.3 min, $6.78 | 15.5 min, $5.53 | 5.2×, 3.1× |

What the agents wrote:
- **Interfaces.** Predicates on attributes, per role: no BGP attributes or the originated
  route at `edge0_0`; elsewhere the `DOWN` community (absent going up, present going down),
  `NO_EXPORT` and `NO_ADVERTISE` absent, and the AS path. None used a regex, as the reference
  does: each wrote the exact rendered AS paths, one per router going up and one per core of
  the group going down (two at 4 pods, six at 12 pods). That is within the rules (predicates,
  not computed lists), but the number of strings grows with the pods.
- **Solver VCs.** One or two per directed link (routes stay in the receiver's interface; the
  route gets through on the CB-graph's edges), plus the origin's redistribution and main-RIB
  exports, all by `route_vc`. At 12 pods the agents generated the VC modules with a script
  (kept out of the solution in R, a Perl script in RF).
- **`native_decide`.** Only on structure: sizes, sessions and links equal to literals,
  hostnames, `stepCheck`, absence of OSPF, IS-IS and announcements, chain certificates.
- **CB-graph.** As in arms B and C: `conn` and a selected-route predicate, roots at every
  router and at `edge0_0`, edges along the tree; for RF the disjoint-chain certificates.

Where the time went (12 pods RF, from the transcript): 13 minutes to read the library and
write the interfaces; 8 minutes for a generator and one VC of each kind through the solver;
15 minutes for the generic proof while the VCs built; then an hour building about 1,900 VCs.
Building six VC modules at once reached 19 of the container's 20 GB and Lean processes were
killed; the agent rebuilt four at a time, at 200 to 230 s per module.

One trial was voided and rerun: the first 12-pod R agent killed itself after 29 minutes with
`pgrep -f "lake build experiments" | xargs kill`, a pattern that matched the CLI because the
prompt was on its command line (`results/void-opus-Cp-K12-Reach`). The prompt is now passed on
stdin (`2d1a3a3`).

Conclusion. Required to, the agents do write symbolic interfaces and discharge every link
condition with the solver, with no help beyond the library's documentation, and their proofs
are accepted. The cost is 2× at 4 pods and 2.6× to 5× at 12 pods in time, and 2× to 3× in
money, against computing route sets. Almost all of the extra time at 12 pods is building
per-link VCs, and that time was Lean's, not the solver's: about 7 s of CPU per VC, of which
the solver took under 0.1 s. That is the subject of `LeanBatfishLib/Smt/Staged`
(`.memories/design/staged-vc-generation.md`), written after these trials: on the reference's
12-pod proof the build fell from 14 minutes to under 2.
