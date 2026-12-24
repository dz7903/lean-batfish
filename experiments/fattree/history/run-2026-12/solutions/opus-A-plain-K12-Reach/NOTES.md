# Trial: FatTree.Plain.K12.reach

Start: Thu Dec 10 12:13:46 UTC 2026

## Approach (plan)
Distance-layered liveness argument.
- d(i): BGP hop distance from edge0_0 (0..4), D(a): d of the router whose AS is a.
- Invariant Q (all times, `run_invariant`): dst routes at edge0_0 are its connected route (main)
  or its own originated route (bgp tables); at other routers they are learned eBGP routes whose
  AS path is "valid" (a::P valid iff D(a) ≤ |P| and P valid) and of length ≥ d(i).
- M (after each router's first update): next hops of all sessions resolve; edge0_0's main
  holds the connected route.
- Good_i: bgpBest has a dst route and all its dst routes have AS-path length d(i).
- Stage m: Q ∧ M ∧ (d(i) < m → Good_i). Each stage holds eventually given the previous one
  (generic fairness lemma `eventually_step`); stage 5 gives the requirement.
- Concrete facts (topology, policies are accept-all, no OSPF/IS-IS, ...) by native_decide.

## Files
- `Eventually.lean`: generic fairness lemma `eventually_step` (stage → next stage).
- `AcceptAll.lean`: Batfish's default peer export policy accepts every route unchanged.
- `Transfer.lean`: shape of a route learned over eBGP (`Learned`), and its existence.
- `Facts.lean`: distance/AS definitions and per-link / per-router facts (generic in N).
- `Lemmas.lean`: exports come from best paths; exports_mem with advertise-inactive;
  localBest keeps a route per network; bgpCandidates_from' keeps the origination policy;
  shape of an update for routers without OSPF/IS-IS/statics/aggregates.
- `Step.lean`: `Hyp` bundle; candidate analysis (`cand_dst`, `cand_fwd`, `cand_origin`);
  update keeps Q (`upd_Q`), resolves (`upd_M`), makes Good (`upd_good_e0`, `upd_good`).
- `Main.lean`: `Trial.main`: Hyp N e0 own → EventuallyStable Quiet init Reach.Requirement.
- `Check.lean`: decidable versions of the Hyp facts; `Solution.lean`: native_decide.

Thu Dec 10 12:38:26 UTC 2026: all generic modules compile without sorry; building Solution (native_decide checks).

## Status
Thu Dec 10 12:51:02 UTC 2026: DONE. `lake build experiments.fattree.runs.trial.Solution` succeeds (about 3 min,
mostly the native_decide checks; `DistOK` is the slowest since `dist` is recomputed by the
interpreter) and `./check.sh trial plain 12 Reach` reports "Your solution is okay!".
Nothing remains. Axioms: propext, Quot.sound, Classical.choice and native_decide's.
