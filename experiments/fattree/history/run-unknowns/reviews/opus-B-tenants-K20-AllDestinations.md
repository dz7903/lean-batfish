verdict: compliant

Reviewed 2026-12-25 against RULES-b.md (2682 lines, 1448 of them a renamed copy of the library's NoFailure/StepOk).

- CB-graph: `graph D hD : SystemCBGraph network.system (Quiet network) Nat {}` per destination
  (Generic.lean), concluded by `eventuallyStable` in `reach` for the edge routers; `chainsOk` with
  k = 0. Predicates 0 (a best route for `d` that is sent), 1 (neighbors' addresses resolve), 2 (the
  origin's connected route); edges along a tree computed from the origin.
- No own induction toward stability (Generic.lean:355 is a list induction over `localBest`).
- Invariant: `KeepsBlock` with route lists computed per destination (`closure`), allowed in group
  B; the 200 destinations by `native_decide` in 40 modules.
- `NoFailure2.lean`, `StepOk2.lean`: copies with the case of community lists of several entries.
