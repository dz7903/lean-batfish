import experiments.fattree.runs.trial.Assemble
import experiments.fattree.runs.trial.Qsort

/-!
# Every edge router reaches an external prefix despite failures (40 pods)

The proof uses a converges-before graph (`Graph.lean`): its conclusion comes from
`LeanBatfish.Theory.SystemCBGraph.eventuallyStableExcept`, applied to the failed links
`bothWays network F`; connectivity without the roots and edges that rely on failed links
(including the cores in `W`, whose roots are absent) comes from certificates of 8
router-disjoint chains core → aggregation → edge per edge router, checked by evaluation
(`CertCheck.lean`). The local verification conditions are proved in `Reduce.lean` from the
router-level lemmas (`StepOk2`, `Inv`, `Live`) and the session-level facts (`Assemble`,
`SessFacts`, `Good`, `Session`, `PolicyAb`, `Comms`, `Qsort`). See `NOTES.md`.
-/

namespace FatTree.Exits.K40

open LeanBatfish LeanBatfish.Model

theorem external_route_despite_failures (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 7) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) :=
  external_route_despite_failures_of_sessions p S hS hne h2 F hF W hk (Trial.GoodS S)
    (Trial.sessionFacts Trial.qsortMem p hp S hS hne h2 W) (Trial.checks p hp)

end FatTree.Exits.K40
