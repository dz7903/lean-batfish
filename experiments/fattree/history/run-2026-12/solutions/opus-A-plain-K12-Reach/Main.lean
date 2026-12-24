import experiments.fattree.runs.trial.Step
import experiments.fattree.runs.trial.Eventually

/-!
# Every router eventually selects a route for the destination

For any network with the facts `Hyp`: stage by stage, routers at distance `d` from the origin
eventually select routes of AS-path length `d` forever.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

variable {N : Network} {e0 : Nat} {own : Route}

/-- Stage `m`: the invariant, resolution, and good selections up to distance `m - 1`. -/
def Stage (N : Network) (e0 : Nat) (own : Route) (m : Nat) (i : Fin N.size) (x : RouterState) :
    Prop :=
  Q N e0 own i x ∧ M N e0 i x ∧ (dist N e0 i < m → Good N e0 i x)

theorem main (H : Hyp N e0 own) :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.Reach.Requirement N) := by
  intro ψ hfair env henv
  have henv' : ∀ t i, env t i = #[] := fun t i => henv t i
  have hQall : ∀ t (k : Fin N.size), Q N e0 own k (N.system.run ψ env N.init t k) :=
    N.system.run_invariant_adm (FatTree.Quiet N) (fun k x => Q N e0 own k x) N.init
      (fun i => Q_empty N e0 own i)
      (fun i Y x hx hY => by
        have : x = #[] := hx
        subst this
        exact upd_Q H i Y hY) ψ env henv
  have hstage : ∀ m, ∃ T, ∀ t, T ≤ t → ∀ i,
      Stage N e0 own m i (N.system.run ψ env N.init t i) := by
    intro m
    induction m with
    | zero =>
      refine eventually_step N.system ψ hfair env N.init (fun k x => Q N e0 own k x) _
        ⟨0, fun t _ k => hQall t k⟩ ?_
      intro i Y t hY
      rw [henv']
      exact ⟨upd_Q H i Y hY, upd_M H i Y hY, fun h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      refine eventually_step N.system ψ hfair env N.init (Stage N e0 own m) _ ih ?_
      intro i Y t hY
      rw [henv']
      have hQ : ∀ k : Fin N.size, Q N e0 own k (Y k) := fun k => (hY k).1
      refine ⟨upd_Q H i Y hQ, upd_M H i Y hQ, fun hlt => ?_⟩
      by_cases hi : i.val = e0
      · exact upd_good_e0 H i hi Y hQ (hY i).2.1
      · exact upd_good H i hi Y hQ (hY i).2.1 fun k hk => (hY k).2.2 (by omega)
  obtain ⟨T, hT⟩ := hstage 5
  refine ⟨T, fun t ht i => ?_⟩
  obtain ⟨r, hr, hrn⟩ := ((hT t ht i).2.2 (by have := H.dist_le i; omega)).1
  exact ⟨r, hr, hrn⟩

end Trial
