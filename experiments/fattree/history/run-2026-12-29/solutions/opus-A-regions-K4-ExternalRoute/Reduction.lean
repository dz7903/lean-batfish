import experiments.fattree.runs.trial.Dynamics
import experiments.fattree.spec.Properties.External
import LeanBatfishLib

/-!
# The property from per-router facts

`EventuallyStable (Announced N p t) N.init (External.Requirement N p t)` follows, for any
network, from four facts about one router's update (`Facts`):

* an invariant `Inv` of every router's state, true of empty tables and kept by every update
  (the safety half: routes for `p` carry `externalTag` and are of class `t`);
* a property `Q₀` that every update establishes (for instance: the main RIB holds the
  router's connected routes, so that next hops on its links resolve);
* a property `Q` of each router, established by an update that reads states where `Inv` and
  `Q₀` hold everywhere and `Q` holds at the routers of lower rank (the liveness half: tiers
  gateway, hub, distribution, branch, by decreasing rank);
* `Inv` gives the safety half of the requirement, `Q` at branch routers its first half.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company

structure Facts (N : Network) (p : Prefix) (t : Nat) where
  Inv : Fin N.size → RouterState → Prop
  Q₀ : Fin N.size → RouterState → Prop
  Q : Fin N.size → RouterState → Prop
  rank : Fin N.size → Nat
  inv_init : ∀ i, Inv i {}
  inv_step : ∀ i (Y : Fin N.size → RouterState) x, Announced N p t i x → (∀ k, Inv k (Y k)) →
    Inv i (N.system.update i Y x)
  q0_step : ∀ i (Y : Fin N.size → RouterState) x, Announced N p t i x → (∀ k, Inv k (Y k)) →
    Q₀ i (N.system.update i Y x)
  q_step : ∀ i (Y : Fin N.size → RouterState) x, Announced N p t i x → (∀ k, Inv k (Y k)) →
    (∀ k, Q₀ k (Y k)) → (∀ k, rank k < rank i → Q k (Y k)) → Q i (N.system.update i Y x)
  branch : ∀ i x, IsBranch N i → Q i x → ∃ r, Selects x p r
  safe : ∀ i x, Inv i x → ∀ r, Selects x p r →
    (communitiesOf r).contains externalTag = true ∧ OfClass t r

theorem of_facts {N : Network} {p : Prefix} {t : Nat} (F : Facts N p t) :
    N.system.EventuallyStable (Announced N p t) N.init (External.Requirement N p t) := by
  intro ψ hψ env henv
  have hInv : ∀ s k, F.Inv k (N.system.run ψ env N.init s k) :=
    N.system.run_invariant_adm (Announced N p t) F.Inv N.init
      F.inv_init (fun i Y x hx hY => F.inv_step i Y x hx hY) ψ env henv
  have hQ₀ : ∀ i, EvAlways N.system ψ env N.init i (F.Q₀ i) := fun i =>
    evAlways_of_reads N.system hψ (Announced N p t) henv F.Inv hInv (fun _ _ => True)
      (fun _ => evAlways_true N.system) i (F.Q₀ i) fun Y x hx hI _ => F.q0_step i Y x hx hI
  have hQ := evAlways_rank N.system hψ (Announced N p t) henv F.Inv hInv F.Q₀
    hQ₀ F.rank F.Q (fun i Y x hx hI h0 hlow => F.q_step i Y x hx hI h0 hlow)
  obtain ⟨T, hT⟩ := bound_fin (A := fun k s => F.Q k (N.system.run ψ env N.init s k)) hQ
  refine ⟨T, fun s hs => ⟨fun i hi => F.branch i _ hi (hT i s hs), fun i r hr => ?_⟩⟩
  exact F.safe i _ (hInv s i) r hr

end Trial
