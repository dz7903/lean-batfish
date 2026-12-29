import experiments.fattree.spec.paths.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Glue
import experiments.fattree.runs.trial.Steps

/-!
# Every edge router reaches an external prefix (4 pods)

The proof: the invariant `Inv` holds at all times (`inv_step`); then four stages, each from
some time on (`stage`, under the fair schedule): every router has updated (`Post`), every core
selects a route for `p` (`core_step`), then every aggregation router (`aggr_step`), then every
edge router (`edge_step`).
-/

namespace FatTree.Paths.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Paths.K4.Trial

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  intro ψ hf env henv
  let S := network.system
  have hinv : ∀ s i, Inv p t i (S.run ψ env network.init s i) :=
    S.run_invariant_adm (Announced network p t) (Inv p t) network.init inv_init
      (fun i Y x hx hY => inv_step hp h1 h8 i Y x hx hY) ψ env henv
  -- Stage 1: every router has updated.
  obtain ⟨T1, hT1⟩ := stage S (Announced network p t) ψ hf env henv network.init
    (fun i x => Inv p t i x) (fun i x => Inv p t i x ∧ Post p i x) 0 (fun s _ i => hinv s i)
    (fun i Y x hx hY => ⟨inv_step hp h1 h8 i Y x hx hY, post_step hp h1 h8 i Y x hx hY⟩)
  -- Stage 2: the cores.
  obtain ⟨T2, hT2⟩ := stage S (Announced network p t) ψ hf env henv network.init
    (fun i x => Inv p t i x ∧ Post p i x)
    (fun i x => Inv p t i x ∧ Post p i x ∧ (IsCore network i → Has p x)) T1 hT1
    (fun i Y x hx hY => ⟨inv_step hp h1 h8 i Y x hx (fun k => (hY k).1),
      post_step hp h1 h8 i Y x hx (fun k => (hY k).1), core_step hp h1 h8 i Y x hx hY⟩)
  -- Stage 3: the aggregation routers.
  obtain ⟨T3, hT3⟩ := stage S (Announced network p t) ψ hf env henv network.init
    (fun i x => Inv p t i x ∧ Post p i x ∧ (IsCore network i → Has p x))
    (fun i x => Inv p t i x ∧ Post p i x ∧ (IsAggr i → Has p x)) T2 hT2
    (fun i Y x hx hY => ⟨inv_step hp h1 h8 i Y x hx (fun k => (hY k).1),
      post_step hp h1 h8 i Y x hx (fun k => (hY k).1), aggr_step hp h1 h8 i Y x hx hY⟩)
  -- Stage 4: the edge routers.
  obtain ⟨T4, hT4⟩ := stage S (Announced network p t) ψ hf env henv network.init
    (fun i x => Inv p t i x ∧ Post p i x ∧ (IsAggr i → Has p x))
    (fun i x => IsEdge network i → Has p x) T3 hT3
    (fun i Y x hx hY => edge_step hp h1 h8 i Y x hx hY)
  exact ⟨T4, fun s hs => requirement_of _ (hinv s) (hT4 s hs)⟩

end FatTree.Paths.K4
