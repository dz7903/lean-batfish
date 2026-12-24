import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOrigin
import experiments.fattree.runs.trial.Live

/-!
# R for the fat tree with 4 pods under the policy `open`

* Safety (`run_inv`): at every time, every route a router holds for the destination is one of
  a computed list `U i`, all originated by `edge0_0`; the WAN's routes for the destination are
  rejected by `FROM-WAN` (`importRoute_rejects`).
* Liveness (`evF_good`): along the tree `parentTab` from `edge0_0`, every router eventually
  always selects a route for the destination.
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Open network) network.init
      (ReachOrigin.Requirement network) := by
  intro ψ hfair env henv
  have hg : ∀ i : Fin network.size,
      Proof.EvF network.system ψ env network.init i (Proof.Good network.routers[i]) :=
    fun i => Proof.evF_good ψ env hfair henv (Proof.depthTab.getD i 0 + 1) i (by omega)
  obtain ⟨T, hT⟩ := Proof.eventually_fin
    (fun k s => Proof.Good network.routers[k] (network.system.run ψ env network.init s k)) hg
  refine ⟨T, fun t ht i => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb, hbn, _⟩ := hT t ht i
    exact ⟨b, hb, hbn⟩
  · intro r hr
    have hU := (Every.ofKeeps (Proof.run_inv ψ env henv t i).1).2.2.1 r hr.1
      (Proof.blk_iff.mpr hr.2)
    exact Proof.origin_of_U i.isLt hU hr.2

end FatTree.Open.K4
