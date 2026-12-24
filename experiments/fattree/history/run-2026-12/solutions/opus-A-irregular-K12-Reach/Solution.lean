import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Run

/-!
# R. Every router reaches the destination (12 pods, policy `irregular`)

See `NOTES.md` for the approach. The facts about the network are checked by computation
(`native_decide`); the argument is in `Core.lean` and `Run.lean`.
-/

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model

namespace Sol

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem facts_ok : network.routers.all (routerFacts network U) = true := by native_decide

theorem index_ok : indexFacts network = true := by native_decide

theorem tree_ok : treeCheck network U lvl root = true := by native_decide

theorem root_ok : network.routers.any (rootRouterOk U root) = true := by native_decide

theorem facts : Facts network U := ⟨stepCheck_ok, facts_ok, index_ok⟩

end Sol

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  intro ψ hψ env henv
  obtain ⟨T, hT⟩ := Sol.ev_all (fun i t => Sol.Sel (network.system.run ψ env network.init t i))
    (Sol.all_ev Sol.facts ψ hψ env network.init henv (fun k => Sol.inv_empty Sol.U k) Sol.lvl
      Sol.root Sol.tree_ok Sol.root_ok)
  exact ⟨T, fun t ht i => hT t ht i⟩

end FatTree.Irregular.K12
