import experiments.fattree.runs.trial.Checks

/-! The checks, as facts. -/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

theorem f_step : network.stepCheck = true := by native_decide

theorem f_index : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

theorem f_blockD : ∀ i : Fin network.size,
    network.blockRouterCheck blockD UD menu0 network.routers[i] = true := by native_decide

theorem f_blockC : ∀ i : Fin network.size,
    network.blockRouterCheck blockC UC menu0 network.routers[i] = true := by native_decide

theorem f_conn : ∀ i : Fin network.size, ∀ ip ∈ nhIps i.val, ∃ c ∈ network.routers[i].base,
    c.network = Prefix.make ip ⟨31, by decide⟩ ∧ c.nonRouting = false := by native_decide

theorem f_connFwd : ∀ i : Fin network.size, ∀ y ∈ UC i.val, blockC y.network = true →
    y.nonForwarding = false := by native_decide

end FatTree.Irregular.K4.Trial
