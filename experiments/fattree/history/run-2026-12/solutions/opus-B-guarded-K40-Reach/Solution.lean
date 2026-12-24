import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Proof
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Chunk0
import experiments.fattree.runs.trial.Chunk1
import experiments.fattree.runs.trial.Chunk2
import experiments.fattree.runs.trial.Chunk3
import experiments.fattree.runs.trial.Chunk4
import experiments.fattree.runs.trial.Chunk5
import experiments.fattree.runs.trial.Chunk6
import experiments.fattree.runs.trial.Chunk7
import experiments.fattree.runs.trial.Chunk8
import experiments.fattree.runs.trial.Chunk9
import experiments.fattree.runs.trial.Chunk10
import experiments.fattree.runs.trial.Chunk11
import experiments.fattree.runs.trial.Chunk12
import experiments.fattree.runs.trial.Chunk13
import experiments.fattree.runs.trial.Chunk14
import experiments.fattree.runs.trial.Chunk15

/-!
# R. Every router reaches the destination (40 pods, policy `guarded`)

By the CB-graph of `experiments.fattree.runs.trial.Proof` (`FatTree.ReachCB.reach_of_checks`,
which concludes with `SystemCBGraph.eventuallyStable_chains`): its verification conditions are
proved once for any network, from checks evaluated on the fat tree (`native_decide`): the
routers' checks in `Chunk*.lean`, the CB-graph's in `Graph.lean`.
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  FatTree.ReachCB.reach_of_checks
    (FatTree.ReachCB.routers_of_list network reachTable reachChunks reach_cover (by
      intro p hp
      simp only [reachChunks, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      · exact reach_chunk0
      · exact reach_chunk1
      · exact reach_chunk2
      · exact reach_chunk3
      · exact reach_chunk4
      · exact reach_chunk5
      · exact reach_chunk6
      · exact reach_chunk7
      · exact reach_chunk8
      · exact reach_chunk9
      · exact reach_chunk10
      · exact reach_chunk11
      · exact reach_chunk12
      · exact reach_chunk13
      · exact reach_chunk14
      · exact reach_chunk15))
    reach_graph

end FatTree.Guarded.K40
