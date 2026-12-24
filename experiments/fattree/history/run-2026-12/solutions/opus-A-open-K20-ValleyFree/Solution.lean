import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Proof
import experiments.fattree.runs.trial.Checks

/-!
# V. Every router reaches the destination along a valley-free path, whatever comes from outside (20 pods, policy `open`)

See `NOTES.md` for the approach.
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Open network) network.init
      (ValleyFree.Requirement network) := by
  intro ψ hfair env henv
  have hinv := Trial.inv_run Trial.check_basic Trial.check_block ψ env henv
  obtain ⟨T, hT⟩ := Trial.gather (fun i => Trial.live_all Trial.check_basic Trial.check_block
    Trial.check_root Trial.check_live ψ hfair env henv _ i rfl)
  refine ⟨T, fun t ht i => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb, hbn, _⟩ := hT i t ht
    exact ⟨b, hb, hbn⟩
  · intro r ⟨hr, hrn⟩
    have hin : Trial.blk r.network = true := Trial.blk_iff.mpr hrn
    have hrU := (Every.ofKeeps (hinv t i).1).2.2.1 r hr hin
    have hvf := List.all_eq_true.mp Trial.check_vf i (List.mem_finRange i)
    have := Array.all_eq_true'.mp hvf r hrU
    simp only [hin, Bool.not_true, Bool.false_or] at this
    exact Trial.valleyFree_of this

end FatTree.Open.K20
