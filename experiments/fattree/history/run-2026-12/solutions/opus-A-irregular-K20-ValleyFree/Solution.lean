import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Live

/-!
# V. Every router reaches the destination along a valley-free path (20 pods, policy `irregular`)

The proof is `FatTree.Irregular.K20.Sol.main`, for any network that passes the computed checks
(`Sol.Checks`), applied to `network`, which passes them (`Facts.lean`, by evaluation).
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  Sol.main ⟨Sol.f_index, Sol.f_blockD, Sol.f_simple, Sol.f_misc, Sol.f_base, Sol.f_origin,
    Sol.f_sel, Sol.f_par, Sol.f_vf, Sol.f_step⟩

end FatTree.Irregular.K20
