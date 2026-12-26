import experiments.fattree.spec.exits.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Main

/-!
# Every edge router reaches an external prefix (4 pods): the proof

See `NOTES.md` for the approach. In short:

* every router's routes for `p` keep the external mark and the tenants' communities, at every
  time (`FatTreeProof.inv_always`), by a symbolic evaluation of the routing policies on what is
  known of a route's communities (`Sym.lean` and its soundness);
* every router, edge routers in particular, holds a route for `p` from some time on
  (`FatTreeProof.all_eventually_list`): cores from the WAN, then aggregation routers over a link
  open to every tenant, then edge routers.
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) := by
  intro ψ hfair env henv
  have hms := FatTreeProof.maskOf_mem hS hne
  obtain ⟨T, hT⟩ := FatTreeProof.all_eventually_list hms hp ψ hfair env henv (List.finRange network.size)
  refine ⟨T, fun t ht => ⟨fun i _ => ?_, fun i r hsel => ?_⟩⟩
  · obtain ⟨r, hr, hrp, _⟩ := hT t ht i (List.mem_finRange i)
    exact ⟨r, hr, hrp⟩
  · obtain ⟨hr, hrp⟩ := hsel
    have hinv := FatTreeProof.inv_always hms hp ψ hfair env henv t i
    exact FatTreeProof.rg_requirement hms (FatTreeProof.roleOf_mem i)
      (hinv.2.1 r (Array.mem_append.mpr (Or.inr hr)) hrp)

end FatTree.Exits.K4
