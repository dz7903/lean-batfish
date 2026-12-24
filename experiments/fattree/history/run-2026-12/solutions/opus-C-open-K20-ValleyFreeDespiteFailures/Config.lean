import experiments.fattree.runs.trial.Defs

/-!
# The configurations of the routers are the snapshot's

`Network.build` keeps the snapshot's configurations (`config_mem_of_ofSnapshot`), and the
hostnames tell them apart, so router `i` has the `i`-th configuration of the snapshot
(`configAt snapshot i`), on which the verification conditions of the links are stated.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The hostnames: unique in the snapshot, and router `i`'s is the `i`-th configuration's. -/
def hostsOk (N : Network) (s : Snapshot) : Bool :=
  (List.finRange N.size).all fun i =>
    decide (i.val < s.configs.size) &&
    uniqueHost s (s.configs[i.val]!).hostname &&
    N.routers[i].config.hostname == (s.configs[i.val]!).hostname &&
    N.routers[i].index == i.val

theorem hosts_check : hostsOk network snapshot = true := by native_decide

theorem config_eq_of {N : Network} {s : Snapshot} (hN : N = Network.ofSnapshot s)
    (h : hostsOk N s = true) (i : Fin N.size) : N.routers[i].config = configAt s i := by
  have h := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hlt, hu⟩, hn⟩, _⟩ := h
  have hmem : N.routers[i].config ∈ s.configs := by
    subst hN; exact config_mem_of_ofSnapshot s i
  rw [configAt_eq, getElem!_pos s.configs i.val hlt] at *
  exact config_eq_of_hostname s hmem hlt hu hn

theorem index_eq_of {N : Network} {s : Snapshot} (h : hostsOk N s = true) (i : Fin N.size) :
    N.routers[i].index = i.val := by
  have h := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem config_eq {N : Network} (hN : N = network) (i : Fin N.size) :
    N.routers[i].config = configAt snapshot i :=
  config_eq_of hN (hN ▸ hosts_check) i

theorem index_eq {N : Network} (hN : N = network) (i : Fin N.size) : N.routers[i].index = i.val :=
  index_eq_of (hN ▸ hosts_check) i

end FatTree.Open.K20.Sol
