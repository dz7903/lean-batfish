import Crush.Frontend.Tactic
import experiments.fattree.spec.paths.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Table
import experiments.fattree.runs.trial.Classes

/-!
# Every edge router reaches an external prefix (4 pods)

The proof is a `ReachSpec` (`Interfaces`): symbolic interfaces by tier and class, whose link
conditions the SMT solver proves in `Table` (`link_classes`). `ReachSpec.eventuallyStable` builds the
CB-graph (`PrefixProof`) and concludes. What is left here is that the setting gives what the
interfaces assume of announcements, and that the interfaces give the requirement.
-/

namespace FatTree.Paths.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged FatTree.Paths.K4.Trial

/-- The structural facts, by evaluation of the network: no route in them. -/
theorem structure_ok :
    fspec.netOk network = true ∧ network.baseIn fabricBlocks = true ∧
    fspec.reachOk network 2 (fun v => decide (12 ≤ v)) = true ∧
    (∀ i : Fin network.size, (tier (hostOf network i) == some 0) = decide (12 ≤ i.val)) ∧
    (∀ i : Fin network.size, (tier (hostOf network i) == some 2) = (tierOf i.val == 2)) := by
  native_decide

theorem net_eq : network = Network.ofSnapshot fspec.snapshot := rfl

theorem table_eq : fspec.table network = ftable := rfl

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  obtain ⟨hnet, hbase, hreach, hedge, hcore⟩ := structure_ok
  have hc : t ∈ fspec.cases := by
    simp only [fspec, List.mem_cons, List.not_mem_nil, or_false]
    omega
  refine ReachSpec.eventuallyStable (S := fspec) (c := t) net_eq hnet (table_eq ▸ ftable_ok) ?_ hc
    (Network.base_ne hbase hp) ?_ ?_ ?_ hreach _ ?_
  · -- The interfaces hold BGP routes only.
    intro i r h
    exact ⟨h.1, h.2.1⟩
  · -- An announcement has its sender's address as next hop.
    intro i x hx a ha
    obtain ⟨network, asPath, communities, med, origin, he⟩ := hx.1 a ha
    rw [he]
    rfl
  · -- An announcement of the prefix satisfies `Ann`.
    intro i x hx a ha hn
    obtain ⟨network, asPath, communities, med, origin, he⟩ := hx.1 a ha
    have hio := hx.2.1 a ha hn
    rw [he] at hio hn ⊢
    have : network = p := hn
    subst this
    exact ann_of hp hio
  · -- The cores hear the prefix from the WAN.
    intro i x hi hx
    have : IsCore network i := by
      have := hcore i
      simp only [fspec] at hi
      rw [hi] at this
      exact beq_iff_eq.mp this
    exact hx.2.2 this
  · -- The interfaces give the requirement.
    intro X hsel hP
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have h12 : 12 ≤ i.val := by
        have := hedge i
        rw [show (tier (hostOf network i) == some 0) = true from beq_iff_eq.mpr hi] at this
        exact of_decide_eq_true this.symm
      obtain ⟨r, hr, hn⟩ := hsel i (decide_eq_true h12)
      exact ⟨r, hr, hn⟩
    · obtain ⟨h, hf⟩ := hP i r hr.1 hr.2
      obtain ⟨_, _, hext, _⟩ := h
      exact ⟨by rw [externalTag_eq]; exact hext,
        (classOk_iff t r).mp (classOk_of_facets h1 h8 fun q hq => hf q hq)⟩

end FatTree.Paths.K4
