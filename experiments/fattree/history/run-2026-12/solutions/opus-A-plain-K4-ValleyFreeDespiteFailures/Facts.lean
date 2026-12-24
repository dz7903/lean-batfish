import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas

/-! The checked facts, in the forms the proof uses. -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

abbrev R (i : Fin network.size) : Router := network.routers[i]

theorem routerB_of (i : Fin network.size) : routerB i = true := by
  have := routers_ok
  simp only [List.all_eq_true] at this
  exact this i (List.mem_finRange i)

structure RouterFacts (i : Fin network.size) : Prop where
  index : (R i).index = i.val
  bgp : ∃ p, (R i).bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false
  ann : (R i).announcements = #[]
  exportRib : (R i).config.exportBgpFromBgpRib = true
  remote : ∀ l ∈ (R i).bgpLinks, ∀ l' ∈ (R i).bgpLinks,
    l.session.remoteIp = l'.session.remoteIp → l.sender = l'.sender
  sender : ∀ l ∈ (R i).bgpLinks, l.sender < network.size
  link : ∀ l ∈ (R i).bgpLinks, linkB i l = true
  learn : i.val ≠ 12 → learnB i = true
  valley : valleyB i = true

theorem facts (i : Fin network.size) : RouterFacts i := by
  have h := routerB_of i
  simp only [routerB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hbgp⟩, hann⟩, hagg⟩, hmp⟩, hexp⟩, hrem⟩, hsnd⟩, hlink⟩, hlearn⟩, hval⟩ := h
  refine ⟨hidx, ?_, ?_, hexp, ?_, hsnd, hlink, ?_, hval⟩
  · cases hp : (R i).bgp with
    | none =>
      have e : (R i).bgp = network.routers[i.val].bgp := rfl
      rw [e] at hp; simp [hp] at hbgp
    | some p =>
      simp only [hp, Option.map_some, Option.getD_some, Array.isEmpty_iff, Bool.not_eq_true'] at hagg hmp
      exact ⟨p, rfl, hagg, hmp⟩
  · simpa using hann
  · intro l hl l' hl' he
    rcases hrem l hl l' hl' with h | h
    · simp [he] at h
    · simpa using h
  · intro hne
    rcases hlearn with h | h
    · exact absurd h hne
    · exact h

theorem block_of (i : Fin network.size) :
    network.blockRouterCheck blk U (fun _ _ => #[]) (R i) = true := by
  have := block_ok
  simp only [Array.all_eq_true_iff_forall_mem] at this
  exact this _ (Array.getElem_mem _)

theorem fwd_of (i : Fin network.size) : fwdRouterB (R i) = true := by
  have := fwd_ok
  simp only [Array.all_eq_true_iff_forall_mem] at this
  exact this _ (Array.getElem_mem _)

end FatTree.Plain.K4.Sol
