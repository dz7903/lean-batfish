import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Graph

/-!
# V for the fat tree with 12 pods, policy `open`

By the CB-graph of `Graph.lean` (`SystemCBGraph.eventuallyStable`), instantiated with the fat
tree; its checks (`allOkB`) are evaluated by `native_decide`. The routes the invariant allows for
the destination are all valley-free, and every router reaches `has`.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open FatTree.Open.K12.Trial

theorem allOk : allOkB = true := by native_decide

theorem utdB_sound {l : List Nat} (h : utdB l = true) : FatTree.UpThenDown l := by
  simp only [utdB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, hup, hdown⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hup, hdown⟩

theorem vfB_sound {i : Fin network.size} {r : Route} (h : vfB i r = true) :
    FatTree.ValleyFree network i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, utdB_sound h⟩
  · cases h

theorem valley_free :
    network.system.EventuallyStable (Open network) network.init
      (ValleyFree.Requirement network) := by
  have h := allOk
  simp only [allOkB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hstep, hrouter⟩, hE⟩, hR⟩, hK⟩ := h
  refine stable network vfB hstep (fun i => hrouter i (List.mem_finRange i)) roots edges
    (fun r hr => ?_) hE (fun v => connected_of_mem_closure (hK v (List.mem_finRange v)).1) _ ?_
  · have := hR r hr
    simp only [rootOkB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  · intro Y hY hQ i
    refine ⟨?_, fun r hr => ?_⟩
    · obtain ⟨r, hr, hrb, _⟩ := hQ i
      exact ⟨r, hr, of_decide_eq_true hrb⟩
    · have hrb : blk r.network = true := by simp [blk, hr.2]
      have hrU : r ∈ U i := (Every.ofKeeps (hY i).1).2.2.1 r hr.1 hrb
      exact vfB_sound ((routerFacts (hrouter i (List.mem_finRange i))).vf r hrU hrb)

end FatTree.Open.K12
