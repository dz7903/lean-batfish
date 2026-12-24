import experiments.fattree.runs.trial.Main
import experiments.fattree.runs.trial.Temporal

/-! The property, from the facts the computation establishes. -/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning LeanBatfish.Theory

variable {N : Network}

theorem fromOrigin_of {r : Route} (h : fromOriginB r = true) : FromOrigin r := by
  unfold fromOriginB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    split at h
    · rename_i re hre
      exact ⟨re, hre, h⟩
    · cases h

theorem mem_U {i : Nat} {x : Route} (h : x ∈ U i) : ∃ us ∈ Utab, x ∈ us := by
  unfold U Array.getD at h
  split at h
  · exact ⟨_, Array.getElem_mem _, h⟩
  · simp at h

theorem sender_lt {r : Router} {l : BgpLink} (h : propB N r l = true) : l.sender < N.size := by
  unfold propB at h
  split at h
  · cases h
  · rename_i k hk
    exact (Array.getElem?_eq_some_iff.mp hk).1

theorem reach_of_facts (F : Facts N) :
    N.system.EventuallyStable (Open N) N.init (ReachOrigin.Requirement N) := by
  intro ψ hfair env henv
  have hinv := inv_run F ψ env henv
  have hbase : ∀ i, EF N.system ψ env N.init i (fun st => BaseIn i st ∧ Conn i st) :=
    fun i => stable_EF hfair ⟨0, fun t _ _ => upd_base F i _ _ (henv _ _)⟩
  have hgood : ∀ d, ∀ i : Fin N.size, depth i = d → EF N.system ψ env N.init i Good := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
    intro i hd
    have hl := F.live _ (Array.getElem_mem (xs := N.routers) i.isLt)
    unfold liveB at hl
    simp only [Bool.or_eq_true, beq_iff_eq, Array.any_eq_true', Bool.and_eq_true,
      decide_eq_true_eq] at hl
    rw [show (N.routers[(i : Nat)]'i.isLt).index = i.val from idx_eq F i] at hl
    rcases hl with hor | ⟨l, hl, hlt, hprop⟩
    · obtain ⟨T1, hT1⟩ := reads_EF hfair (hbase i) i
      exact stable_EF hfair ⟨T1, fun t ht _ =>
        upd_origin F i hor _ _ (henv _ _) (hT1 (t + 1) (by omega)).1⟩
    · have hs := sender_lt hprop
      have ihk := ih (depth l.sender) (by rw [← hd]; exact hlt) ⟨l.sender, hs⟩ rfl
      obtain ⟨T1, hT1⟩ := reads_EF hfair ihk i
      obtain ⟨T2, hT2⟩ := reads_EF hfair (hbase i) i
      exact stable_EF hfair ⟨max T1 T2, fun t ht _ =>
        upd_good F i l hl hprop hs _ _ (henv _ _) (fun k => hinv _ k)
          (hT2 (t + 1) (by omega)).2 (hT1 (t + 1) (by omega))⟩
  obtain ⟨T, hT⟩ := combine (P := fun i t => Good (N.system.run ψ env N.init t i))
    (fun i => hgood _ i rfl)
  refine ⟨T, fun t ht i => ⟨?_, ?_⟩⟩
  · obtain ⟨r, hr, hn, _⟩ := hT t ht i
    exact ⟨r, hr, hn⟩
  · rintro r ⟨hr, hn⟩
    have hrU := (Every.ofKeeps (hinv t i)).2.2.1 r hr (by simp [InBlock, blk, hn])
    obtain ⟨us, hus, hx⟩ := mem_U hrU
    have := F.orig us hus r hx
    simp only [blk, hn, beq_self_eq_true, Bool.not_true, Bool.false_or] at this
    exact fromOrigin_of this

end FatTree.Open.K20.Trial
