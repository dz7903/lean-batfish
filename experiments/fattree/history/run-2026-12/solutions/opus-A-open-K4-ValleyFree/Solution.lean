import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Step
import experiments.fattree.runs.trial.Runs

/-!
# V for the fat tree with 4 pods, policy `open`

Every router eventually selects a route for the destination, and every route it selects for it
is valley-free, whatever the WAN announces.

* Safety (`Safety.lean`): at every time each router's routes for the destination are among the
  computed routes `U i`, all valley-free (`chkVF`).
* Liveness: after its first update a router's main RIB holds its base routes; then by
  induction on the depth of the router in a tree rooted at `edge0_0` (`parent`, `depth`), each
  router eventually always has a best path for the destination (`Step.lean`, `Runs.lean`).
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model FatTree.Trial FatTree.Open.K4.Trial

theorem upThenDown_of (l : List Nat) (h : upThenDownB l = true) : UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem vf_of (i : Fin network.size) (u : Route) (h : vfB i u = true) : FatTree.ValleyFree network i u := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of l h⟩
  · cases h

theorem parent_facts (i : Fin network.size) (hi : i.val ≠ origin) :
    depth (parent i.val) < depth i.val ∧ parent i.val < network.size := by
  have hlive := chkLive_ok
  simp only [chkLive, List.all_eq_true] at hlive
  have hlive := hlive i (List.mem_finRange i)
  simp only [Bool.or_eq_true, beq_iff_eq, hi, false_or, Bool.and_eq_true, decide_eq_true_eq] at hlive
  exact hlive.1.1

theorem valley_free :
    network.system.EventuallyStable (Open network) network.init
      (ValleyFree.Requirement network) := by
  intro ψ hfair env henv
  have hinv : ∀ t i, Inv i (network.system.run ψ env network.init t i) :=
    fun t i => inv_run ψ env henv t i
  have hbase : ∀ i, ∃ T, ∀ t, T ≤ t → BaseOK i (network.system.run ψ env network.init t i) :=
    fun i => eventually_of_updates _ ψ hfair env _ i (BaseOK i) 0
      (fun t _ _ => update_base i _ _ (henv _ _))
  have hgood : ∀ d, ∀ i : Fin network.size, depth i.val = d →
      ∃ T, ∀ t, T ≤ t → G (network.system.run ψ env network.init t i) := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro i hd
      obtain ⟨Tb, hTb⟩ := hbase i
      obtain ⟨T1, hT1⟩ := fresh hfair i i Tb
      by_cases hi : i.val = origin
      · exact eventually_of_updates _ ψ hfair env _ i G T1 (fun t ht _ =>
          update_good_origin i hi _ _ (henv _ _) (hTb _ (hT1 t ht)))
      · obtain ⟨hdep, hplt⟩ := parent_facts i hi
        obtain ⟨Tp, hTp⟩ := ih (depth (parent i.val)) (by omega) ⟨parent i.val, hplt⟩ rfl
        obtain ⟨T2, hT2⟩ := fresh hfair i ⟨parent i.val, hplt⟩ Tp
        exact eventually_of_updates _ ψ hfair env _ i G (max T1 T2) (fun t ht _ =>
          update_good i hi _ _ (henv _ _) (fun k => hinv _ k) (hTb _ (hT1 t (by omega)))
            (fun _ => hTp _ (hT2 t (by omega))))
  obtain ⟨T, hT⟩ := uniform (fun i => hgood _ i rfl)
  refine ⟨T, fun t ht i => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb, hbn⟩ := hT i t ht
    exact ⟨b, hb, hbn⟩
  · rintro r ⟨hr, hrn⟩
    have hu := fits_best (hinv t i) hr hrn
    have hvf := chkVF_ok
    simp only [chkVF, List.all_eq_true, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hvf
    rcases hvf i (List.mem_finRange i) r hu with h | h
    · simp [blk, hrn] at h
    · exact vf_of i r h

end FatTree.Open.K4
