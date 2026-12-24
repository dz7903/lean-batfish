import experiments.fattree.runs.trial.Defs

/-!
# The checks, evaluated, as facts
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

theorem allChecks_ok : allChecks = true := by native_decide

theorem checks : N.stepCheck = true ∧ indexCheck = true ∧ linkCheck = true ∧ blockCheck = true ∧
    fwdCheck = true ∧ wanCheck = true ∧ multipathCheck = true ∧ postCheck = true ∧
    otherCheck = true ∧ vfCheck = true ∧ rootCheck = true ∧ reachCheck = true := by
  have h := allChecks_ok
  simp only [allChecks, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem stepCheck_ok : N.stepCheck = true := checks.1

theorem idx (i : Fin N.size) : N.routers[i].index = i.val := by
  have h := checks.2.1
  simp only [indexCheck, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at h
  exact h i

theorem bgp_some (i : Fin N.size) : ∃ p, N.routers[i].bgp = some p := by
  have h := checks.2.2.1
  simp only [linkCheck, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true] at h
  exact Option.isSome_iff_exists.mp (h i).1

theorem link_ok (i : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) :
    l.sender < N.size ∧ l.sender ≠ i.val := by
  have h := checks.2.2.1
  simp only [linkCheck, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    Array.all_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact (h i).2 l hl

theorem block_ok (i : Fin N.size) :
    N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[i] = true := by
  have h := checks.2.2.2.1
  simp only [blockCheck, Array.all_eq_true'] at h
  exact h _ (Array.getElem_mem _)

theorem fwd_ok (i : Fin N.size) : fwdRouterB N.routers[i] = true := by
  have h := checks.2.2.2.2.1
  simp only [fwdCheck, Array.all_eq_true'] at h
  exact h _ (Array.getElem_mem _)

theorem wan_ok (i : Fin N.size) {e : Ip × Bgp.Session} (he : e ∈ N.routers[i].externalPeers) :
    ∃ pol, e.2.localEnd.af.importPolicy.bind N.routers[i].config.routingPolicies.find? = some pol ∧
      firstDenies N.routers[i].config pol dst = true := by
  have h := checks.2.2.2.2.2.1
  simp only [wanCheck, Array.all_eq_true'] at h
  have h := h _ (Array.getElem_mem _) e he
  split at h
  · exact ⟨_, by assumption, h⟩
  · contradiction

theorem multipath_ok (i : Fin N.size) {p : BgpProcess} (hp : N.routers[i].bgp = some p) :
    (Bgp.ribSettings p).multipath = false := by
  have h := checks.2.2.2.2.2.2.1
  simp only [multipathCheck, Array.all_eq_true'] at h
  have h := h _ (Array.getElem_mem (i := i.val) i.isLt)
  simp only [Fin.getElem_fin] at hp
  rw [hp] at h
  simpa using h

theorem post_ok (i : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) :
    ∃ b ∈ N.routers[i].base, b.nonRouting = false ∧
      b.network = Prefix.make l.session.remoteIp b.network.len := by
  have h := checks.2.2.2.2.2.2.2.1
  simp only [postCheck, Array.all_eq_true', Array.any_eq_true', Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h
  exact h _ (Array.getElem_mem _) l hl

theorem other_ok (i : Fin N.size) (hne : i.val ≠ e00) :
    (∀ b ∈ N.routers[i].base, blk b.network = false) ∧
      ∀ x ∈ U i.val, blk x.network = true → x.nonRouting = false ∧ x.bgp.isSome = true := by
  have h := checks.2.2.2.2.2.2.2.2.1
  simp only [otherCheck, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq, Bool.and_eq_true, Array.all_eq_true', Bool.not_eq_true'] at h
  rcases h i with h | ⟨h1, h2⟩
  · exact absurd h hne
  · refine ⟨h1, fun x hx hb => ?_⟩
    rcases h2 x hx with h | h
    · rw [hb] at h; cases h
    · exact h

theorem vf_ok (i : Fin N.size) {r : Route} (hr : r ∈ U i.val) (hb : blk r.network = true) :
    vfB i r = true := by
  have h := checks.2.2.2.2.2.2.2.2.2.1
  simp only [vfCheck, List.all_eq_true, List.mem_finRange, true_implies, Array.all_eq_true',
    Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h i r hr with h | h
  · rw [hb] at h; cases h
  · exact h

theorem size_eq : N.size = 20 := by native_decide

theorem root_ok : rootCheck = true := checks.2.2.2.2.2.2.2.2.2.2.1

theorem reach_ok : reachCheck = true := checks.2.2.2.2.2.2.2.2.2.2.2

end FatTree.Open.K4.Trial
