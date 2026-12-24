import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Select

/-! What one update does: the invariants, and how routes for the destination spread. -/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model FatTree.Trial

variable {N : Network}

/-! ## The checks, unpacked -/

theorem checks_parts (h : allChecks N = true) :
    (∀ r ∈ N.routers, N.blockRouterCheck blk U menu r = true) ∧ valleyCheck = true ∧
    (∀ r ∈ N.routers, routerFacts r = true) ∧ edgesCheck = true ∧ N.stepCheck = true ∧
    (∀ i : Fin N.size, perRouter N i = true) ∧ E < N.size := by
  simp only [allChecks, Bool.and_eq_true, Array.all_eq_true', List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun i => h6 i (List.mem_finRange i), h7⟩

theorem per_parts (h : perRouter N i = true) :
    N.routers[i].index = i.val ∧ (∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val) ∧
    (N.routers[i].base.all (outsideB blk ·.network) = true →
      ∀ y ∈ U i, blk y.network = true → y.nonRouting = false → y.admin = 20 ∧ y.metric = 0) ∧
    (i.val = E → eOrig N.routers[i] = true) := by
  simp only [perRouter, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', bne_iff_ne, ne_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, fun hb y hy hblk hnr => ?_, fun he => ?_⟩
  · rcases h3 with h3 | h3
    · rw [hb] at h3; cases h3
    · have := h3 y hy
      simp [hblk, hnr] at this
      exact this
  · rcases h4 with h4 | h4
    · exact absurd he h4
    · exact h4

theorem facts_parts {r : Router} (h : routerFacts r = true) :
    r.config.keepsAdmin = true ∧ r.announcements = #[] ∧ r.externalPeers = #[] ∧
    ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false ∧
    ∀ l ∈ r.bgpLinks, 20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) := by
  unfold routerFacts at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true', Array.all_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩ := h
    exact ⟨h1, h2, h3, p, hp, h4, h5, h6⟩
  · simp at h

/-! ## Invariants -/

/-- Best paths that route have at least the distance of eBGP. -/
def AdminOK (x : RouterState) : Prop := ∀ b ∈ x.bgpBest, b.nonRouting = false → 20 ≤ b.admin

/-- At a router with no base route for the destination, best paths for the destination that
route are active in the main RIB. -/
def ActOK (N : Network) (i : Nat) (x : RouterState) : Prop :=
  ∀ r, N.routers[i]? = some r → r.base.all (outsideB blk ·.network) = true →
    ∀ b ∈ x.bgpBest, blk b.network = true → b.nonRouting = false →
      (Rib.ofRoutes x.main).isActive b = true

def Inv (N : Network) (i : Nat) (x : RouterState) : Prop :=
  KeepsBlock blk (U i) x ∧ AdminOK x ∧ ActOK N i x

theorem inv_empty (i : Nat) : Inv N i {} :=
  ⟨keepsBlock_empty, fun _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩

theorem inv_states (Y : Fin N.size → RouterState) (hY : ∀ k : Fin N.size, Inv N k (Y k))
    (k : Nat) : Inv N k (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact inv_empty k

theorem states_fin (Y : Fin N.size → RouterState) (k : Fin N.size) : N.states Y k.val = Y k := by
  simp [Network.states]


/-- The invariant is kept by every update. -/
theorem inv_update (hc : allChecks N = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv N k (Y k)) :
    Inv N i (N.system.update i Y #[]) := by
  obtain ⟨hblock, -, hfacts, -, hstep, hper, -⟩ := checks_parts hc
  obtain ⟨st, hst, heq⟩ := update_ok N hstep i Y #[] (by simp)
  rw [heq]
  have hr : N.routers[i] ∈ N.routers := Array.getElem_mem i.isLt
  obtain ⟨hidx, _, hact, _⟩ := per_parts (hper i)
  have hX := inv_states Y hY
  have hold : KeepsBlock blk (U N.routers[i].index) (N.states Y N.routers[i].index) := by
    rw [hidx]; exact (hX i).1
  have hkb : KeepsBlock blk (U i) st := by
    have := step_block hst (hblock _ hr) hold (by simp) (fun l _ => (hX _).1)
      (fun l _ => (hX _).1) (fun l _ => (hX _).1)
    rwa [hidx] at this
  obtain ⟨hka, hann, hext, p, hp, hagg, hmp, hlink⟩ := facts_parts (hfacts _ hr)
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) _ _ cands).2 := congrArg Prod.snd hsel
  refine ⟨hkb, ?_, ?_⟩
  · intro b hb hnr
    rw [hbest] at hb
    exact bgpCandidates_admin hcands hka hann hagg (by intro e he; rw [hext] at he; simp at he) hlink b
      (mem_selectBgp (Or.inr hb)) hnr
  · intro r hr' hbase b hb hblk hnr
    have hrr : r = N.routers[i] := by
      rw [Array.getElem?_eq_getElem i.isLt] at hr'
      exact (Option.some.inj hr').symm
    subst hrr
    obtain ⟨others, hothers, hmain⟩ := step_main_block hst (hblock _ hr) hbase hold
      (fun l _ => (hX _).1) (fun l _ => (hX _).1)
    rw [hp] at hmain
    have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
      unfold exposed; simp [hmp]
    simp only [hexp] at hmain
    rw [hmain]
    apply isActive_mainRib
    refine mem_mainRib_of_key (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩))
      hnr ?_
    intro y hy hyn hynr
    rcases Array.mem_append.mp hy with hy | hy
    · exact absurd (show InBlock blk y by show blk y.network = true; rw [hyn]; exact hblk)
        (hothers y hy)
    · have hy := (Array.mem_filter.mp hy).1
      have hkb' := Every.ofKeeps hkb
      have hyU := hkb'.2.2.1 y hy (show blk y.network = true by rw [hyn]; exact hblk)
      have hbU := hkb'.2.2.1 b hb hblk
      have k1 := hact hbase y hyU (by rw [hyn]; exact hblk) hynr
      have k2 := hact hbase b hbU hblk hnr
      simp only [Rib.mainPreference, k1, k2]
      exact morePreferred_self _

end FatTree.Guarded.K12.Trial
