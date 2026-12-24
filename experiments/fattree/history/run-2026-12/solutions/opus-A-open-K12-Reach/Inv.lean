import experiments.fattree.runs.trial.Facts

/-! # The invariant: what every router holds for the destination, at all times -/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model

theorem shape_spec {r : Router} (h : shapeB r = true) :
    ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧ p.aggregates = #[] ∧
      r.ospfLinks = #[] ∧ r.isisLinks = #[] ∧ r.announcements = #[] ∧
      r.config.keepsAdmin = true ∧
      (∀ e ∈ r.externalPeers, 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) ∧
      (∀ l ∈ r.bgpLinks, 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) := by
  unfold shapeB at h
  cases hb : r.bgp with
  | none => simp [hb] at h
  | some p =>
    simp only [hb, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    refine ⟨p, rfl, ?_, ?_, ?_, ?_, ?_, h6, ?_, ?_⟩
    · revert h1; cases (Bgp.ribSettings p).multipath <;> simp
    · exact Array.isEmpty_iff.mp h4
    · exact Array.isEmpty_iff.mp h2
    · exact Array.isEmpty_iff.mp h3
    · exact Array.isEmpty_iff.mp h5
    · intro e he; exact of_decide_eq_true (Array.all_eq_true'.mp h7 e he)
    · intro l hl; exact of_decide_eq_true (Array.all_eq_true'.mp h8 l hl)

theorem open_nextHop {M : Network} {i : Fin M.size} {x : Input} (hx : FatTree.Open M i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨n, ap, cs, med, o, h⟩ := hx a ha
  rw [h]
  rfl

theorem states_eq {M : Network} (Y : Fin M.size → RouterState) (i : Fin M.size) :
    M.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

theorem keeps_states {M : Network} (Y : Fin M.size → RouterState)
    (hY : ∀ k : Fin M.size, KeepsBlock blk (U k) (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (M.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem blk_iff {n : Prefix} : blk n = true ↔ n = FatTree.dst := by
  simp [blk]

/-- The block checks hold with the announcements of any input as the menu. -/
theorem blockCheck_menu {M : Network} {r : Router} {menu : Nat → Ip → Array Route}
    (h0 : M.blockRouterCheck blk U (fun _ _ => #[]) r = true) (hw : wanB r = true) :
    M.blockRouterCheck blk U menu r = true := by
  have hext : r.externalPeers.all (fun (ip, s) => (menu r.index ip).all fun x =>
      fitsOpt blk (U r.index) (Bgp.importRoute r.config s x)) = true := by
    rw [Array.all_eq_true']
    rintro ⟨ip, s⟩ hs
    rw [Array.all_eq_true']
    intro y _
    unfold fitsOpt
    split
    · rename_i z hz
      unfold fitsB
      cases hzb : blk z.network
      · rfl
      · exfalso
        have hyn : y.network = FatTree.dst := by
          rw [← (Reasoning.importRoute_network hz).1]; exact blk_iff.mp hzb
        unfold wanB at hw
        have := Array.all_eq_true'.mp hw (ip, s) hs
        simp only [] at this
        split at this
        · rename_i pol hpol
          rw [← hyn] at this
          exact importRoute_refuses hpol this hz
        · cases this
    · rfl
  simp only [Network.blockRouterCheck, bgpBlockB, Bool.and_eq_true] at h0 ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨⟨⟨h9, h10⟩, _⟩, h12⟩⟩ := h0
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨⟨⟨h9, h10⟩, hext⟩, h12⟩⟩

/-- The invariant of router `i`. -/
def Inv (M : Network) (i : Fin M.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U i) x ∧
  (∀ r ∈ x.bgpBest, r.nonRouting = false → 1 ≤ r.admin) ∧
  (∀ r ∈ x.bgpBest, blk r.network = true → r.nonRouting = false →
    (Rib.ofRoutes x.main).isActive r = true)

theorem inv_init (M : Network) (i : Fin M.size) : Inv M i {} := by
  refine ⟨keepsBlock_empty, ?_, ?_⟩ <;> simp

theorem exposed_best {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  unfold exposed; simp [h]

/-- A route of the best main-RIB preference among those offered for its network, by the
preference of the routes the main RIB keeps. -/
theorem mem_mainRib_of_pref {rs : Array Route} {r : Route} (hr : r ∈ rs) (hnr : r.nonRouting = false)
    (hpref : ∀ y ∈ mainRib rs, y.network = r.network →
      Rib.mainPreference y = Rib.mainPreference r) : r ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hr, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro r' hr'
  by_cases hn : r'.network = r.network
  · right
    obtain ⟨y, hy, hyn, hle⟩ := bestBy_least (key := Rib.mainPreference) hr'
    have := hpref y hy (hyn.trans hn)
    rw [← this]; exact hle
  · exact Or.inl hn

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at hy
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

variable {M : Network} (hM : allChecks M = true)
include hM

theorem update_inv (i : Fin M.size) (Y : Fin M.size → RouterState) (x : Input)
    (hx : FatTree.Open M i x) (hY : ∀ k, Inv M k (Y k)) :
    Inv M i (M.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok M (hStep hM) i Y x (open_nextHop hx)
  rw [heq]
  have hr : M.routers[i] ∈ M.routers := Array.getElem_mem _
  have hidx := hIndex hM i
  obtain ⟨p, hp, hmp, hagg, hospf, hisis, hann, hka, hext, hlink⟩ := shape_spec (hShape hM hr)
  -- The block.
  have hkeeps : KeepsBlock blk (U i) st := by
    have := step_block (U := U) (menu := fun _ _ => x.map (·.2)) hst
      (blockCheck_menu (hBlock hM hr) (hWan hM hr))
      (by rw [hidx, states_eq]; exact (hY i).1)
      (fun a ha _ => Array.mem_map.mpr ⟨a, ha, rfl⟩)
      (by rw [hospf]; simp) (by rw [hisis]; simp)
      (fun l _ => keeps_states Y (fun k => (hY k).1) l.sender)
    rwa [hidx] at this
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : ∀ r ∈ st.bgpBest, r ∈ cands := by
    intro r hrb
    have h2 : st.bgpBest = (selectBgp _ _ _ cands).2 := congrArg Prod.snd hsel
    rw [h2] at hrb
    exact mem_selectBgp (Or.inr hrb)
  refine ⟨hkeeps, ?_, ?_⟩
  · intro r hrb hnr
    exact bgpCandidates_admin hcands hka hann hagg hext hlink r (hbest r hrb) hnr
  · intro r hrb hblk hnr
    simp only [hp, exposed_best hmp] at hmain
    have hkb := Every.ofKeeps hkeeps
    rw [hmain]
    apply isActive_mainRib
    apply mem_mainRib_of_pref
    · exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hrb, by simp [hnr]⟩)
    · exact hnr
    · intro y hy hyn
      rw [← hmain] at hy
      have hyblk : blk y.network = true := by rw [hyn]; exact hblk
      exact hPref hM (hkb.1 y hy hyblk) (hkb.2.2.1 r hrb hblk) hyblk hblk
        (by rw [hmain] at hy; exact mainRib_nonRouting hy) hnr

end FatTree.Open.K12.Trial
