import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas

/-! The proof, for any network that passes the checks. -/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

section
variable (N : Network) (U : Nat → Array Route)

/-- Every best path for the destination is one a BGP RIB may select, and one the router sends. -/
def Act (i : Fin N.size) (x : RouterState) : Prop :=
  ∀ r ∈ x.bgpBest, r.network = FatTree.dst → (r.nonRouting = true ∨ 20 ≤ r.admin) ∧
    ((N.routers[i].config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
      (Rib.ofRoutes x.main).isActive r = true)

def Inv (i : Fin N.size) (x : RouterState) : Prop := KeepsBlock blk (U i) x ∧ Act N i x

/-- The main RIB was built from offers that include the router's base routes. -/
def Res (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ N.routers[i].base, b ∈ rs

def HasDst (x : RouterState) : Prop := ∃ r, Selects x r

end

variable {N : Network} {U : Nat → Array Route}

theorem states_fin (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

theorem keeps_states {Y : Fin N.size → RouterState} (hY : ∀ k : Fin N.size, KeepsBlock blk (U k) (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem index_of (h : indexOkB N = true) (i : Fin N.size) : N.routers[i].index = i.val := by
  unfold indexOkB at h
  have := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  simp [i.isLt] at this
  exact this

theorem update_step (hc : N.stepCheck = true) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update i Y #[] = st :=
  update_ok N hc i Y #[] (by simp)

theorem res_step {i : Fin N.size} {Y : Fin N.size → RouterState} {st : RouterState}
    (h : N.routers[i].step N.routers (N.states Y) #[] = .ok st) : Res N i st := by
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  exact ⟨_, hmain, fun b hb => by simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))⟩

theorem dst_blk : blk FatTree.dst = true := by simp [blk]

theorem inv_step (hidx : indexOkB N = true) (hblk : blockOkB N U = true) (hact : actAllB N U = true)
    {i : Fin N.size} {Y : Fin N.size → RouterState} (hY : ∀ k, Inv N U k (Y k)) {st : RouterState}
    (h : N.routers[i].step N.routers (N.states Y) #[] = .ok st) : Inv N U i st := by
  have hix := index_of hidx i
  have hY' : ∀ k : Fin N.size, KeepsBlock blk (U k) (Y k) := fun k => (hY k).1
  have hc : N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[i] = true := by
    unfold blockOkB at hblk; exact Array.all_eq_true'.mp hblk _ (Array.getElem_mem _)
  have hold : KeepsBlock blk (U N.routers[i].index) (N.states Y N.routers[i].index) := by
    rw [hix, states_fin]; exact hY' i
  have hkb : KeepsBlock blk (U i) st := by
    have := step_block (U := U) (menu := fun _ _ => #[]) h hc hold (by simp)
      (fun l _ => keeps_states hY' _) (fun l _ => keeps_states hY' _) (fun l _ => keeps_states hY' _)
    rwa [hix] at this
  refine ⟨hkb, ?_⟩
  unfold actAllB at hact
  simp only [Bool.and_eq_true] at hact
  have hai := List.all_eq_true.mp hact.1 i.val (List.mem_range.mpr i.isLt)
  have hadm := Array.all_eq_true'.mp hact.2 N.routers[i] (Array.getElem_mem _)
  obtain ⟨_, _, stat, gens, _, _, hb, _, _, _, _, hmain⟩ := step_parts h
  simp only [Fin.getElem_fin] at hb hadm h hc hold hix ⊢
  cases hp : N.routers[i.val].bgp with
  | none => simp [adminOkB, hp] at hadm
  | some p =>
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hb
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (N.states Y N.routers[i].index).bgp cands).2 := congrArg Prod.snd hsel
  simp only [adminOkB, hp, Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq,
    Array.isEmpty_iff] at hadm
  obtain ⟨⟨⟨⟨hka, hann⟩, hagg⟩, hext⟩, hlink⟩ := hadm
  have hadmin := bgpCandidates_admin hcands hka hann hagg hext hlink
  intro r hr hrn
  have hrc : r ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hr))
  have hsel_r : ∀ y ∈ st.bgpBest, (y.nonRouting = true ∨ 20 ≤ y.admin) := by
    intro y hy
    cases hnr : y.nonRouting
    · exact Or.inr (hadmin y (mem_selectBgp (Or.inr (hbest ▸ hy))) hnr)
    · exact Or.inl rfl
  refine ⟨hsel_r r hr, ?_⟩
  have hU : ∀ y ∈ st.bgpBest, y.network = FatTree.dst → y ∈ U i ∧ sel y = true := by
    intro y hy hyn
    refine ⟨hkb.1 y (by simp [hy]) (by show blk y.network = true; rw [hyn]; exact dst_blk), ?_⟩
    simp only [sel, hyn, dst_blk, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact hsel_r y hy
  obtain ⟨hrU, hrs⟩ := hU r hr hrn
  simp only [actOkB, getElem?_pos N.routers i.val i.isLt, hp, Bool.or_eq_true, Bool.and_eq_true,
    Array.all_eq_true'] at hai
  rcases hai with hA | ⟨⟨hbase, hmp⟩, hB⟩
  · left
    have := (hA r hrU)
    simp only [hrs, Bool.not_true, Bool.false_or, Bool.or_eq_true] at this
    have := this.resolve_left (by simp)
    simpa [Fin.getElem_fin, selfB] using this
  · right
    have hrB := hB r hrU
    simp only [hrs, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at hrB
    replace hrB := hrB.resolve_left (by simp)
    obtain ⟨others, hoth, hmain'⟩ := step_main_block (U := U) (menu := fun _ _ => #[]) h hc (Array.all_eq_true'.mpr hbase) hold
      (fun l _ => keeps_states hY' _) (fun l _ => keeps_states hY' _)
    simp only [hp] at hmain'
    have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
      unfold exposed; simp at hmp; simp [hmp]
    rw [hexp] at hmain'
    rw [hmain']
    apply isActive_mainRib
    apply mem_mainRib_of_min
    · exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hr, by simp [hrB.1.1]⟩)
    · exact hrB.1.1
    · intro y hy hyn hynr
      rcases Array.mem_append.mp hy with hy | hy
      · exact absurd (by show blk y.network = true; rw [hyn, hrn]; exact dst_blk) (hoth y hy)
      · have hy := (Array.mem_filter.mp hy).1
        obtain ⟨hyU, hys⟩ := hU y hy (hyn.trans hrn)
        have hyB := hB y hyU
        simp only [hys, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
          Bool.not_eq_true'] at hyB
        replace hyB := hyB.resolve_left (by simp)
        simp [Rib.morePreferred, Rib.mainPreference, hyB.1.2, hyB.2, hrB.1.2, hrB.2]

theorem base_in_main {i : Fin N.size} {x : RouterState} (hres : Res N i x) {b : Route}
    (hb : b ∈ N.routers[i].base) (hnr : b.nonRouting = false) (ha : b.admin = 0) (hm : b.metric = 0) :
    ∃ rs, x.main = mainRib rs ∧ b ∈ mainRib rs := by
  obtain ⟨rs, hmain, hbase⟩ := hres
  refine ⟨rs, hmain, mem_mainRib_of_min (hbase b hb) hnr fun y _ _ _ => ?_⟩
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem resolved_of {i : Fin N.size} {x : RouterState} (hres : Res N i x) {z : Route}
    (hz : resolvesB N.routers[i] z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold resolvesB at hz
  unfold resolvedIn
  split at hz
  · rename_i nh hnh
    rw [hnh]
    simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      List.any_eq_true] at hz
    obtain ⟨b, hb, ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, len, _, hnet⟩⟩ := hz
    obtain ⟨rs, hmain, hbm⟩ := base_in_main hres hb hnr ha hm
    have := resolvable_mainRib hbm hnf len.isLt (by rw [hnet])
    simp [hmain, this]
  · split <;> simp_all

theorem selects_of_cands {r : Router} {p : BgpProcess} (hp : r.bgp = some p)
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {st : RouterState}
    (hb : r.bgpStep N.routers X old oldMain #[] = .ok (st.bgp, st.bgpBest))
    (h : ∀ cands, r.bgpCandidates N.routers p X old oldMain #[] = .ok cands →
      ∃ y ∈ cands, y.network = FatTree.dst) : HasDst st := by
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hb
  obtain ⟨y, hy, hyn⟩ := h cands hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := oldMain) (old := old.bgp) hy
  have hbest : st.bgpBest = _ := congrArg Prod.snd hsel
  exact ⟨b, hbest ▸ hb, hbn.trans hyn⟩

theorem child_step (hidx : indexOkB N = true) {i : Fin N.size} {l : BgpLink}
    (hl : l ∈ N.routers[i].bgpLinks) (hk : l.sender < N.size)
    (hc : childOkB N U N.routers[i] l = true)
    {Y : Fin N.size → RouterState} (hY : ∀ k, Inv N U k (Y k))
    (hpar : HasDst (Y ⟨l.sender, hk⟩)) (hres : Res N i (Y i)) {st : RouterState}
    (h : N.routers[i].step N.routers (N.states Y) #[] = .ok st) : HasDst st := by
  obtain ⟨_, _, _, _, _, _, hb, _⟩ := step_parts h
  obtain ⟨u, hu, hun⟩ := hpar
  have hinvk := hY ⟨l.sender, hk⟩
  have huU : u ∈ U l.sender :=
    hinvk.1.1 u (by simp [hu]) (by show blk u.network = true; rw [hun]; exact dst_blk)
  obtain ⟨hadm, hkeep⟩ := hinvk.2 u hu hun
  have hsel : sel u = true := by
    simp only [sel, hun, dst_blk, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]; exact hadm
  unfold childOkB at hc
  rw [getElem?_pos N.routers l.sender hk] at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hc
  obtain ⟨⟨⟨hibgp, hkbgp⟩, hap⟩, hall⟩ := hc
  have hu' := hall u huU
  simp only [hsel, Bool.not_true, Bool.false_or] at hu'
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hibgp
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkbgp
  have hsk : N.states Y l.sender = Y ⟨l.sender, hk⟩ := states_fin Y ⟨l.sender, hk⟩
  have hsi : N.states Y N.routers[i].index = Y i := by rw [index_of hidx i, states_fin]
  refine selects_of_cands hp hb fun cands hcands => ?_
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl (getElem?_pos N.routers l.sender hk)
  split at hu'
  · rename_i e he
    split at hu'
    · rename_i z hz
      have hxs' := hxs
      rw [hsk] at hxs'
      have hemem : e ∈ xs := exports_mem' hxs' hpk hap hu hkeep he
      have hres' : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
        rw [hsi]; exact resolved_of hres hu'
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ (getElem?_pos N.routers l.sender hk)
        xs hxs e hemem z hz hres'
      refine ⟨y, hy, ?_⟩
      have h1 : y.network = z.network := congrArg Prod.fst hyk
      rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, hun]
    · cases hu'
  · cases hu'

theorem root_step (hidx : indexOkB N = true) {i : Fin N.size} (hroot : rootOkB N.routers[i] = true)
    {Y : Fin N.size → RouterState} (hres : Res N i (Y i)) {st : RouterState}
    (h : N.routers[i].step N.routers (N.states Y) #[] = .ok st) : HasDst st := by
  obtain ⟨_, _, _, _, _, _, hb, _⟩ := step_parts h
  have hsi : N.states Y N.routers[i].index = Y i := by rw [index_of hidx i, states_fin]
  unfold rootOkB at hroot
  split at hroot
  · cases hroot
  rename_i p hp
  refine selects_of_cands hp hb fun cands hcands => ?_
  simp only [List.any_eq_true] at hroot
  obtain ⟨⟨name, mech⟩, hpol, hroot⟩ := hroot
  simp only [] at hroot
  split at hroot
  · cases hroot
  rename_i pol hfind
  simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hroot
  obtain ⟨b, hbb, ⟨⟨hnr, ha⟩, hm⟩, hz⟩ := hroot
  split at hz
  · rename_i z hz'
    obtain ⟨rs, hmain, hbm⟩ := base_in_main hres hbb hnr ha hm
    have hx : b ∈ (N.states Y N.routers[i].index).main := by rw [hsi, hmain]; exact hbm
    obtain ⟨y, hy, hyn⟩ := bgpCandidates_orig hcands hpol hfind hx hz'
    simp only [beq_iff_eq] at hz
    exact ⟨y, hy, hyn.trans hz⟩
  · cases hz

/-! ## Valley-freeness of the routes of `U` -/

theorem utd_of {l : List Nat} (h : utdB l = true) : UpThenDown l := by
  unfold utdB at h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem mapM_mono {α : Type} {f g : α → Option Nat} (hfg : ∀ s v, g s = some v → f s = some v) :
    ∀ (l : List α) (L : List Nat), l.mapM g = some L → l.mapM f = some L := by
  intro l
  induction l with
  | nil => intro L h; simpa using h
  | cons a as ih =>
    intro L h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h ⊢
    cases hg : g a with
    | none => simp [hg] at h
    | some v =>
      rw [hg] at h
      simp only [Option.bind_some] at h
      cases hm : as.mapM g with
      | none => simp [hm] at h
      | some L' =>
        rw [hm] at h
        simp only [Option.bind_some] at h
        rw [hfg a v hg, ih L' hm]
        simpa using h

theorem pathTiers_of {tbl : Std.HashMap Nat Nat} (htab : tableOkB N tbl = true) (i : Fin N.size)
    (r : Route) {l : List Nat} (h : ptB tbl r.asPath (tier (hostOf N i)) = some l) :
    pathTiers N i r = some l := by
  unfold ptB at h
  unfold pathTiers
  simp only [Option.bind_eq_bind, Option.pure_def] at h ⊢
  cases hm : r.asPath.toList.reverse.mapM (segTier tbl) with
  | none => simp [hm] at h
  | some ts =>
    rw [hm] at h
    rw [Option.bind_eq_some_iff]
    refine ⟨ts, mapM_mono ?_ _ ts hm, h⟩
    intro s v hs
    unfold segTier at hs
    split at hs
    · rename_i a h1 h2
      simp only [h1, h2]
      have hmem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hs
      unfold tableOkB at htab
      have := List.all_eq_true.mp htab _ hmem
      simpa using this
    · cases hs

theorem vf_of {tbl : Std.HashMap Nat Nat} (htab : tableOkB N tbl = true) (hvf : vfOkB N U tbl = true)
    (i : Fin N.size) {r : Route} (hr : r ∈ U i) (hn : r.network = FatTree.dst) : ValleyFree N i r := by
  unfold vfOkB at hvf
  have := Array.all_eq_true'.mp (List.all_eq_true.mp hvf i (List.mem_finRange i)) r hr
  simp only [hn, dst_blk, Bool.not_true, Bool.false_or] at this
  split at this
  · rename_i l hl
    exact ⟨l, pathTiers_of htab i r hl, utd_of this⟩
  · cases this

/-! ## Runs -/

theorem uniform {n : Nat} (Q : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → Q i t) :
    ∃ T, ∀ i t, T ≤ t → Q i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ i ∈ l, ∀ t, T ≤ t → Q i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun i hi => by cases hi⟩
    | cons a as ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2⟩ := h a
      refine ⟨max T1 T2, fun i hi t ht => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h2 t (by omega)
      · exact h1 i hi t (by omega)
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun i t ht => hT i (List.mem_finRange i) t ht⟩

section Run
variable (hstep : N.stepCheck = true) (hidx : indexOkB N = true) (hblk : blockOkB N U = true)
  (hact : actAllB N U = true)
  {ψ : Schedule N.size} (hψ : ψ.Fair) {env : N.system.Env} (henv : ∀ t i, Quiet N i (env t i))

include hstep hidx hblk hact henv in
theorem run_inv : ∀ t i, Inv N U i (N.system.run ψ env N.init t i) := by
  refine System.run_invariant_adm N.system (Quiet N) (Inv N U) N.init
    (fun i => ⟨keepsBlock_empty, fun r hr => by simp [Network.init] at hr⟩) ?_ ψ env henv
  intro i Y x hx hY
  rw [hx]
  obtain ⟨st, hs, hu⟩ := update_step hstep i Y
  rw [hu]
  exact inv_step hidx hblk hact hY hs

include hstep hψ henv in
theorem run_res (i : Fin N.size) :
    ∃ T, ∀ t, T ≤ t → Res N i (N.system.run ψ env N.init t i) := by
  obtain ⟨t', ht', hact'⟩ := hψ.1 i 0
  obtain ⟨t0, rfl⟩ : ∃ t0, t' = t0 + 1 := ⟨t' - 1, by omega⟩
  refine ⟨t0 + 1, stays N.system ψ env N.init (Res N i) (fun s _ hs => ?_) hact'⟩
  rw [run_active N.system ψ env N.init hs, show env (s + 1) i = #[] from henv _ _]
  obtain ⟨st, hst, hu⟩ := update_step hstep i
    (fun k => N.system.run ψ env N.init (ψ.dataTime (s + 1) i k) k)
  exact hu ▸ res_step hst

include hstep hidx hblk hact hψ henv in
theorem live_gen (i : Fin N.size) (Pre : (Fin N.size → RouterState) → Prop)
    (hpre : ∃ T, ∀ s, T ≤ s → Pre (fun k => N.system.run ψ env N.init (ψ.dataTime s i k) k))
    (hst : ∀ (Y : Fin N.size → RouterState), (∀ k, Inv N U k (Y k)) → Pre Y → ∀ st,
      N.routers[i].step N.routers (N.states Y) #[] = .ok st → HasDst st) :
    ∃ T, ∀ t, T ≤ t → HasDst (N.system.run ψ env N.init t i) := by
  obtain ⟨T, hT⟩ := hpre
  obtain ⟨t', ht', hact'⟩ := hψ.1 i T
  obtain ⟨t0, rfl⟩ : ∃ t0, t' = t0 + 1 := ⟨t' - 1, by omega⟩
  refine ⟨t0 + 1, stays N.system ψ env N.init HasDst (fun s hs hs' => ?_) hact'⟩
  rw [run_active N.system ψ env N.init hs', show env (s + 1) i = #[] from henv _ _]
  obtain ⟨st, hst', hu⟩ := update_step hstep i
    (fun k => N.system.run ψ env N.init (ψ.dataTime (s + 1) i k) k)
  exact hu ▸ hst _ (fun k => run_inv hstep hidx hblk hact henv _ k) (hT _ (by omega)) st hst'

include hstep hidx hblk hact hψ henv in
theorem live_child {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks)
    (hk : l.sender < N.size) (hc : childOkB N U N.routers[i] l = true)
    (hpar : ∃ T, ∀ t, T ≤ t → HasDst (N.system.run ψ env N.init t ⟨l.sender, hk⟩)) :
    ∃ T, ∀ t, T ≤ t → HasDst (N.system.run ψ env N.init t i) := by
  refine live_gen hstep hidx hblk hact hψ henv i
    (fun Y => HasDst (Y ⟨l.sender, hk⟩) ∧ Res N i (Y i)) ?_
    (fun Y hY hpre st h => child_step hidx hl hk hc hY hpre.1 hpre.2 h)
  obtain ⟨Tk, hTk⟩ := hpar
  obtain ⟨t1, ht1⟩ := run_res hstep hψ henv i
  obtain ⟨Ta, hTa⟩ := hψ.2 i ⟨l.sender, hk⟩ Tk
  obtain ⟨Tb, hTb⟩ := hψ.2 i i t1
  exact ⟨max Ta Tb, fun s hs => ⟨hTk _ (hTa s (by omega)), ht1 _ (hTb s (by omega))⟩⟩

include hstep hidx hblk hact hψ henv in
theorem live_root {i : Fin N.size} (hroot : rootOkB N.routers[i] = true) :
    ∃ T, ∀ t, T ≤ t → HasDst (N.system.run ψ env N.init t i) := by
  refine live_gen hstep hidx hblk hact hψ henv i (fun Y => Res N i (Y i)) ?_
    (fun Y _ hpre st h => root_step hidx hroot hpre h)
  obtain ⟨t1, ht1⟩ := run_res hstep hψ henv i
  obtain ⟨Tb, hTb⟩ := hψ.2 i i t1
  exact ⟨Tb, fun s hs => ht1 _ (hTb s hs)⟩

include hstep hidx hblk hact hψ henv in
theorem live_all {root : Nat} {tab : Array (Option (Nat × Nat))} (hlive : liveOkB N U root tab = true) :
    ∀ i : Fin N.size, ∃ T, ∀ t, T ≤ t → HasDst (N.system.run ψ env N.init t i) := by
  unfold liveOkB at hlive
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hlive
  obtain ⟨hr, hall⟩ := hlive
  suffices ∀ m, ∀ i : Fin N.size, lvOf tab i.val = m →
      ∃ T, ∀ t, T ≤ t → HasDst (N.system.run ψ env N.init t i) from
    fun i => this _ i rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro i hm
  rcases hall i.val i.isLt with hroot | hc
  · rw [← hroot] at hr
    split at hr
    · rename_i r hr'
      rw [getElem?_pos N.routers i.val i.isLt] at hr'
      cases hr'
      exact live_root hstep hidx hblk hact hψ henv hr
    · cases hr
  · split at hc
    · rename_i lv j r htab hr'
      rw [getElem?_pos N.routers i.val i.isLt] at hr'
      cases hr'
      split at hc
      · rename_i l hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hk, hlt⟩, hc⟩ := hc
        have hl' : l ∈ N.routers[i].bgpLinks := Array.mem_of_getElem? hl
        have hlv : lvOf tab i.val = lv := by simp [lvOf, htab]
        refine live_child hstep hidx hblk hact hψ henv hl' hk hc ?_
        exact ih (lvOf tab l.sender) (by omega) ⟨l.sender, hk⟩ rfl
      · cases hc
    · cases hc

end Run

theorem main_thm {tbl : Std.HashMap Nat Nat} {root : Nat} {tab : Array (Option (Nat × Nat))}
    (hstep : N.stepCheck = true) (hidx : indexOkB N = true) (hblk : blockOkB N U = true)
    (hact : actAllB N U = true) (hlive : liveOkB N U root tab = true)
    (htab : tableOkB N tbl = true) (hvf : vfOkB N U tbl = true) :
    N.system.EventuallyStable (Quiet N) N.init (ValleyFree.Requirement N) := by
  intro ψ hψ env henv
  have hinv := run_inv hstep hidx hblk hact henv (ψ := ψ)
  obtain ⟨T, hT⟩ := uniform _ (live_all hstep hidx hblk hact hψ henv hlive)
  refine ⟨T, fun t ht i => ⟨hT i t ht, fun r hr => ?_⟩⟩
  have hrU : r ∈ U i := (hinv t i).1.1 r (by simp [hr.1])
    (by show blk r.network = true; rw [hr.2]; exact dst_blk)
  exact vf_of htab hvf i hrU hr.2

end FatTree.Sol
