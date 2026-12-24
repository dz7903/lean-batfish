import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Sched
import experiments.fattree.runs.trial.Lemmas

/-!
# The proof: safety by a block invariant, liveness by layers from `edge0_0`
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

/-! ## Facts from the checks -/

/-- What the checks on router `j` give, apart from the origin's and the others' own checks. -/
structure RouterFacts (j : Fin N.size) : Prop where
  index : N.routers[j].index = j.val
  base : baseOkB N.routers[j] = true
  bgp : ∃ p, N.routers[j].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
    p.aggregates = #[]
  keepsAdmin : N.routers[j].config.keepsAdmin = true
  ann : N.routers[j].announcements = #[]
  ext : N.routers[j].externalPeers = #[]
  links : ∀ l ∈ N.routers[j].bgpLinks,
    20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)
  depthLt : depth j.val < 5
  rest : if j.val = origin then
    ((Uf j).all (fun x => !candB x || x.bgp.map (·.receivedFrom) == some .self) &&
    N.routers[j].base.any (fun c => c.network == dst && match N.routers[j].bgp with
      | some p => (bgpOrigination N.routers[j].config p).any fun (name, mech) =>
          match name.bind N.routers[j].config.routingPolicies.find? with
          | some pol => match Bgp.redistribute N.routers[j].config p pol mech c with
            | .ok (some _) => true
            | _ => false
          | none => false
      | none => false)) = true
  else
    (N.routers[j].base.all (fun c => c.network != dst) &&
    (Uf j).all (fun x => x.network != dst || (!x.nonRouting && x.admin == 20 && x.metric == 0)) &&
    depth j != 0 && parentOkB j) = true

theorem routerFacts (j : Fin N.size) : RouterFacts j := by
  have h : routerOkB j = true := by
    have := allOk_true
    simp only [allOk, List.all_eq_true] at this
    exact this j (List.mem_finRange j)
  simp only [routerOkB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hidx, hbase⟩, hbgp⟩, hka⟩, hann⟩, hext⟩, hlinks⟩, hrest⟩, hdepth⟩ := h
  refine ⟨by simpa using hidx, hbase, ?_, hka, by simpa using hann, by simpa using hext, ?_,
    by simpa using hdepth, ?_⟩
  · split at hbgp
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at hbgp
      exact ⟨p, hp, hbgp.1, hbgp.2⟩
    · cases hbgp
  · intro l hl
    simp only [Array.all_eq_true'] at hlinks
    simpa using hlinks l hl
  · split
    · rename_i hj; rw [if_pos hj] at hrest; exact hrest
    · rename_i hj; rw [if_neg hj] at hrest; exact hrest

/-! ## Reading states -/

theorem states_of {Y : Fin N.size → RouterState} {P : Nat → RouterState → Prop}
    (hY : ∀ k : Fin N.size, P k.val (Y k)) (hempty : ∀ m, P m {}) (m : Nat) :
    P m (N.states Y m) := by
  unfold Network.states
  by_cases h : m < N.size
  · rw [dif_pos h]; exact hY ⟨m, h⟩
  · rw [dif_neg h]; exact hempty m

theorem states_fin (Y : Fin N.size → RouterState) (k : Fin N.size) : N.states Y k.val = Y k := by
  unfold Network.states
  rw [dif_pos k.isLt]

theorem update_eq (i : Fin N.size) (Y : N.system.States) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update i Y #[] = st :=
  update_ok N stepCheck_true i Y #[] (by simp)

/-! ## Safety: the block invariant -/

def Inv (k : Nat) (x : RouterState) : Prop := KeepsBlock blk (Uf k) x

theorem inv_update (i : Fin N.size) (Y : N.system.States) (hY : ∀ k : Fin N.size, Inv k (Y k)) :
    Inv i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  have hc : N.blockRouterCheck blk Uf (fun _ _ => #[]) N.routers[i] = true := by
    have := blockOk_true
    simp only [blockOk, Array.all_eq_true'] at this
    exact this _ (Array.getElem_mem _)
  have hall : ∀ m, KeepsBlock blk (Uf m) (N.states Y m) :=
    states_of (P := fun m x => KeepsBlock blk (Uf m) x) hY (fun _ => keepsBlock_empty)
  have := step_block hst hc (hall _) (by simp) (fun l _ => hall _) (fun l _ => hall _)
    (fun l _ => hall _)
  rw [(routerFacts i).index] at this
  exact this

theorem inv_run (ψ : Schedule N.size) (env : N.system.Env)
    (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ t (i : Fin N.size), Inv i (N.system.run ψ env N.init t i) :=
  N.system.run_invariant_adm (Quiet N) (fun i x => Inv i x) N.init
    (fun _ => keepsBlock_empty)
    (fun i Y x hx hY => by
      have hx : x = #[] := hx
      subst hx
      exact inv_update i Y hY) ψ env henv

/-- A route of `UU k` in the block. -/
theorem mem_Uf {k : Nat} {x : RouterState} (h : Inv k x) {r : Route} (hr : r ∈ x.bgpBest)
    (hn : r.network = dst) : r ∈ Uf k := by
  have := h.1 r (by simp [hr])
  exact this (by simp [InBlock, blk, hn])

/-! ## Main RIBs hold the base routes -/

def MainOk (j : Fin N.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ N.routers[j].base, c ∈ rs

theorem mainOk_update (j : Fin N.size) (Y : N.system.States) :
    MainOk j (N.system.update j Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq j Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  exact ⟨_, hmain, fun c hc => Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hc))))⟩

theorem base_mem_main {j : Fin N.size} {x : RouterState} (hx : MainOk j x) {c : Route}
    (hc : c ∈ N.routers[j].base) : c ∈ x.main := by
  obtain ⟨rs, hm, hb⟩ := hx
  have hbase := (routerFacts j).base
  simp only [baseOkB, Array.all_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbase
  obtain ⟨⟨h1, h2⟩, h3⟩ := hbase c hc
  rw [hm]
  exact mem_mainRib_of_zero (hb c hc) h1 h2 h3

theorem resolves_of {j : Fin N.size} {x : RouterState} (hx : MainOk j x) {z : Route}
    (hz : resolvesB N.routers[j] z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold resolvesB at hz
  unfold resolvedIn
  split at hz
  · rename_i nh hnh
    rw [hnh]
    simp only [Bool.or_eq_true] at hz ⊢
    rcases hz with h | h
    · exact Or.inl h
    · right
      obtain ⟨c, hc, hcb⟩ := Array.any_eq_true'.mp h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hcb
      obtain ⟨hf, len, _, hlen⟩ := hcb
      obtain ⟨rs, hm, hb⟩ := hx
      have hbase := (routerFacts j).base
      simp only [baseOkB, Array.all_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbase
      obtain ⟨⟨h1, h2⟩, h3⟩ := hbase c hc
      rw [hm]
      exact resolvable_mainRib (mem_mainRib_of_zero (hb c hc) h1 h2 h3) hf len.isLt hlen
  · rename_i hnh
    split
    · rename_i nh' h'; exact absurd h' (hnh nh')
    · rfl

/-! ## Liveness: one update -/

def Good (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, candB r = true ∧
    ((Rib.ofRoutes x.main).isActive r = true ∨ r.bgp.map (·.receivedFrom) = some .self)

theorem candB_dst {r : Route} (h : candB r = true) : r.network = dst := by
  simp only [candB, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem blockCheck (i : Fin N.size) :
    N.blockRouterCheck blk Uf (fun _ _ => #[]) N.routers[i] = true := by
  have := blockOk_true
  simp only [blockOk, Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

/-- The BGP RIB of an update: a selection among candidates whose routing routes have distance
at least 20. -/
theorem update_cands (j : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st p cands, N.routers[j].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update j Y #[] = st ∧ N.routers[j].bgp = some p ∧
      N.routers[j].bgpCandidates N.routers p (N.states Y) (Y j) (Rib.ofRoutes (Y j).main) #[] =
        .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y j).main) (Y j).bgp cands).2 ∧
      (∀ b ∈ cands, b.nonRouting = false → 20 ≤ b.admin) := by
  have F := routerFacts j
  obtain ⟨st, hst, heq⟩ := update_eq j Y
  obtain ⟨p, hp, _, hagg⟩ := F.bgp
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  have hY : N.states Y N.routers[j].index = Y j := by rw [F.index]; exact states_fin Y j
  rw [hY] at hbgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨st, p, cands, hst, heq, hp, hc, congrArg Prod.snd hsel, ?_⟩
  exact bgpCandidates_admin hc F.keepsAdmin F.ann hagg (by intro e he; rw [F.ext] at he; simp at he) F.links

theorem good_step (j : Fin N.size) (hj : j.val ≠ origin) (Y : Fin N.size → RouterState)
    (hinv : ∀ k : Fin N.size, Inv k (Y k)) (hmain : MainOk j (Y j))
    (hpar : ∀ k : Fin N.size, depth k < depth j → Good (Y k)) :
    Good (N.system.update j Y #[]) := by
  have F := routerFacts j
  have hrest := F.rest
  rw [if_neg hj] at hrest
  simp only [Bool.and_eq_true] at hrest
  obtain ⟨⟨⟨hbase, hU⟩, _⟩, hparent⟩ := hrest
  obtain ⟨st, p, cands, hst, heq, hp, hc, hbest, hadm⟩ := update_cands j Y
  rw [heq]
  -- the parent link
  simp only [parentOkB, List.any_eq_true] at hparent
  obtain ⟨li, _, hli⟩ := hparent
  split at hli
  case h_2 => cases hli
  rename_i l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hli
  obtain ⟨hdep, hlink⟩ := hli
  unfold linkOkB at hlink
  rw [hl] at hlink
  dsimp only at hlink
  obtain ⟨k, hk⟩ : ∃ k, N.routers[l.sender]? = some k := by
    cases h : N.routers[l.sender]? with
    | none => rw [h] at hlink; simp at hlink
    | some k => exact ⟨k, rfl⟩
  rw [hk] at hlink
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlink
  obtain ⟨⟨⟨hkbgp, hap⟩, hexpB⟩, hall⟩ := hlink
  have hlt : l.sender < N.size := by
    obtain ⟨h, _⟩ := Array.getElem?_eq_some_iff.mp hk
    exact h
  have hsk : N.states Y l.sender = Y ⟨l.sender, hlt⟩ := states_fin Y ⟨l.sender, hlt⟩
  obtain ⟨r, hr, hcand, hkeep⟩ := hpar ⟨l.sender, hlt⟩ hdep
  have hrU : r ∈ Uf l.sender := mem_Uf (hinv ⟨l.sender, hlt⟩) hr (candB_dst hcand)
  have hrc := Array.all_eq_true'.mp hall r hrU
  rw [hcand] at hrc
  simp only [Bool.not_true, Bool.false_or] at hrc
  split at hrc
  case h_2 => cases hrc
  rename_i e he
  split at hrc
  case h_2 => cases hrc
  rename_i z hz
  have hlmem : l ∈ N.routers[j].bgpLinks := Array.mem_of_getElem? hl
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hlmem hk
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkbgp
  rw [← hsk] at hr hkeep
  have hemem := exports_mem' hxs hpk hap hr (hkeep.imp id fun h => ⟨hexpB, h⟩) he
  have hres := resolves_of hmain hrc
  obtain ⟨y, hyc, hys⟩ := (bgpCandidates_mem hc).2 l hlmem k hk xs hxs e hemem z hz hres
  have hyn : y.network = dst := by
    have h1 : y.network = z.network := by simpa [sourceKey] using congrArg Prod.fst hys
    rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, candB_dst hcand]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y j).main) (old := (Y j).bgp) hyc
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  rw [← hbest] at hb
  rw [hyn] at hbn
  have hinvst : Inv j st := by
    have := inv_update j Y hinv
    rwa [heq] at this
  have hUfacts : ∀ x ∈ st.bgpBest, x.network = dst →
      x.nonRouting = false ∧ x.admin = 20 ∧ x.metric = 0 := by
    intro x hx hxn
    have hxU := mem_Uf hinvst hx hxn
    have := Array.all_eq_true'.mp hU x hxU
    simp only [hxn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  obtain ⟨hbnr, hba, hbm⟩ := hUfacts b hb hbn
  refine ⟨b, hb, by simp [candB, hbn, hba], Or.inl ?_⟩
  -- `b` is active in the main RIB
  have hall' : ∀ m, KeepsBlock blk (Uf m) (N.states Y m) :=
    states_of (P := fun m x => KeepsBlock blk (Uf m) x) hinv (fun _ => keepsBlock_empty)
  have hbo : N.routers[j].base.all (outsideB blk ·.network) = true := by
    simpa [outsideB, blk] using hbase
  obtain ⟨others, hoth, hmain'⟩ := step_main_block hst (blockCheck j) hbo (hall' _)
    (fun l _ => hall' _) (fun l _ => hall' _)
  obtain ⟨_, _, hmp, _⟩ := F.bgp
  have hmp' : ∀ p', N.routers[j].bgp = some p' → (Bgp.ribSettings p').multipath = false := by
    intro p' hp'
    obtain ⟨p'', hp'', hm, _⟩ := F.bgp
    rw [hp''] at hp'
    cases hp'
    exact hm
  simp only [hp, exposed, hmp' p hp, Bool.not_false, if_true] at hmain'
  rw [hmain']
  apply isActive_mainRib
  refine mem_mainRib_of_min (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩))
    hbnr ?_
  intro y hy hyn' _
  rcases Array.mem_append.mp hy with hy | hy
  · exact absurd (by simp [InBlock, blk, hyn', hbn]) (hoth y hy)
  · have hy := (Array.mem_filter.mp hy).1
    obtain ⟨_, hya, hym⟩ := hUfacts y hy (hyn'.trans hbn)
    simp [Rib.morePreferred, Rib.mainPreference, hya, hym, hba, hbm]

theorem good_origin (j : Fin N.size) (hj : j.val = origin) (Y : Fin N.size → RouterState)
    (hinv : ∀ k : Fin N.size, Inv k (Y k)) (hmain : MainOk j (Y j)) :
    Good (N.system.update j Y #[]) := by
  have F := routerFacts j
  have hrest := F.rest
  rw [if_pos hj] at hrest
  simp only [Bool.and_eq_true] at hrest
  obtain ⟨hU, hc0⟩ := hrest
  obtain ⟨c, hcb, hc0⟩ := Array.any_eq_true'.mp hc0
  simp only [Bool.and_eq_true, beq_iff_eq] at hc0
  obtain ⟨hcn, hor⟩ := hc0
  obtain ⟨st, p, cands, hst, heq, hp, hc, hbest, hadm⟩ := update_cands j Y
  rw [heq]
  rw [hp] at hor
  simp only [List.any_eq_true] at hor
  obtain ⟨⟨name, mech⟩, hnm, hpolm⟩ := hor
  obtain ⟨pol, hpol⟩ : ∃ pol, name.bind N.routers[j].config.routingPolicies.find? = some pol := by
    cases h : name.bind N.routers[j].config.routingPolicies.find? with
    | none => rw [h] at hpolm; simp at hpolm
    | some pol => exact ⟨pol, rfl⟩
  rw [hpol] at hpolm
  dsimp only at hpolm
  obtain ⟨o, ho⟩ : ∃ o, Bgp.redistribute N.routers[j].config p pol mech c = .ok (some o) := by
    cases h : Bgp.redistribute N.routers[j].config p pol mech c with
    | error _ => rw [h] at hpolm; simp at hpolm
    | ok oo =>
      cases oo with
      | none => rw [h] at hpolm; simp at hpolm
      | some o => exact ⟨o, rfl⟩
  have hcm : c ∈ (Y j).main := base_mem_main hmain hcb
  have hcands := hc
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨announced, _, hc⟩ := bind_ok hc
  obtain ⟨received, _, hc⟩ := bind_ok hc
  obtain ⟨external, _, hc⟩ := bind_ok hc
  obtain ⟨aggs, _, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  have hnm' : (name, mech) ∈ (if N.routers[j].config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hnm
  have hoin : o ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (Array.mem_toList_iff.mpr hcm) (zs := #[o])
      (by
        have ho' : Bgp.redistribute N.routers[j.val].config p pol mech c = .ok (some o) := ho
        simp [ho', bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network (p := p) hoin
  obtain ⟨y, hy, hys⟩ : ∃ y ∈ cands, sourceKey y = sourceKey y1 := by
    rw [← hc]
    exact evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  have hyn : y.network = dst := by
    have h1 : y.network = y1.network := by simpa [sourceKey] using congrArg Prod.fst hys
    rw [h1, hy1n, redistribute_network ho, hcn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y j).main) (old := (Y j).bgp) hy
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  rw [← hbest] at hb
  rw [hyn] at hbn
  have hinvst : Inv j st := by
    have := inv_update j Y hinv
    rwa [heq] at this
  have hbU := mem_Uf hinvst hb hbn
  have hcandb : candB b = true := by
    have := hadm b hbc
    cases hnr : b.nonRouting
    · simp [candB, hbn, this hnr]
    · simp [candB, hbn, hnr]
  have := Array.all_eq_true'.mp hU b hbU
  simp only [hcandb, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact ⟨b, hb, hcandb, Or.inr this⟩

/-! ## Liveness: layers -/

def R (d : Nat) (k : Fin N.size) (x : RouterState) : Prop :=
  Inv k x ∧ MainOk k x ∧ (depth k < d → Good x)

theorem stage (ψ : Schedule N.size) (hψ : ψ.Fair) (env : N.system.Env)
    (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ d, ∃ T, ∀ t, T ≤ t → ∀ k, R d k (N.system.run ψ env N.init t k) := by
  intro d
  induction d with
  | zero =>
    have hm : ∀ j, ∃ T, ∀ t, T ≤ t → MainOk j (N.system.run ψ env N.init t j) := by
      intro j
      refine N.system.eventually_update ψ hψ env N.init j (fun _ _ => True) (MainOk j)
        ⟨0, fun _ _ _ => trivial⟩ ?_
      intro t Y _
      have : env t j = #[] := henv t j
      rw [this]
      exact mainOk_update j Y
    obtain ⟨T, hT⟩ := System.eventually_forall hm
    exact ⟨T, fun t ht k => ⟨inv_run ψ env henv t k, hT t ht k, fun h => absurd h (by omega)⟩⟩
  | succ d ih =>
    have hj : ∀ j, ∃ T, ∀ t, T ≤ t → R (d + 1) j (N.system.run ψ env N.init t j) := by
      intro j
      refine N.system.eventually_update ψ hψ env N.init j (R d) (R (d + 1) j) ih ?_
      intro t Y hY
      have : env t j = #[] := henv t j
      rw [this]
      refine ⟨inv_update j Y fun k => (hY k).1, mainOk_update j Y, fun _ => ?_⟩
      by_cases ho : j.val = origin
      · exact good_origin j ho Y (fun k => (hY k).1) (hY j).2.1
      · refine good_step j ho Y (fun k => (hY k).1) (hY j).2.1 fun k hk => (hY k).2.2 ?_
        omega
    exact System.eventually_forall hj

end FatTree.Guarded.K4.Trial
