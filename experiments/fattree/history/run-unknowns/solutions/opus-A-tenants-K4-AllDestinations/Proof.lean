import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Routing
import experiments.fattree.runs.trial.Temporal

/-!
# Every edge router eventually selects a route to each server subnet (4 pods)
-/

namespace FatTree.Tenants.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.System LeanBatfish.Reasoning

/-! ## Computed facts -/

theorem globalB_true : globalB = true := by native_decide

theorem stepCheck_true : network.stepCheckX = true := by
  have h := globalB_true
  simp only [globalB, Bool.and_eq_true] at h
  exact h.1

theorem routerB_of (i : Fin network.size) : routerB i network.routers[i] = true := by
  have h := globalB_true
  simp only [globalB, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 i (List.mem_finRange i)

structure RFacts (i : Fin network.size) : Prop where
  index : network.routers[i].index = i.val
  fwd : fwdRouterB network.routers[i] = true
  keepsAdmin : network.routers[i].config.keepsAdmin = true
  ann : network.routers[i].announcements = #[]
  ext : network.routers[i].externalPeers = #[]
  bgp : ∃ p, network.routers[i].bgp = some p ∧ p.aggregates = #[]
  admin : ∀ l ∈ network.routers[i].bgpLinks,
    20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)
  links : ∀ l ∈ network.routers[i].bgpLinks, l.sender < network.size ∧
    l.session.reverse.advertiseInactive = true ∧ l.session.reverse.additionalPaths = false

theorem rfacts (i : Fin network.size) : RFacts i := by
  have h := routerB_of i
  simp only [routerB, adminB, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff,
    Array.all_eq_true', decide_eq_true_eq, Bool.not_eq_true', Option.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hidx, hfwd⟩, ⟨⟨⟨hka, hann⟩, hext⟩, hbgp⟩, hadm⟩, _⟩, _⟩, hlinks⟩ := h
  exact ⟨hidx, hfwd, hka, hann, hext, hbgp, hadm, fun l hl => and_assoc.mp (hlinks l hl)⟩

theorem destT_of {d : Prefix} (hd : destB d = true) :
    (∀ i : Fin network.size,
      network.blockRouterCheck (blk d) (Uof (Utab d)) noMenu network.routers[i] = true) ∧
    ∀ i : Fin network.size, FatTree.tier (FatTree.hostOf network i) = some 0 →
      goodB (Utab d) d 5 i = true := by
  simp only [destB, destT, Bool.and_eq_true, Array.all_eq_true', List.all_eq_true] at hd
  refine ⟨fun i => hd.1 _ (Array.getElem_mem _), fun i hi => ?_⟩
  have := hd.2 i (List.mem_finRange i)
  simpa [hi] using this

/-! ## Invariants -/

def AdmOK (s : RouterState) : Prop := ∀ u ∈ s.bgpBest, u.nonRouting = true ∨ 20 ≤ u.admin

def Inv (d : Prefix) (k : Fin network.size) (s : RouterState) : Prop :=
  KeepsBlock (blk d) (Uof (Utab d) k) s ∧ AllFwd s ∧ AdmOK s

theorem states_fin (Y : Fin network.size → RouterState) (k : Fin network.size) :
    network.states Y k.val = Y k := by
  simp [Network.states]

theorem states_all {P : Nat → RouterState → Prop} {Y : Fin network.size → RouterState}
    (hY : ∀ k : Fin network.size, P k (Y k)) (he : ∀ m, P m {}) : ∀ m, P m (network.states Y m) := by
  intro m
  unfold Network.states
  split
  · exact hY ⟨m, ‹_›⟩
  · exact he m

theorem allFwd_empty : AllFwd {} := by
  simp [AllFwd, RouterState.routes, Every]

theorem upd (i : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : FatTree.Quiet network i x) :
    ∃ st, network.routers[i].step network.routers (network.states Y) x = .ok st ∧
      network.system.update i Y x = st :=
  update_okX network stepCheck_true i Y x (by intro a ha; rw [hx] at ha; simp at ha)

theorem old_state (i : Fin network.size) (Y : network.system.States) :
    network.states Y network.routers[i].index = Y i := by
  rw [(rfacts i).index]; exact states_fin Y i

theorem inv_update {d : Prefix} (hd : destB d = true) (i : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : FatTree.Quiet network i x)
    (hY : ∀ k, Inv d k (Y k)) : Inv d i (network.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := upd i Y x hx
  rw [heq]
  have F := rfacts i
  have hK : ∀ m, KeepsBlock (blk d) (Uof (Utab d) m) (network.states Y m) :=
    states_all (P := fun m s => KeepsBlock (blk d) (Uof (Utab d) m) s) (fun k => (hY k).1)
      (fun _ => keepsBlock_empty)
  have hF : ∀ m, AllFwd (network.states Y m) :=
    states_all (P := fun _ s => AllFwd s) (fun k => (hY k).2.1) (fun _ => allFwd_empty)
  have hnone : ∀ a ∈ x, False := by intro a ha; rw [hx] at ha; simp at ha
  refine ⟨?_, ?_, ?_⟩
  · have := step_block hst ((destT_of hd).1 i) (hK _) (fun a ha => (hnone a ha).elim)
      (fun l _ => hK _) (fun l _ => hK _) (fun l _ => hK _)
    rwa [F.index] at this
  · exact step_fwd hst F.fwd hF (fun a ha => (hnone a ha).elim)
  · intro u hu
    obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
    obtain ⟨p, hp, hagg⟩ := F.bgp
    obtain ⟨cands, hc, heqc⟩ := Router.bgpStep_cands hp hbgp
    have hu' : u ∈ cands := by
      have h2 := congrArg Prod.snd heqc
      simp only at h2
      rw [h2] at hu
      exact mem_selectBgp (Or.inr hu)
    by_cases hnr : u.nonRouting = true
    · exact Or.inl hnr
    · right
      exact bgpCandidates_admin hc F.keepsAdmin F.ann hagg (by rw [F.ext]; simp) F.admin u hu'
        (by simpa using hnr)

theorem inv_init (d : Prefix) (k : Fin network.size) : Inv d k (network.init k) :=
  ⟨keepsBlock_empty, allFwd_empty, by simp [AdmOK, Network.init]⟩

/-! ## The main RIB holds the base routes -/

def E1 (i : Fin network.size) (s : RouterState) : Prop :=
  (∃ rs, s.main = mainRib rs) ∧
    ∀ b ∈ network.routers[i].base, b.nonRouting = false → ∃ y ∈ s.main, y.network = b.network

theorem e1_update (i : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : FatTree.Quiet network i x) : E1 i (network.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := upd i Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨⟨_, hmain⟩, fun b hb hnr => ?_⟩
  rw [hmain]
  exact mainRib_nonempty ⟨b, Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hb)))), rfl, hnr⟩

theorem resolved_of (i : Fin network.size) (s : RouterState) (hE : E1 i s) (hF : AllFwd s)
    (z : Route) (hz : nhB network.routers[i] z = true) :
    resolvedIn (Rib.ofRoutes s.main) z = true := by
  unfold nhB at hz
  unfold resolvedIn
  cases hn : z.nextHop with
  | ip nh =>
    simp only [hn, Bool.or_eq_true, beq_iff_eq, Array.any_eq_true', Bool.and_eq_true,
      Bool.not_eq_true'] at hz ⊢
    rcases hz with hagg | ⟨b, hbm, hb1, hb2⟩
    · exact Or.inl hagg
    · right
      obtain ⟨rs, hrs⟩ := hE.1
      obtain ⟨y, hy, hyn⟩ := hE.2 b hbm hb1
      have hfy : y.nonForwarding = false := (AllFwd.tables hF).1 y hy
      rw [hrs] at hy ⊢
      exact resolvable_mainRib hy hfy b.network.len.isLt (by rw [hyn]; exact hb2)
  | _ => simp only [hn] at hz ⊢

/-! ## Getting a route -/

def Has (d : Prefix) (s : RouterState) : Prop := ∃ u ∈ s.bgpBest, u.network = d

theorem okOpt_some {e : EvalM (Option Route)} (h : (okOpt e).isEmpty = false) :
    ∃ y, e = .ok (some y) := by
  rcases e with _ | _ | y
  · simp [okOpt] at h
  · simp [okOpt] at h
  · exact ⟨y, rfl⟩

theorem has_of_cand {d : Prefix} {i : Fin network.size} {Y : network.system.States}
    {st : RouterState} {p : BgpProcess} {cands : Array Route}
    (heqc : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[i].index).main)
      (network.states Y network.routers[i].index).bgp cands)
    {z : Route} (hz : z ∈ cands) (hzd : z.network = d) : Has d st := by
  obtain ⟨w, hw, hwn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
    (old := (network.states Y network.routers[i].index).bgp) hz
  have h2 := congrArg Prod.snd heqc
  simp only at h2
  exact ⟨w, h2 ▸ hw, hwn.trans hzd⟩

theorem origin_update {d : Prefix} (i : Fin network.size)
    (ho : originB (Utab d) d network.routers[i] = true)
    (Y : network.system.States) (x : Input) (hx : FatTree.Quiet network i x)
    (hInv : ∀ k, Inv d k (Y k)) (hE : E1 i (Y i)) : Has d (network.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := upd i Y x hx
  rw [heq]
  have F := rfacts i
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _⟩ := F.bgp
  obtain ⟨cands, hc, heqc⟩ := Router.bgpStep_cands hp hbgp
  unfold originB at ho
  simp only [hp, Bool.and_eq_true, Array.any_eq_true', Bool.not_eq_true', beq_iff_eq,
    Array.all_eq_true', Bool.or_eq_true, List.any_eq_true] at ho
  obtain ⟨⟨b, hbm, hb1, hb2⟩, hall⟩ := ho
  obtain ⟨y, hy, hyn⟩ := hE.2 b hbm hb1
  have hyd : y.network = d := hyn.trans hb2
  have hyr : y.nonRouting = false := by
    obtain ⟨rs, hrs⟩ := hE.1
    rw [hrs] at hy
    exact mainRib_routing hy
  have hyU : y ∈ Uof (Utab d) i :=
    (Every.ofKeeps (hInv i).1).1 y hy (show blk d y.network = true by simp [blk, hyd])
  have hm := hall y (by rw [F.index]; exact hyU)
  rcases hm with (h | h) | hm
  · rw [hyd] at h; simp at h
  · rw [hyr] at h; cases h
  obtain ⟨⟨name, mech⟩, hnm, hm⟩ := hm
  split at hm
  · rename_i pol hpol
    simp only [Bool.not_eq_true', Array.isEmpty_iff] at hm
    obtain ⟨y', hy'⟩ := okOpt_some (by simpa using hm)
    obtain ⟨z, hz, hzn⟩ := bgpCandidates_orig hc hnm hpol (x := y)
      (by rw [old_state]; exact hy) hy'
    exact has_of_cand heqc hz (by rw [hzn, redistribute_network hy', hyd])
  · simp at hm

theorem provider_update {d : Prefix} (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[i].bgpLinks)
    (hpass : passes (Utab d) d network.routers[i] l = true) (K : Fin network.size)
    (hK : K.val = l.sender)
    (Y : network.system.States) (x : Input) (hx : FatTree.Quiet network i x)
    (hInv : ∀ k, Inv d k (Y k)) (hE : E1 i (Y i)) (hH : Has d (Y K)) :
    Has d (network.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := upd i Y x hx
  rw [heq]
  have F := rfacts i
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _⟩ := F.bgp
  obtain ⟨cands, hc, heqc⟩ := Router.bgpStep_cands hp hbgp
  have hsender : network.states Y l.sender = Y K := by rw [← hK]; exact states_fin Y K
  have hkK : network.routers[l.sender]? = some network.routers[K] := by
    rw [← hK]; exact Array.getElem?_eq_getElem _
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hkK
  obtain ⟨u, hu, hud⟩ := hH
  have hU : u ∈ Uof (Utab d) l.sender := by
    rw [← hK]; exact (Every.ofKeeps (hInv K).1).2.2.1 u hu (show blk d u.network = true by simp [blk, hud])
  have hadm := (hInv K).2.2 u hu
  unfold passes at hpass
  rw [hkK] at hpass
  dsimp only at hpass
  simp only [Array.all_eq_true'] at hpass
  have hm := hpass u hU
  simp only [hud, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hm
  rcases hm with ⟨hnr, hlt⟩ | hm
  · rcases hadm with h | h
    · rw [hnr] at h; cases h
    · omega
  split at hm
  · rename_i e he
    split at hm
    · rename_i z hz
      obtain ⟨hlk, hadv, hap⟩ := F.links l hl
      obtain ⟨pk, hpk, _⟩ := (rfacts K).bgp
      have hem : e ∈ xs := exports_mem_adv hxs hpk hap hadv (by rw [hsender]; exact hu) he
      have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[i].index).main) z
          = true := by
        rw [old_state]; exact resolved_of i (Y i) hE (hInv i).2.1 z hm
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hkK xs hxs e hem z hz hres
      refine has_of_cand heqc hy ?_
      have hyz : y.network = z.network := congrArg Prod.fst hyk
      rw [hyz]
      show z.network = d
      rw [(importRoute_network hz).1, (exportRoute_network he).1, hud]
    · simp at hm
  · simp at hm

/-! ## Runs -/

section Runs

variable {d : Prefix} (hd : destB d = true) (ψ : Schedule network.size) (hψ : ψ.Fair)
  (env : network.system.Env) (henv : ∀ t i, FatTree.Quiet network i (env t i))

include hd henv in
theorem inv_always : ∀ t k, Inv d k (network.system.run ψ env network.init t k) :=
  run_invariant_adm _ (FatTree.Quiet network) (Inv d) network.init (inv_init d)
    (fun i Y x hx hY => inv_update hd i Y x hx hY) ψ env henv

include hψ henv in
theorem e1_ev (i : Fin network.size) :
    EvAlways fun t => E1 i (network.system.run ψ env network.init t i) :=
  evAlways_update _ (FatTree.Quiet network) ψ hψ env henv network.init i (fun _ _ => True)
    (E1 i) (fun _ => EvAlways.of_always fun _ => trivial)
    (fun Y x hx _ => e1_update i Y x hx)

include hd hψ henv in
theorem origin_ev (i : Fin network.size) (ho : originB (Utab d) d network.routers[i] = true) :
    EvAlways fun t => Has d (network.system.run ψ env network.init t i) := by
  refine evAlways_update _ (FatTree.Quiet network) ψ hψ env henv network.init i
    (fun k s => Inv d k s ∧ (k = i → E1 i s)) (Has d) (fun k => ?_)
    (fun Y x hx hY => origin_update i ho Y x hx (fun k => (hY k).1) ((hY i).2 rfl))
  refine EvAlways.and (EvAlways.of_always fun t => inv_always hd ψ env henv t k) ?_
  by_cases hk : k = i
  · subst hk
    exact (e1_ev ψ hψ env henv k).mono fun _ h _ => h
  · exact EvAlways.of_always fun _ h => absurd h hk

include hd hψ henv in
theorem provider_ev (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[i].bgpLinks)
    (hpass : passes (Utab d) d network.routers[i] l = true) (K : Fin network.size)
    (hK : K.val = l.sender)
    (hKev : EvAlways fun t => Has d (network.system.run ψ env network.init t K)) :
    EvAlways fun t => Has d (network.system.run ψ env network.init t i) := by
  refine evAlways_update _ (FatTree.Quiet network) ψ hψ env henv network.init i
    (fun k s => Inv d k s ∧ (k = i → E1 i s) ∧ (k = K → Has d s)) (Has d) (fun k => ?_)
    (fun Y x hx hY => provider_update i hl hpass K hK Y x hx (fun k => (hY k).1)
      ((hY i).2.1 rfl) ((hY K).2.2 rfl))
  refine EvAlways.and (EvAlways.of_always fun t => inv_always hd ψ env henv t k)
    (EvAlways.and ?_ ?_)
  · by_cases hk : k = i
    · subst hk
      exact (e1_ev ψ hψ env henv k).mono fun _ h _ => h
    · exact EvAlways.of_always fun _ h => absurd h hk
  · by_cases hk : k = K
    · subst hk
      exact hKev.mono fun _ h _ => h
    · exact EvAlways.of_always fun _ h => absurd h hk

include hd hψ henv in
theorem chain : ∀ fuel (i : Fin network.size), goodB (Utab d) d fuel i = true →
    EvAlways fun t => Has d (network.system.run ψ env network.init t i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i h
    simp only [goodB, Array.getElem?_eq_getElem i.isLt] at h
    exact origin_ev hd ψ hψ env henv i h
  | succ fuel ih =>
    intro i h
    simp only [goodB, Array.getElem?_eq_getElem i.isLt, Bool.or_eq_true,
      Array.any_eq_true', Bool.and_eq_true] at h
    rcases h with h | ⟨l, hl, hpass, hgood⟩
    · exact origin_ev hd ψ hψ env henv i h
    · have hlt := ((rfacts i).links l hl).1
      exact provider_ev hd ψ hψ env henv i hl hpass ⟨l.sender, hlt⟩ rfl
        (ih ⟨l.sender, hlt⟩ hgood)

end Runs

theorem eventually_reach (d : Prefix) (hd : destB d = true) :
    network.system.EventuallyStable (FatTree.Quiet network) network.init
      (FatTree.Reach.Requirement network d) := by
  intro ψ hψ env henv
  have h := EvAlways.fin (fun i t => FatTree.IsEdge network i →
      Has d (network.system.run ψ env network.init t i)) fun i => by
    by_cases hi : FatTree.IsEdge network i
    · exact (chain hd ψ hψ env henv 5 i ((destT_of hd).2 i hi)).mono fun _ h _ => h
    · exact EvAlways.of_always fun _ h => absurd h hi
  obtain ⟨T, hT⟩ := h
  exact ⟨T, fun t ht i hi => hT t ht i hi⟩

theorem destB_all : ∀ p, p < 4 → ∀ x, x < 2 → destB (FatTree.serverSubnet p x) = true := by
  have h : ((List.range 4).all fun p => (List.range 2).all fun x =>
      destB (FatTree.serverSubnet p x)) = true := by native_decide
  intro p hp x hx
  simp only [List.all_eq_true, List.mem_range] at h
  exact h p hp x hx

end FatTree.Tenants.K4.Trial
