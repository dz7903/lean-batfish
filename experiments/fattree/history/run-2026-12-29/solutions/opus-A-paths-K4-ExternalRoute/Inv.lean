import experiments.fattree.runs.trial.Policies

/-! # The invariant: every route for `p` is in `U` -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

variable {p : Prefix} {t : Nat}

theorem indexCheck : (List.finRange network.size).all
    (fun i => network.routers[i].index == i.val) = true := by native_decide

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  have := indexCheck
  simp only [List.all_eq_true, beq_iff_eq] at this
  exact this i (List.mem_finRange i)

theorem states_eq (Y : Fin network.size → RouterState) (k : Nat) (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  unfold Network.states; simp [hk]

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ k, InvS p t k (Y k))
    (k : Nat) (hk : k < network.size) : InvS p t ⟨k, hk⟩ (network.states Y k) := by
  rw [states_eq Y k hk]; exact hY _

theorem cands_fits (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    {bp : BgpProcess} (hbp : network.routers[i].bgp = some bp)
    {Y : Fin network.size → RouterState} (hY : ∀ k, InvS p t k (Y k)) {x : Input}
    (hx : Announced network p t i x) {old : RouterState} (hold : InvS p t i old) {oldMain : Rib}
    {cands : Array Route}
    (h : network.routers[i].bgpCandidates network.routers bp (network.states Y) old oldMain x
      = .ok cands) :
    ∀ y ∈ cands, y.network = p → U t i y := by
  have hf := routerFacts i
  have hagg : bp.aggregates = #[] := by
    obtain ⟨bp', h', ha, _⟩ := hf.bgp; rw [hbp] at h'; cases h'; exact ha
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  intro y hy hyp
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · -- originated: only from non-BGP routes, none of which is for `p`
    have hy := mem_localBest hy
    obtain ⟨⟨name, mech⟩, _, zs, hzs, hy⟩ := mem_collect horig hy
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · obtain ⟨x', hx', ws, hws, hy⟩ := mem_collect hzs hy
      have hr := mem_ret_toArray hws hy
      have hnet := redistribute_network hr
      have hU := hold.2 x' (by simp [Array.mem_toList_iff.mp hx']) (hnet ▸ hyp)
      unfold Bgp.redistribute at hr
      simp [hU.2.2.1, pure, Except.pure] at hr
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, _, _, _⟩ := mem_collect hannd hy
      rw [hf.ann] at ha; simp at ha
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      split at hzs
      · rename_i k hk
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨x', hx', ws, hws, hy⟩ := mem_collect hzs hy
        have himp := mem_ret_toArray hws hy
        have hx'p : x'.network = p := (importRoute_network himp).1 ▸ hyp
        have hlf := hf.links l hl
        obtain ⟨w, hw, _, hw'⟩ := exports_inBlock (block := (· == p))
          (U := (network.states Y l.sender).bgpBest ++ (network.states Y l.sender).main) hxs
          (fun z hz _ => Array.mem_append_left _ hz) (fun z hz _ => Array.mem_append_right _ hz)
          hlf.2.1 (by rw [hlf.2.2]; simp) (Array.mem_toList_iff.mp hx') (by simp [hx'p])
        have hwp : w.network = p := by
          rcases hw' with hw' | ⟨_, hw'⟩
          · rw [← (exportRoute_network hw').1, hx'p]
          · rw [← (exportMainRibRoute_network hw').1, hx'p]
        have hwU := (states_inv hY l.sender hlf.1).2 w (by
          rcases Array.mem_append.mp hw with hw | hw
          · exact Array.mem_append_right _ hw
          · exact Array.mem_append_left _ (Array.mem_append_left _ hw)) hwp
        rcases hw' with hw' | ⟨hb, _⟩
        · exact link_fits h1 h8 i hl hlf.1 hk hwU hw' himp
        · rw [hwU.2.2.1] at hb; cases hb
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · obtain ⟨⟨ip, a⟩, ha, zs, hzs, hy⟩ := mem_collect hextl hy
      simp only [] at hzs
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · rename_i ip' s he
        have himp := mem_ret_toArray hzs hy
        have ha := Array.mem_toList_iff.mp ha
        exact wan_fits hp h1 h8 i (Array.mem_of_find?_eq_some he) (hx.1 _ ha)
          (hx.2.1 _ ha) himp hyp
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs y hy
    rw [hagg] at ha; simp at ha

theorem inv_update (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) {x : Input} (hx : Announced network p t i x)
    (hY : ∀ k, InvS p t k (Y k)) : InvS p t i (network.system.update i Y x) := by
  refine ⟨update_fwd i Y hx (fun k => (hY k).1), ?_⟩
  obtain ⟨st, hst, heq⟩ := update_step i Y hx
  rw [heq]
  have hf := routerFacts i
  obtain ⟨bp, hbp, _, hmp⟩ := hf.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hbp hbgp
  have hold : InvS p t i (network.states Y network.routers[i].index) := by
    have := states_inv (p := p) (t := t) hY i.val i.isLt
    rw [index_eq]; exact this
  have hcands := cands_fits hp h1 h8 i hbp hY hx hold hc
  have hb : ∀ y ∈ st.bgp, y.network = p → U t i y := fun y hy =>
    hcands y (mem_selectBgp (Or.inl (by rw [← congrArg Prod.fst hres]; exact hy)))
  have hbb : ∀ y ∈ st.bgpBest, y.network = p → U t i y := fun y hy =>
    hcands y (mem_selectBgp (Or.inr (by rw [← congrArg Prod.snd hres]; exact hy)))
  have hstat' : stat = #[] := by
    unfold Router.activeStatics at hstat; rw [hf.stat] at hstat
    simp [Router.collect, pure, Except.pure] at hstat; exact hstat
  have hgens' : gens = #[] := by
    unfold Router.generated at hgens; rw [hf.gen] at hgens
    simp [pure, Except.pure] at hgens; exact hgens
  have hospf' : ospfRes = (#[], #[], #[], #[], #[]) := by
    unfold Router.ospfStep at hospf; rw [hf.ospf] at hospf
    simp [pure, Except.pure] at hospf; exact hospf.symm
  have hisis' : isisRes = (#[], #[], #[]) := by
    unfold Router.isisStep at hisis; rw [hf.isis] at hisis
    simp [pure, Except.pure] at hisis; exact hisis.symm
  intro y hy hyp
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · rw [hmain] at hy
    have hy := mem_mainRib hy
    rw [hstat', hgens', hospf', hisis', hbp] at hy
    simp only [Array.mem_append, Array.not_mem_empty, or_false] at hy
    rcases hy with hy | hy
    · obtain ⟨q, hq, hc⟩ := hf.base y hy
      exact absurd hyp (ne_of_fabric hp hq hc)
    · have hy := (Array.mem_filter.mp hy).1
      unfold exposed at hy
      simp only [hmp, Bool.not_false, ite_true] at hy
      exact hbb y hy hyp
  · exact hb y hy hyp
  · exact hbb y hy hyp

end FatTree.Paths.K4.Trial
