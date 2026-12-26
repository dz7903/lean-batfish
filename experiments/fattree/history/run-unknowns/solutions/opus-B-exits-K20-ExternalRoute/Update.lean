import experiments.fattree.runs.trial.Ext

/-!
# One router's update

The invariant (`Inv`): routes stay usable for forwarding, and every route a router holds for the
prefix has the router's pattern (`Good`). Every update keeps it (`inv_update`).
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model FatTree Reasoning

variable {N : Network}

/-- What `sOk` says. -/
structure SFacts (N : Network) (S : List Nat) : Prop where
  pat2 : patSane S (#[externalTag] ++ tenantComms S) = true
  pat1 : patSane S (#[downTag, externalTag] ++ tenantComms S) = true
  wan : wanSane S = true
  safe : ∀ v < N.size, ∀ l ∈ N.routers[v]!.bgpLinks, linkSafe N S v l = true
  wanOk : ∀ v < N.size, tierOf N v = 2 → wanOk N S v = true
  chain : ∀ v < N.size, tierOf N v = 0 → chainOk N S v = true

theorem sFacts {S : List Nat} (h : sOk N S = true) : SFacts N S := by
  unfold sOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Array.all_eq_true',
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun v hv l hl => (h4 v hv).1.1 l hl, fun v hv ht => ?_, fun v hv ht => ?_⟩
  · rcases (h4 v hv).1.2 with h | h
    · exact absurd ht h
    · exact h
  · rcases (h4 v hv).2 with h | h
    · exact absurd ht h
    · exact h

/-- The invariant of router `v`. -/
def Inv (N : Network) (p : Prefix) (S : List Nat) (v : Nat) (x : RouterState) : Prop :=
  AllFwd x ∧ ∀ r ∈ x.main ++ x.bgp ++ x.bgpBest, r.network = p → Good N S v r

theorem inv_empty (p : Prefix) (S : List Nat) (v : Nat) : Inv N p S v {} :=
  ⟨by simp [AllFwd, RouterState.routes, Every], by simp⟩

theorem states_inv {p : Prefix} {S : List Nat} {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, Inv N p S w.val (Y w)) (k : Nat) : Inv N p S k (N.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, ‹_›⟩
  · exact inv_empty p S k

theorem good_isBgp {S : List Nat} {v : Nat} {r : Route} (h : Good N S v r) : r.isBgpRoute = true := by
  simp [Route.isBgpRoute, h.bgp, h.gen]

theorem getElem!_of_getElem? {k : Nat} {r : Router} (h : N.routers[k]? = some r) :
    N.routers[k]! = r := by
  have hk : k < N.routers.size := by
    rcases Nat.lt_or_ge k N.routers.size with hk | hk
    · exact hk
    · rw [Array.getElem?_eq_none hk] at h; cases h
  rw [Array.getElem?_eq_getElem hk] at h
  simp only [Option.some.injEq] at h
  rw [getElem!_pos N.routers k hk, h]

/-- **Every candidate for the prefix has the router's pattern.** -/
theorem cands_good {p : Prefix} (hp : External p) (hr : routersOk N = true) {S : List Nat}
    (hS : SFacts N S) (v : Fin N.size) {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, Inv N p S w.val (Y w)) {x : Input}
    (hadm : Announced N p S [] v x) {old : RouterState} (hold : Inv N p S v.val old)
    {oldMain : Rib} {bp : BgpProcess} (hbp : N.routers[v].bgp = some bp) {cands : Array Route}
    (h : N.routers[v].bgpCandidates N.routers bp (N.states Y) old oldMain x = .ok cands) :
    ∀ y ∈ cands, y.network = p → Good N S v.val y := by
  have hN := netLike hp hr
  have hf := routerFacts_of hr v.isLt
  rw [← rt v] at h hbp
  intro y hy hyp
  rcases bgpCandidates_from h hy with
    ⟨pol, mech, x0, hx0, hred⟩ | ⟨a, ha, -⟩ | ⟨l, hl, k, hk, xs, hxs, x1, hx1, himp⟩ |
    ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hyys⟩
  · -- Redistributed: only BGP routes are in the main RIB for the prefix.
    have hx0p : x0.network = p := (redistribute_network hred).symm.trans hyp
    have hg := hold.2 x0 (by simp [hx0]) hx0p
    rw [redistribute_bgpRoute (good_isBgp hg)] at hred
    cases hred
  · rw [hf.ann] at ha; simp at ha
  · -- From a neighbor.
    have hlo := linkFacts (hf.links l hl)
    have hkk := getElem!_of_getElem? hk
    have hx1p : x1.network = p := (import_network himp).symm.trans hyp
    obtain ⟨x0, hx0U, hx0in, hx0⟩ := exports_inBlock (block := fun q => q == p)
      (U := (N.states Y l.sender).bgpBest ++ (N.states Y l.sender).main) hxs
      (fun z hz _ => Array.mem_append_left _ hz) (fun z hz _ => Array.mem_append_right _ hz)
      hlo.noadd (by rw [hlo.gens]; simp) hx1 (by simp [InBlock, hx1p])
    have hx0p : x0.network = p := by simpa [InBlock] using hx0in
    have hg : Good N S l.sender x0 := by
      refine (states_inv hY l.sender).2 x0 ?_ hx0p
      simp only [Array.mem_append] at hx0U ⊢
      rcases hx0U with h | h
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
    rcases hx0 with hx0 | ⟨hnb, -⟩
    · rw [← hkk] at hx0
      exact link_safe hN hlo hf.uoa (hS.safe v v.isLt l hl) hg hx0p hx0 himp
    · rw [good_isBgp hg] at hnb; cases hnb
  · -- From the WAN.
    have hem := Array.mem_of_find?_eq_some he
    have hea : e.1 = a.1 := by simpa using Array.find?_some he
    obtain ⟨net, path, comms, med, origin, ha2⟩ := hadm.1 a ha
    have hnet : net = p := by
      have := (import_network himp).symm.trans hyp
      rw [ha2] at this
      exact this
    have hin := hadm.2.1 a ha (by rw [ha2]; exact hnet)
    rw [ha2, ← hea] at himp hin
    have hcore : tierOf N v = 2 := by
      rcases hf.ext with h | h
      · exact h
      · rw [h] at hem; simp at hem
    have hext := hf.extAll e hem
    exact wan_safe hN (s := e.2) (ip := e.1) hem hcore hext.1 hf.uoa hext.2 hS.wan
      (hS.wanOk v v.isLt hcore) hnet hin himp
  · obtain ⟨ag, hag, -⟩ := aggregateRoutes_network hys y hyys
    obtain ⟨bp', hbp', hagg⟩ := hf.bgp
    rw [hbp] at hbp'
    cases hbp'
    rw [hagg] at hag
    simp at hag

theorem input_fwd {p : Prefix} {S : List Nat} {v : Fin N.size} {x : Input}
    (hadm : Announced N p S [] v x) : ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨net, path, comms, med, origin, h⟩ := hadm.1 a ha
  rw [h]; rfl

/-- **Updates keep the invariant.** -/
theorem inv_update {p : Prefix} (hp : External p) (hr : routersOk N = true) {S : List Nat}
    (hS : SFacts N S) (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hadm : Announced N p S [] v x) (hY : ∀ w : Fin N.size, Inv N p S w.val (Y w)) :
    Inv N p S v.val (N.system.update v Y x) := by
  have hf := routerFacts_of hr v.isLt
  have hidx : N.routers[v].index = v.val := by rw [← rt v]; exact hf.idx
  show Inv N p S v.val (N.routers[v].update N.routers (N.states Y) x)
  unfold Router.update
  split
  · rename_i st hst
    refine ⟨step_fwd hst (by rw [← rt v]; exact hf.fwd) (fun k => (states_inv hY k).1)
      (input_fwd hadm), ?_⟩
    obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, -, -, hmain⟩ :=
      step_parts hst
    obtain ⟨bp, hbp, -⟩ := hf.bgp
    rw [rt v] at hbp
    obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hbp hbgp
    have hold : Inv N p S v.val (N.states Y N.routers[v].index) := by
      rw [hidx]; exact states_inv hY v.val
    have hcg := cands_good hp hr hS v hY hadm hold hbp hc
    have hbb : ∀ r ∈ st.bgp ++ st.bgpBest, r.network = p → Good N S v.val r := by
      intro r hr' hrp
      refine hcg r (mem_selectBgp (st := Bgp.ribSettings bp)
        (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
        (old := (N.states Y N.routers[v].index).bgp) ?_) hrp
      rw [← heq]
      simpa using hr'
    intro r hr' hrp
    simp only [Array.mem_append] at hr'
    rcases hr' with (hm | hb) | hb
    · rw [hmain] at hm
      have hm := mem_mainRib hm
      simp only [Array.mem_append] at hm
      have hstat0 : stat = #[] := by
        have h0 := hf.stat
        rw [rt v] at h0
        unfold Router.activeStatics at hstat
        rw [h0] at hstat
        simpa [Router.collect, pure, Except.pure] using hstat.symm
      have hgens0 : gens = #[] := by
        have h0 := hf.gen
        rw [rt v] at h0
        unfold Router.generated at hgens
        rw [h0] at hgens
        simp only [Array.isEmpty_empty, if_true, pure, Except.pure, Except.ok.injEq] at hgens
        exact hgens.symm
      have hospf0 : ospfRes.2.2.2.2 = #[] := by
        have h0 := hf.ospf
        rw [rt v] at h0
        unfold Router.ospfStep at hospf
        rw [h0] at hospf
        simp only [pure, Except.pure, Except.ok.injEq] at hospf
        rw [← hospf]
      have hisis0 : isisRes.2.2 = #[] := by
        have h0 := hf.isis
        rw [rt v] at h0
        unfold Router.isisStep at hisis
        rw [h0] at hisis
        simp only [pure, Except.pure, Except.ok.injEq] at hisis
        rw [← hisis]
      rw [hstat0, hgens0, hospf0, hisis0] at hm
      simp only [Array.not_mem_empty, or_false] at hm
      rcases hm with hm | hm
      · have := base_ne hp hf (by rw [rt v]; exact hm)
        exact absurd hrp this
      · have hm := (Array.mem_filter.mp hm).1
        rw [hbp] at hm
        simp only at hm
        rcases mem_exposed hm with h | h
        · exact hbb r (Array.mem_append_left _ h) hrp
        · exact hbb r (Array.mem_append_right _ h) hrp
    · exact hbb r (Array.mem_append_left _ hb) hrp
    · exact hbb r (Array.mem_append_right _ hb) hrp
  · rename_i hst
    rw [hidx]
    exact states_inv hY v.val

end FatTree.Trial
