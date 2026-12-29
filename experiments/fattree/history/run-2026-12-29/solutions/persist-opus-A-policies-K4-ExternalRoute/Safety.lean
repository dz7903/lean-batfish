import experiments.fattree.runs.trial.Transfer

/-!
# Safety: every route for `p` that any router holds is good
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning Company Company.Abs

def GoodT (p : Prefix) (t s τ : Nat) (r : Route) : Prop := Good p t s r ∧ TierOK τ r

def Inv (p : Prefix) (t s τ : Nat) (x : RouterState) : Prop :=
  (∀ r ∈ x.bgp, r.network = p → GoodT p t s τ r) ∧ (∀ r ∈ x.bgpBest, r.network = p → GoodT p t s τ r) ∧
  (∀ r ∈ x.main, r.network = p → GoodT p t s τ r)

def PInv (p : Prefix) (t s τ : Nat) (x : RouterState) : Prop :=
  AllFwd x ∧ Inv p t s τ x ∧ ∃ rs, x.main = mainRib rs

def routerShape (r : Router) : Bool :=
  r.announcements.isEmpty && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospf.isNone && r.isis.isNone && (r.bgp.all fun p => p.aggregates.isEmpty) && r.bgp.isSome &&
  r.base.all (fun b => [1, 2, 3, 4].all fun d => !(destBlock d).containsPrefix b.network) &&
  fwdRouterB r

theorem routers_shape : network.routers.all routerShape = true ∧ network.stepCheck = true := by
  native_decide

theorem routerShape_of (j : Fin network.size) : routerShape network.routers[j] = true := by
  have := routers_shape.1
  simp only [Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

theorem states_of {Y : Fin network.size → RouterState} {P : Nat → RouterState → Prop} (hY : ∀ k : Fin network.size, P k.val (Y k))
    (h0 : ∀ k, P k {}) (k : Nat) : P k (network.states Y k) := by
  unfold Network.states; split
  · exact hY ⟨k, ‹_›⟩
  · exact h0 k

theorem inv_empty (p : Prefix) (t s τ : Nat) : PInv p t s τ {} := by
  refine ⟨?_, ⟨by simp, by simp, by simp⟩, ⟨#[], rfl⟩⟩
  simp [AllFwd, RouterState.routes, Every]

theorem gws_tier : (List.range network.size).all (fun i => (network.routers[i]!).externalPeers.isEmpty || tierOf i == 3) = true := by
  native_decide

theorem gw_tier (i : Fin network.size) (h : network.routers[i].externalPeers.toList ≠ []) : tierOf i.val = 3 := by
  have := gws_tier
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at this
  rcases this i.val i.isLt with h1 | h1
  · exfalso; apply h
    simp only [getElem!_pos network.routers i.val i.isLt, Array.isEmpty_iff] at h1
    simp [Fin.getElem_fin, h1]
  · exact h1

/-- The candidates for `p` of a router's BGP RIB are good. -/
theorem cands_good {p : Prefix} {d t s : Nat} (hd : InDest d p) (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (i : Fin network.size)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Announced network p t s i x)
    (hY : ∀ k : Fin network.size, PInv p t s (tierOf k.val) (Y k)) {pr : BgpProcess} (hpr : network.routers[i].bgp = some pr)
    {cands : Array Route}
    (hc : network.routers[i].bgpCandidates network.routers pr (network.states Y) (network.states Y network.routers[i].index)
      (Rib.ofRoutes (network.states Y network.routers[i].index).main) x = .ok cands) :
    ∀ y ∈ cands, y.network = p → GoodT p t s (tierOf i.val) y := by
  have hsh := routerShape_of i
  simp only [routerShape, Bool.and_eq_true] at hsh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hann, _⟩, _⟩, _⟩, _⟩, hagg⟩, _⟩, _⟩, _⟩ := hsh
  have hYs : ∀ k, PInv p t s (tierOf k) (network.states Y k) := states_of (P := fun k x => PInv p t s (tierOf k) x) hY (fun k => inv_empty p t s _)
  intro y hy hyp
  rcases bgpCandidates_from hc hy with ⟨pol, mech, z, hz, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, z, hz, himp⟩ |
    ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hy'⟩
  · -- Redistribution of a main-RIB route: not for `p`, which only BGP routes have.
    have hzn : z.network = p := by rw [← redistribute_network hred]; exact hyp
    have hg := ((hYs _).2.1.2.2 z hz hzn).1
    have hbgp : z.isBgpRoute = true := by
      simp [Route.isBgpRoute, hg.2.2.2.2.1, hg.2.2.2.1]
    unfold Bgp.redistribute at hred
    simp [hbgp, pure, Except.pure] at hred
  · -- No announcements.
    have : network.routers[i].announcements = #[] := by simpa using hann
    rw [this] at ha; simp at ha
  · -- From a neighbor.
    have hzn : z.network = p := by rw [← (importRoute_network himp).1]; exact hyp
    have hsafe := routerSafe_of i
    simp only [routerSafe, Bool.and_eq_true, Array.all_eq_true'] at hsafe
    obtain ⟨⟨⟨⟨_, hso⟩, hsor⟩, _⟩, _⟩ := hsafe.2 l hl
    simp only [sessionOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hsor
    have hlt : l.sender < network.size := by
      have := hk; simp only [Array.getElem?_eq_some_iff] at this; exact this.1
    have hYk := hYs l.sender
    obtain ⟨x0, hx0, hx0n, hexp | ⟨hnb, _⟩⟩ := exports_inBlock (block := fun q => q == p)
      (U := (network.states Y l.sender).bgpBest ++ (network.states Y l.sender).main) hxs
      (fun r hr _ => Array.mem_append_left _ hr) (fun r hr _ => Array.mem_append_right _ hr)
      hsor.1.2 (by intro g hg; have := hsor.2; rw [Array.isEmpty_iff] at this; rw [this] at hg; simp at hg) hz (by simp [InBlock, hzn])
    · have hx0n' : x0.network = p := by simpa [InBlock] using hx0n
      have hg0 : GoodT p t s (tierOf l.sender) x0 := by
        rcases Array.mem_append.mp hx0 with h | h
        · exact hYk.2.1.2.1 x0 h hx0n'
        · exact hYk.2.1.2.2 x0 h hx0n'
      exact ⟨(transfer_good hs1 hs3 i l hl k hk hg0.1 hexp himp).1, transfer_tier hs1 hs3 i l hl k hk hg0.1 hg0.2 hexp himp⟩
    · have hx0n' : x0.network = p := by simpa [InBlock] using hx0n
      have hg0 : Good p t s x0 := by
        rcases Array.mem_append.mp hx0 with h | h
        · exact (hYk.2.1.2.1 x0 h hx0n').1
        · exact (hYk.2.1.2.2 x0 h hx0n').1
      simp [Route.isBgpRoute, hg0.2.2.2.2.1, hg0.2.2.2.1] at hnb
  · -- From the WAN.
    have hyn : a.2.network = p := by rw [← (importRoute_network himp).1]; exact hyp
    obtain ⟨hform, hord, _⟩ := hx
    obtain ⟨network', asPath, communities, med, origin, ha2⟩ := hform a ha
    have hnet : network' = p := by rw [← hyn, ha2]; rfl
    subst hnet
    have hord' := hord a ha hyn
    rw [ha2] at hord' himp
    have hgz := wan_good hs1 hs3 i e (Array.mem_of_find?_eq_some he) a.1 asPath communities med origin hord' himp
    refine ⟨hgz, ?_, ?_⟩
    · intro hlt
      have := gw_tier i (List.ne_nil_of_mem (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some he)))
      omega
    · intro a' ha' h42
      have hzp := wan_path hs1 hs3 i e (Array.mem_of_find?_eq_some he) a.1 asPath communities med origin hord' himp
      rw [hzp] at ha'
      obtain ⟨_, _, ⟨asns, hpath, hasns⟩, _⟩ := hord'
      have hp' : asPath = ((64500 :: asns).map AsSet.single).toArray := by
        simpa [Route.asPath, announcement] using hpath
      rw [hp'] at ha'
      simp only [List.map_cons, List.mem_toArray, List.mem_cons, List.mem_map] at ha'
      exfalso
      rcases ha' with h | ⟨b, hb, hbe⟩
      · simp only [AsSet.single, AsSet.mk.injEq] at h
        have : a' = 64500 := by simpa using h.1
        rw [this] at h42; exact absurd h42 (by decide)
      · simp only [AsSet.single, AsSet.mk.injEq] at hbe
        have hba : b = a' := by simpa using hbe.1
        have hlt := (hasns b hb).2
        rw [hba] at hlt
        exact absurd h42 (Nat.not_le.mpr hlt)
  · -- No aggregates.
    obtain ⟨ag, hag, _⟩ := aggregateRoutes_network hys y hy'
    rw [hpr] at hagg
    simp only [Option.all_some, Array.isEmpty_iff] at hagg
    rw [hagg] at hag; simp at hag


theorem pinv_update {p : Prefix} {d t s : Nat} (hd : InDest d p) (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (i : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Announced network p t s i x) (hY : ∀ k : Fin network.size, PInv p t s (tierOf k.val) (Y k)) :
    PInv p t s (tierOf i.val) (network.system.update i Y x) := by
  have hnh : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
    intro a ha
    obtain ⟨n', ap, cs, med, orig, h⟩ := hx.1 a ha
    rw [h]; rfl
  obtain ⟨st, hst, hupd⟩ := update_ok network routers_shape.2 i Y x hnh
  rw [hupd]
  have hsh := routerShape_of i
  simp only [routerShape, Bool.and_eq_true] at hsh
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hcs⟩, hgr⟩, hos⟩, his⟩, _⟩, hbs⟩, hbase⟩, hfwd⟩ := hsh
  have hYs : ∀ k, PInv p t s (tierOf k) (network.states Y k) := states_of (P := fun k x => PInv p t s (tierOf k) x) hY (fun k => inv_empty p t s _)
  refine ⟨step_fwd hst hfwd (fun k => (hYs k).1) ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨n', ap, cs, med, orig, h⟩ := hx.1 a ha
    rw [h]; rfl
  · obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts hst
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp hbs
    obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hpr hbgp
    have hcg := cands_good hd hd1 hd4 hs1 hs3 i Y x hx hY hpr hc
    have hkb : ∀ y ∈ st.bgp, y.network = p → GoodT p t s (tierOf i.val) y := by
      intro y hy hyp
      have hsel1 := congrArg Prod.fst hsel
      simp only at hsel1
      rw [hsel1] at hy
      exact hcg y (mem_selectBgp (Or.inl hy)) hyp
    have hbb : ∀ y ∈ st.bgpBest, y.network = p → GoodT p t s (tierOf i.val) y := by
      intro y hy hyp
      have hsel2 := congrArg Prod.snd hsel
      simp only at hsel2
      rw [hsel2] at hy
      exact hcg y (mem_selectBgp (Or.inr hy)) hyp
    refine ⟨hkb, hbb, ?_⟩
    intro y hy hyp
    rw [hmain] at hy
    have hy := mem_mainRib hy
    have hstat' : stat = #[] := by
      unfold Router.activeStatics at hstat
      have := Array.isEmpty_iff.mp hcs
      rw [this] at hstat
      simpa [Router.collect, pure, Except.pure] using hstat.symm
    have hgens' : gens = #[] := by
      unfold Router.generated at hgens
      simp only [hgr, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hgens
      exact hgens.symm
    have hospf' : ospfRes.2.2.2.2 = #[] := by
      unfold Router.ospfStep at hospf
      have := Option.isNone_iff_eq_none.mp hos
      simp only [this, pure, Except.pure, Except.ok.injEq] at hospf
      rw [← hospf]
    have hisis' : isisRes.2.2 = #[] := by
      unfold Router.isisStep at hisis
      have := Option.isNone_iff_eq_none.mp his
      simp only [this, pure, Except.pure, Except.ok.injEq] at hisis
      rw [← hisis]
    rw [hstat', hgens', hospf', hisis'] at hy
    simp only [Array.append_empty, Array.mem_append] at hy
    rcases hy with hy | hy
    · -- Base routes are not for `p`.
      exfalso
      simp only [Array.all_eq_true', List.all_eq_true] at hbase
      have := hbase y hy d (by
        rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl | rfl | rfl | rfl <;> simp)
      rw [hyp, hd.1] at this
      cases this
    · rw [hpr] at hy
      simp only [Array.mem_filter] at hy
      rcases mem_exposed hy.1 with h | h
      · exact hkb y h hyp
      · exact hbb y h hyp
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
    exact ⟨_, hmain⟩

end Company.Policies.K4
