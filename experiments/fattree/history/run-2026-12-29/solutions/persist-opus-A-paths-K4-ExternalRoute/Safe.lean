import experiments.fattree.runs.trial.Net

/-!
# Safety: what every router holds for the external prefix

`GoodR p t tier r`: route `r` for `p` carries 65003:1 (and 65000:1 below the cores), neither
NO_EXPORT nor NO_ADVERTISE, and its AS path is fabric ASes (as many as the tiers it went down)
followed by a WAN path of class `t` only.
-/

namespace FT

open LeanBatfish LeanBatfish.Model FatTree

def WOK (t : Nat) (asns : List Nat) : Prop :=
  (∀ a ∈ asns, 0 < a ∧ a < 4200000000) ∧
  ∀ v, 1 ≤ v → v ≤ 8 →
    (regexFind (classRegex v) (AsPath.render ((64500 :: asns).map AsSet.single).toArray) = .ok true ↔ v = t)

def GoodR (p : Prefix) (t : Nat) (tier : Nat) (r : Route) : Prop :=
  r.network = p ∧ r.bgp.isSome = true ∧ r.generated = false ∧
  r.communities.contains externalTag = true ∧ r.communities.contains Bgp.noExport = false ∧
  r.communities.contains Bgp.noAdvertise = false ∧ (tier ≠ 2 → r.communities.contains downTag = true) ∧
  ∃ fs asns, r.asPath = ((fs ++ 64500 :: asns).map AsSet.single).toArray ∧ fs.length + tier = 2 ∧
    (∀ f ∈ fs, f ∈ caASes) ∧ WOK t asns

theorem contains_iff {cs : CommunitySet} {c : Community} : cs.contains c = true ↔ c ∈ cs.toArray := by
  simp [CommunitySet.contains]

theorem contains_false {cs : CommunitySet} {c : Community} : cs.contains c = false ↔ c ∉ cs.toArray := by
  rw [← contains_iff]; simp

theorem K0_sound (c : Configuration) (z : Route) : ∀ g v w, K0 c g = some v → GuardV c z g w → w = v :=
  Kof_sound (by intro c b h; simp [noCK] at h) (by intro re b h; simp at h) (by intro n b l h; simp at h)

theorem Kdown_sound (c : Configuration) (z : Route) (hz : z.communities.contains downTag = true) :
    ∀ g v w, Kdown c g = some v → GuardV c z g w → w = v :=
  Kof_sound (by intro c b h; simp only [downCK] at h; split at h <;> simp_all)
    (by intro re b h; simp at h) (by intro n b l h; simp at h)

theorem isStandard_down : downTag.isStandard = true := rfl
theorem isStandard_ext : externalTag.isStandard = true := rfl

theorem netSafe_true : netSafe = true := by native_decide

theorem routerSafe_of (i : Fin N.size) : routerSafe i.val = true := by
  have := netSafe_true
  simp only [netSafe, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact this.1.1.2 i.val (by have := this.1.1.1; omega)

theorem N_size : N.size = 20 := by
  have := netSafe_true
  simp only [netSafe, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1

theorem linkSafe_of {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) : linkSafe i.val l = true := by
  have h := routerSafe_of i
  simp only [routerSafe, Bool.and_eq_true, Array.all_eq_true'] at h
  have : N.routers[i.val]! = N.routers[i] := by simp
  rw [this] at h
  exact h.1.1.2 l hl


theorem linkSafe_parts {i : Nat} {l : BgpLink} (h : linkSafe i l = true) :
    l.sender < 20 ∧ l.session.reverse.isEbgp = true ∧
    l.session.reverse.localEnd.af.capabilities.sendCommunity = true ∧
    l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false ∧
    l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always ∧
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    l.session.reverse.localAs = asOf l.sender ∧ l.session.localAs = asOf i ∧
    (isUp l.sender i = true ∨ isDown l.sender i = true) ∧
    ∃ se si, expRM (N.routers[l.sender]!).config l.session.reverse = some se ∧
      impRM (N.routers[i]!).config l.session = some si ∧
      (∀ x ∈ absRM (K0 (N.routers[l.sender]!).config) 12 se, x.1 = true →
        litsOK x.2 = true ∧ (tierOf l.sender ≠ 2 ∨ addsC downTag x.2 = true)) ∧
      (∀ x ∈ absRM (K0 (N.routers[i]!).config) 12 si, x.1 = true → litsOK x.2 = true) ∧
      (isUp l.sender i = true → ∀ x ∈ absRM (Kdown (N.routers[l.sender]!).config) 12 se, x.1 = false) := by
  unfold linkSafe at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h12⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, by simpa using h7, h8, h9, h10, ?_⟩
  split at h12
  · rename_i se si hse hsi
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h12
    obtain ⟨⟨ha, hb⟩, hc⟩ := h12
    refine ⟨se, si, hse, hsi, ?_, ?_, ?_⟩
    · intro x hx hx1
      rcases ha x hx with h | h
      · simp [hx1] at h
      · exact ⟨h.1, by simpa using h.2⟩
    · intro x hx hx1
      rcases hb x hx with h | h
      · simp [hx1] at h
      · exact h
    · intro hup x hx
      rcases hc with h | h
      · simp [hup] at h
      · simpa using h x hx
  · simp at h12


theorem litsOK_iff {sets : List Statement} (h : litsOK sets = true) :
    ∀ c ∈ sets.flatMap scLits, c ≠ Bgp.noExport ∧ c ≠ Bgp.noAdvertise := by
  intro c hc
  simp only [litsOK, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact h c hc

theorem addsC_iff {c : Community} {sets : List Statement} (h : addsC c sets = true) :
    sets.any isSC = true ∧ c ∈ sets.flatMap scLits := by
  simp only [addsC, Bool.and_eq_true, List.contains_iff_mem] at h
  exact h

theorem tierOf_le (i : Nat) : tierOf i ≤ 2 := by unfold tierOf; split <;> (try split) <;> omega

theorem tier2_lt {k : Nat} (h : tierOf k ≠ 0) : k < 12 := by
  unfold tierOf at h; split at h
  · omega
  · split at h <;> omega

theorem asOf_ca {k : Nat} (h : k < 12) : asOf k ∈ caASes := by
  simp only [caASes, List.mem_map, List.mem_range]
  exact ⟨k, h, rfl⟩

theorem path_cons (a : Nat) (fs asns : List Nat) :
    #[AsSet.single a] ++ ((fs ++ 64500 :: asns).map AsSet.single).toArray =
      (((a :: fs) ++ 64500 :: asns).map AsSet.single).toArray := by
  simp

/-- A route sent down a link stays good. -/
theorem down_transfer {p : Prefix} {t i : Nat} {l : BgpLink} (hs : linkSafe i l = true)
    (hdn : isDown l.sender i = true) {z x y : Route} (hz : GoodR p t (tierOf l.sender) z)
    (hx : Bgp.exportRoute (N.routers[l.sender]!).config l.session.reverse z = .ok (some x))
    (hy : Bgp.importRoute (N.routers[i]!).config l.session x = .ok (some y)) : GoodR p t (tierOf i) y := by
  obtain ⟨_, heb, hsc, hsx, _, _, _, hla, _, _, se, si, hse, hsi, hel, hil, _⟩ := linkSafe_parts hs
  obtain ⟨sets, hmem, hpath, hnet, hgen, _, hcomm, _⟩ := export_facts hse heb hsc hsx (K0_sound _ z) hx
  obtain ⟨hlo, hdo⟩ := hel _ hmem rfl
  obtain ⟨sets', hmem', hpath', _, hnet', hgen', hbs', hcomm', _⟩ := import_facts hsi (K0_sound _ x) hy
  have hlo' := hil _ hmem' rfl
  simp only at hlo hdo hlo'
  have hl1 := litsOK_iff hlo
  have hl2 := litsOK_iff hlo'
  obtain ⟨hzn, hzb, hzg, hze, hzne, hzna, hzd, fs, asns, hzp, hzl, hzf, hzw⟩ := hz
  have htier : tierOf l.sender = tierOf i + 1 := by simpa [isDown] using hdn
  have hk12 : l.sender < 12 := tier2_lt (by omega)
  -- communities
  have hx_of : ∀ c, c ∈ x.communities.toArray → c ∈ z.communities.toArray ∨ c ∈ sets.flatMap scLits := by
    intro c hc; exact ((hcomm c).mp hc).1.imp id (fun h => h.2)
  have hy_of : ∀ c, c ∈ y.communities.toArray → c ∈ x.communities.toArray ∨ c ∈ sets'.flatMap scLits := by
    intro c hc; exact ((hcomm' c).mp hc).imp id (fun h => h.2)
  have hnot : ∀ c, c ∉ z.communities.toArray → (∀ d ∈ sets.flatMap scLits, d ≠ c) →
      (∀ d ∈ sets'.flatMap scLits, d ≠ c) → c ∉ y.communities.toArray := by
    intro c hcz h1 h2 hcy
    rcases hy_of c hcy with hcx | hcl
    · rcases hx_of c hcx with hc | hc
      · exact hcz hc
      · exact h1 c hc rfl
    · exact h2 c hcl rfl
  have hyes : ∀ c, c.isStandard = true → (c ∈ z.communities.toArray ∨ c ∈ sets.flatMap scLits ∧ sets.any isSC = true) →
      c ∈ y.communities.toArray := by
    intro c hst hc
    apply (hcomm' c).mpr; left
    apply (hcomm c).mpr
    refine ⟨?_, hst⟩
    rcases hc with hc | ⟨hc, hsc⟩
    · exact Or.inl hc
    · exact Or.inr ⟨hsc, hc⟩
  refine ⟨by rw [hnet', hnet, hzn], hbs', by rw [hgen', hgen, hzg], ?_, ?_, ?_, ?_, ?_⟩
  · exact contains_iff.mpr (hyes _ isStandard_ext (Or.inl (contains_iff.mp hze)))
  · exact contains_false.mpr (hnot _ (contains_false.mp hzne) (fun d hd => (hl1 d hd).1)
      (fun d hd => (hl2 d hd).1))
  · exact contains_false.mpr (hnot _ (contains_false.mp hzna) (fun d hd => (hl1 d hd).2)
      (fun d hd => (hl2 d hd).2))
  · intro _
    apply contains_iff.mpr
    apply hyes _ isStandard_down
    rcases hdo with h | h
    · exact Or.inl (contains_iff.mp (hzd h))
    · obtain ⟨h1, h2⟩ := addsC_iff h; exact Or.inr ⟨h2, h1⟩
  · refine ⟨asOf l.sender :: fs, asns, ?_, ?_, ?_, hzw⟩
    · rw [hpath', hpath, hla, hzp, path_cons]
    · simp only [List.length_cons]; omega
    · intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact asOf_ca hk12
      · exact hzf f hf

/-- No route for the prefix goes up a link. -/
theorem up_reject {p : Prefix} {t i : Nat} {l : BgpLink} (hs : linkSafe i l = true)
    (hup : isUp l.sender i = true) {z x : Route} (hz : GoodR p t (tierOf l.sender) z)
    (hx : Bgp.exportRoute (N.routers[l.sender]!).config l.session.reverse z = .ok (some x)) : False := by
  obtain ⟨_, heb, hsc, hsx, _, _, _, _, _, _, se, si, hse, _, _, _, hupr⟩ := linkSafe_parts hs
  have htier : tierOf i = tierOf l.sender + 1 := by simpa [isUp] using hup
  have hd : z.communities.contains downTag = true := hz.2.2.2.2.2.2.1 (by have := tierOf_le i; omega)
  obtain ⟨sets, hmem, _⟩ := export_facts hse heb hsc hsx (Kdown_sound _ z hd) hx
  have := hupr hup _ hmem
  simp at this


theorem routerSafe_parts (i : Fin N.size) :
    N.routers[i].index = i.val ∧ (∃ bp, N.routers[i].bgp = some bp ∧ bp.aggregates = #[]) ∧
    N.routers[i].announcements = #[] ∧ N.routers[i].conditionalStatics = #[] ∧
    N.routers[i].vrf.generatedRoutes = #[] ∧ N.routers[i].ospf = none ∧ N.routers[i].isis = none ∧
    N.routers[i].config.exportBgpFromBgpRib = true ∧
    (∀ b ∈ N.routers[i].base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true) ∧
    (tierOf i = 2 ∨ N.routers[i].externalPeers = #[]) ∧
    (∀ e ∈ N.routers[i].externalPeers, ∃ sw, impRM N.routers[i].config e.2 = some sw ∧
      ∀ x ∈ absRM (K0 N.routers[i].config) 12 sw, x.1 = true → litsOK x.2 = true ∧ addsC externalTag x.2 = true) := by
  have h := routerSafe_of i
  have e : N.routers[i.val]! = N.routers[i] := by simp
  simp only [routerSafe, e, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Array.all_eq_true',
    Array.isEmpty_iff, Option.isSome_iff_exists, Option.isNone_iff_eq_none, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, _⟩, h12⟩, h13⟩ := h
  refine ⟨h1, ?_, h3, h5, h6, h7, h8, h9, h10, h12, ?_⟩
  · obtain ⟨bp, hbp⟩ := h2
    refine ⟨bp, hbp, ?_⟩
    rw [hbp] at h4; simpa using h4
  · intro e he
    have := h13 e he
    split at this
    · rename_i sw hsw
      refine ⟨sw, hsw, ?_⟩
      intro x hx hx1
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at this
      rcases this x hx with h | h
      · simp [hx1] at h
      · exact h
    · simp at this


theorem communitiesOf_eq (r : Route) : communitiesOf r = r.communities := rfl

/-- A route learned from the WAN is good. -/
theorem wan_transfer {p : Prefix} {t : Nat} {i : Fin N.size} {e : Ip × Bgp.Session}
    (he : e ∈ N.routers[i].externalPeers) {a : Ip × Route} (hn : a.2.network = p) (hio : InOrder t a.2)
    (hgen : a.2.generated = false) {y : Route}
    (hy : Bgp.importRoute N.routers[i].config e.2 a.2 = .ok (some y)) : GoodR p t 2 y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hext⟩ := routerSafe_parts i
  obtain ⟨sw, hsw, hleaves⟩ := hext e he
  obtain ⟨sets, hmem, hpath, _, hnet, hgen', hbs, hcomm, _⟩ := import_facts hsw (K0_sound _ a.2) hy
  obtain ⟨hlo, hadd⟩ := hleaves _ hmem rfl
  simp only at hlo hadd
  have hl := litsOK_iff hlo
  obtain ⟨hsc, hext'⟩ := addsC_iff hadd
  obtain ⟨hcls, ⟨asns, hap, hasns⟩, hd, hx, hne, hna⟩ := hio
  rw [communitiesOf_eq] at hd hx hne hna
  have hnot : ∀ c, c ∉ a.2.communities.toArray → (∀ d ∈ sets.flatMap scLits, d ≠ c) → c ∉ y.communities.toArray := by
    intro c h1 h2 h3
    rcases (hcomm c).mp h3 with h | ⟨_, h⟩
    · exact h1 h
    · exact h2 c h rfl
  refine ⟨by rw [hnet, hn], hbs, by rw [hgen', hgen], ?_, ?_, ?_, by simp, [], asns, ?_, rfl, by simp, hasns, ?_⟩
  · exact contains_iff.mpr ((hcomm _).mpr (Or.inr ⟨hsc, hext'⟩))
  · exact contains_false.mpr (hnot _ (contains_false.mp hne) (fun d hd => (hl d hd).1))
  · exact contains_false.mpr (hnot _ (contains_false.mp hna) (fun d hd => (hl d hd).2))
  · rw [hpath, hap]; simp
  · intro v h1 h8
    have := hcls v h1 h8
    unfold InClass at this
    rw [hap] at this
    exact this


open LeanBatfish.Reasoning in
/-- Every route for `p` the router holds is good. -/
def Inv (p : Prefix) (t : Nat) (i : Fin N.size) (x : RouterState) : Prop :=
  ∀ r, (r ∈ x.main ∨ r ∈ x.bgp ∨ r ∈ x.bgpBest) → r.network = p → GoodR p t (tierOf i) r

theorem states_eq (Y : N.system.States) (k : Nat) (hk : k < N.size) : N.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]; rfl

theorem isBgp_of_good {p t tier r} (h : GoodR p t tier r) : r.isBgpRoute = true := by
  obtain ⟨_, hb, hg, _⟩ := h
  simp [Route.isBgpRoute, hb, hg]

theorem extern_ne {p : Prefix} (hp : External p) {n : Prefix} (h : ∃ q ∈ fabricBlocks, q.containsPrefix n = true) :
    n ≠ p := by
  intro e; subst e
  obtain ⟨q, hq, hc⟩ := h
  rw [hp q hq] at hc; cases hc

open LeanBatfish.Reasoning in
/-- **The candidates for `p` are good.** -/
theorem cands_good {p : Prefix} {t : Nat} (i : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Announced N p t i x) (hY : ∀ k, Inv p t k (Y k)) {bp : BgpProcess} (hbp : N.routers[i].bgp = some bp)
    {cands : Array Route}
    (h : N.routers[i].bgpCandidates N.routers bp (N.states Y) (Y i) (Rib.ofRoutes (Y i).main) x = .ok cands) :
    ∀ y ∈ cands, y.network = p → GoodR p t (tierOf i) y := by
  obtain ⟨_, ⟨bp', hbp', hagg⟩, hann, _, _, _, _, _, _, htier, _⟩ := routerSafe_parts i
  intro y hy hyp
  rcases bgpCandidates_from h hy with ⟨pol, mech, z, hz, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, z, hz, himp⟩ |
      ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hyy⟩
  · -- redistribution of a BGP route gives nothing
    have hzn : z.network = p := by rw [← redistribute_network hred]; exact hyp
    have hg := hY i z (Or.inl hz) hzn
    rw [redistribute_bgpRoute (isBgp_of_good hg)] at hred
    cases hred
  · rw [hann] at ha; simp at ha
  · -- received from a neighbor
    have hls := linkSafe_of hl
    obtain ⟨hlt, _, _, _, _, hadd, hgen, _, _, hud, _⟩ := linkSafe_parts hls
    have hlt' : l.sender < N.size := by rw [N_size]; exact hlt
    have hk' : k = N.routers[l.sender]! := by
      have : N.routers[l.sender]? = some N.routers[l.sender] := by simp [hlt']
      rw [this] at hk; cases hk; simp [hlt']
    subst hk'
    have hzn : z.network = p := by rw [← (importRoute_network himp).1]; exact hyp
    rw [states_eq Y _ hlt'] at hxs
    obtain ⟨w, hwU, hwb, hexp⟩ := exports_inBlock (block := fun n => n == p)
      (U := (Y ⟨l.sender, hlt'⟩).bgpBest ++ (Y ⟨l.sender, hlt'⟩).main) hxs
      (fun r hr _ => Array.mem_append_left _ hr) (fun r hr _ => Array.mem_append_right _ hr) hadd
      (by rw [hgen]; simp) hz (by simp [hzn])
    have hwn : w.network = p := by simpa using hwb
    have hwg : GoodR p t (tierOf l.sender) w := by
      have := hY ⟨l.sender, hlt'⟩ w (by
        rcases Array.mem_append.mp hwU with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h) hwn
      simpa using this
    rcases hexp with hexp | ⟨hnb, _⟩
    · rcases hud with hup | hdn
      · exact (up_reject hls hup hwg hexp).elim
      · have := down_transfer hls hdn hwg hexp (by simpa using himp)
        simpa using this
    · rw [isBgp_of_good hwg] at hnb; cases hnb
  · -- from the WAN
    have hpe : e ∈ N.routers[i].externalPeers := Array.mem_of_find?_eq_some he
    have hcore : tierOf i = 2 := by
      rcases htier with h | h
      · exact h
      · rw [h] at hpe; simp at hpe
    have hn : a.2.network = p := by rw [← (importRoute_network himp).1]; exact hyp
    obtain ⟨hann1, hann2, _⟩ := hx
    have hio := hann2 a ha hn
    obtain ⟨nw, ap, cs, med, org, hae⟩ := hann1 a ha
    have hg : a.2.generated = false := by rw [hae]; rfl
    rw [hcore]
    exact wan_transfer hpe hn hio hg himp
  · obtain ⟨ag, hag, _⟩ := aggregateRoutes_network hys y hyy
    rw [hbp'] at hbp; cases hbp; rw [hagg] at hag; simp at hag


theorem update_eq (i : Fin N.size) (Y : N.system.States) (x : Input) :
    N.system.update i Y x = N.routers[i].update N.routers (N.states Y) x := rfl

open LeanBatfish.Reasoning in
/-- **An update keeps the routes for `p` good.** -/
theorem step_safe {p : Prefix} {t : Nat} (hp : External p) (i : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Announced N p t i x) (hY : ∀ k, Inv p t k (Y k)) : Inv p t i (N.system.update i Y x) := by
  obtain ⟨hidx, ⟨bp, hbp, _⟩, _, hcs, hgr, hospf, hisis, _, hbase, _, _⟩ := routerSafe_parts i
  have hold : N.states Y N.routers[i].index = Y i := by rw [hidx, states_eq Y i i.isLt]
  rw [update_eq]
  unfold Router.update
  split
  · rename_i st hst
    obtain ⟨ospfRes, isisRes, stat, gens, hos, his, hbg, hstat, hgens, _, _, hmain⟩ := step_parts hst
    rw [hold] at hos his hbg hstat hgens
    obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbg
    have hgood := cands_good i Y x hx hY hbp hc
    have hbgp : ∀ r, (r ∈ st.bgp ∨ r ∈ st.bgpBest) → r ∈ cands := by
      intro r hr
      have e1 : st.bgp = (selectBgp (Bgp.ribSettings bp) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).1 := by
        rw [← hsel]
      have e2 : st.bgpBest = (selectBgp (Bgp.ribSettings bp) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
        rw [← hsel]
      rw [e1, e2] at hr
      exact mem_selectBgp hr
    have hstat' : stat = #[] := by
      unfold Router.activeStatics at hstat
      rw [hcs] at hstat
      simp [Router.collect, pure, Except.pure] at hstat
      exact hstat
    have hgens' : gens = #[] := by
      unfold Router.generated at hgens
      have hgr' : N.routers[i.val].vrf.generatedRoutes = #[] := hgr
      simp [hgr', pure, Except.pure] at hgens
      exact hgens
    have hos' : ospfRes.2.2.2.2 = #[] := by
      unfold Router.ospfStep at hos
      have hospf' : N.routers[i.val].ospf = none := hospf
      simp [hospf', pure, Except.pure] at hos
      rw [← hos]
    have his' : isisRes.2.2 = #[] := by
      unfold Router.isisStep at his
      have hisis' : N.routers[i.val].isis = none := hisis
      simp [hisis', pure, Except.pure] at his
      rw [← his]
    intro r hr hrn
    rcases hr with hm | hb | hbb
    · rw [hmain, hstat', hgens', hos', his', hbp] at hm
      have hm := mem_mainRib hm
      simp only [Array.append_empty, Array.mem_append] at hm
      rcases hm with hm | hm
      · exact absurd hrn (extern_ne hp (hbase r hm))
      · have hm := (Array.mem_filter.mp hm).1
        rcases mem_exposed hm with h | h
        · exact hgood r (hbgp r (Or.inl h)) hrn
        · exact hgood r (hbgp r (Or.inr h)) hrn
    · exact hgood r (hbgp r (Or.inl hb)) hrn
    · exact hgood r (hbgp r (Or.inr hbb)) hrn
  · rw [hold]; exact hY i

end FT
