import experiments.fattree.runs.trial.Best

/-!
# The CB-edges: a shortest route moves one link

Over a link from `u` to `v` along which shortest routes move (`Label.up`): once `u` holds a
shortest route for the destination as its best path (`Qbest`), and `v` resolves its neighbors'
addresses (`Qconn`), an update of `v` gives it a shortest route as its best path. The route `u`
sends arrives (`short_vc`, by the solver), is a candidate, and dominates every other candidate
(`dom`, by the solver), since every candidate is in `v`'s interface (`keep_vc`, `main_vc`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory

theorem ifaceFrom_ne {ρ : Role} (hρ : ρ ≠ .e00) {ip : Ip} {z : Route} (h : IfaceFrom ρ ip z) :
    ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip ∧ Learned ρ z a := by
  cases ρ
  · exact absurd rfl hρ
  all_goals exact h

theorem trackable_ne {ρ : Role} (hρ : ρ ≠ .e00) {c : Route} (h : IfaceB ρ c) :
    (c.bgp.getD {}).isTrackableLocal = false := by
  have h' : ∃ a, c.bgp = some a ∧ Learned ρ c a := by
    cases ρ
    · exact absurd rfl hρ
    all_goals exact h
  obtain ⟨a, ha, hl⟩ := h'
  simp [ha, BgpAttrs.isTrackableLocal, hl.2.2.2.2.2.1]

theorem up_ne {ρ σ : Role} (h : (Label.mk ρ σ).up = true) : σ ≠ .e00 := by
  intro hσ; subst hσ; cases ρ <;> simp [Label.up] at h

/-- The routes of a router's tables for the destination that a link from it carries have
BGP attributes, when the link exports them. -/
theorem bgp_of_export {c : Configuration} {s : Bgp.Session} {y e : Route}
    (he : Bgp.exportRoute c s y = .ok (some e)) : ∃ a, y.bgp = some a := by
  cases hb : y.bgp with
  | some a => exact ⟨a, rfl⟩
  | none =>
    simp [Bgp.exportRoute, Bgp.preExport, hb, pure, Except.pure] at he

section
variable (N : Network) (hN : N = network)
include hN

/-- What `u` holds as a shortest best path, and that it sends it. -/
theorem source_route (u v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (Y : Fin N.size → RouterState) (hY : ∀ w : Fin N.size, Inv w (Y w))
    (hQu : Qbest (roleOf u) (Y u)) {xs : Array Route}
    (hxs : N.routers[u].exports (Y u) l.session.reverse = .ok xs) :
    ∃ r0 ∈ (Y u).bgpBest, r0.network = FatTree.dst ∧ IfaceB (roleOf u) r0 ∧
      (∃ a, r0.bgp = some a ∧ a.asPath.length = (roleOf u).d) ∧
      ∀ e, Bgp.exportRoute N.routers[u].config l.session.reverse r0 = .ok (some e) → e ∈ xs := by
  have hap := ((rc N hN v).links l hl).2.1
  obtain ⟨pu, hpu, -, -⟩ := (rc N hN u).bgp
  by_cases hue : roleOf u = .e00
  · rw [hue] at hQu ⊢
    obtain ⟨r0, hr0, hn, hB⟩ := hQu
    obtain ⟨a, ha, -, -, -, hlen, -, hself, -⟩ := id hB
    refine ⟨r0, hr0, hn, hB, ⟨a, ha, hlen⟩, fun e he => ?_⟩
    exact exports_mem_self hxs hpu hap hr0 (rc N hN u).exportRib (by simp [ha, hself]) he
  · rw [qbest_ne hue] at hQu
    obtain ⟨⟨r0, hr0, hn, hact⟩, hall⟩ := hQu
    have hB : IfaceB (roleOf u) r0 :=
      iface_ne hue ((Every.ofKeepsP (hY u).1).2.2.1 r0 hr0 (by simp [InBlock, block, hn]))
    obtain ⟨a, ha, -⟩ : ∃ a, r0.bgp = some a ∧ True := by
      cases hB' : r0.bgp with
      | some a => exact ⟨a, rfl, trivial⟩
      | none => exact absurd (ifaceB_bgp hB) (by simp [Route.isBgpRoute, hB'])
    exact ⟨r0, hr0, hn, hB, ⟨a, ha, hall r0 (Or.inr hr0) hn a ha⟩,
      fun e he => exports_mem hxs hpu hap hr0 hact he⟩

/-- The candidates of `v` for the destination are in its interface, and those heard from `u`
(address `ip`) have shortest paths, once `u`'s routes for the destination do. -/
theorem cands_edge (u v : Fin N.size) (hρv : roleOf v ≠ .e00) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hsu : l.sender = u.val)
    (hup : (Label.mk (roleOf u) (roleOf v)).up = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : x = #[])
    (hY : ∀ w : Fin N.size, Inv w (Y w))
    (hshort : ∀ y, (y ∈ (Y u).main ∨ y ∈ (Y u).bgpBest) → y.network = FatTree.dst →
      ∀ a, y.bgp = some a → a.asPath.length = (roleOf u).d)
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
      .ok cands) :
    Every (FitsP block (fun c => IfaceB (roleOf v) c ∧ ∀ a, c.bgp = some a →
      a.receivedFrom = .ip l.session.remoteIp → a.asPath.length = (roleOf v).d)) cands := by
  have hrc := rc N hN v
  have hS := inv_states N hN Y hY
  obtain ⟨p', hp', hagg, -⟩ := hrc.bgp
  rw [hp] at hp'; cases hp'
  refine bgpCandidates_fits (Pold := P v)
    (Pk := fun w y => P w y ∧ (w = u.val → ∀ a, y.bgp = some a → a.asPath.length = (roleOf u).d))
    (M := fun _ _ => False) hc hrc.ann hagg ?_ ?_ ?_ ?_ ?_ (Every.ofKeepsP (hY v).1).1 ?_ ?_ ?_
  · intro name mech hnm pol hpol y hy hb y' hy'
    rw [redistribute_bgpRoute (ifaceB_bgp (iface_ne hρv hy))] at hy'; cases hy'
  · intro ip s hs; rw [hrc.ext] at hs; simp at hs
  · intro l' hl' _ _; exact (hrc.links l' hl').2.1
  · intro l' hl' _ _; exact (hrc.links l' hl').2.2.1
  · intro l' hl' k hk y hy hb
    have hs := send_fits N hN v hl' hk hy.1 hb
    by_cases hip : l'.session.remoteIp = l.session.remoteIp
    · have hsender : l'.sender = l.sender := (hrc.links l' hl').2.2.2.2 l hl hip
      have hyu : ∀ a, y.bgp = some a → a.asPath.length = (roleOf u).d := hy.2 (hsender.trans hsu)
      have hspec := mem_allLinks N hN v hl'
      have hlab : roleOf l'.sender = roleOf u := by rw [hsender, hsu]
      have hkc : k.config = configAt snapshot l'.sender := by
        rw [sender_router N hN hl' hk, config_eq N hN]
      have hnet : ∀ q, some FatTree.dst = some q → y.network = q := by
        intro q hq; cases hq; exact inBlock_dst hb
      refine ⟨fun e he z hz hzb => ⟨iface_ne hρv (ifaceFrom_iface (hs.1 e he z hz hzb)), ?_⟩,
        fun hnb e he z hz hzb => ⟨iface_ne hρv (ifaceFrom_iface (hs.2 hnb e he z hz hzb)), ?_⟩⟩
      · -- A BGP route of `u`: the solver's `short_vc` gives the length of what arrives.
        obtain ⟨a0, ha0⟩ := bgp_of_export he
        have hB : IfaceB (roleOf l'.sender) y := by
          by_cases hue : roleOf l'.sender = .e00
          · have hy' : Iface .e00 y := hue ▸ hy.1
            rcases hy' with ⟨hbn, -, -⟩ | hB'
            · rw [ha0] at hbn; cases hbn
            · exact hue ▸ hB'
          · exact iface_ne hue hy.1
        have hspec' : ({ sender := l'.sender, receiver := v, session := l'.session, label := ⟨roleOf l'.sender, roleOf v⟩ } : LinkSpec Label) ∈ shortTable.links := by
          rw [shortTable_links]
          exact List.mem_filter.mpr ⟨hspec, by rw [hlab]; exact hup⟩
        have ht := short_vc ⟨l'.sender, v, l'.session, false, ⟨roleOf l'.sender, roleOf v⟩⟩ hspec'
          y hnet ⟨hB, a0, ha0, by rw [hlab]; exact hyu a0 ha0⟩
        obtain ⟨o, ho, z', rfl, -, -, a', ha', -, hlen'⟩ := of_triple_ok ht
        rw [hkc] at he
        rw [config_eq N hN v] at hz
        have := transfer_of_ok he hz
        change LeanBatfish.Smt.transfer (configAt snapshot l'.sender) (configAt snapshot v) l'.session y = _ at ho
        rw [this] at ho
        cases ho
        intro a ha _
        rw [ha] at ha'; cases ha'
        exact hlen'
      · -- `edge0_0`'s connected route, exported directly: the solver's `main_vc`.
        have hue : roleOf l'.sender = .e00 := by
          by_cases hue : roleOf l'.sender = .e00
          · exact hue
          · exact absurd (ifaceB_bgp (iface_ne hue hy.1)) (by rw [hnb]; simp)
        have hy' : Iface .e00 y := hue ▸ hy.1
        rcases hy' with ⟨hbn, hcon, hgen⟩ | hB'
        · have hspec' : ({ sender := l'.sender, receiver := v, session := l'.session, main := true, label := ⟨roleOf l'.sender, roleOf v⟩ } : LinkSpec Label) ∈ mainTable.links := by
            rw [mainTable_links]
            exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hspec, by rw [hue]; rfl⟩, rfl⟩
          have ht := main_vc ⟨l'.sender, v, l'.session, true, ⟨roleOf l'.sender, roleOf v⟩⟩ hspec'
            y hnet ⟨hbn, hcon, hgen⟩
          rw [hkc, exportMainRibRoute_not_generated hgen] at he
          rw [config_eq N hN v] at hz
          have hm := transferMain_of_ok he hz
          have := of_triple ht hm z rfl
          obtain ⟨-, a', ha', hlen'⟩ := this
          intro a ha _
          rw [ha] at ha'; cases ha'
          exact hlen'
        · exact absurd (ifaceB_bgp hB') (by rw [hnb]; simp)
    · refine hs.mono fun z hz => ⟨iface_ne hρv (ifaceFrom_iface hz), fun a ha hrf => ?_⟩
      obtain ⟨a', ha', hrf', -⟩ := ifaceFrom_ne hρv hz
      rw [ha] at ha'; cases ha'
      have h2 := hrf.symm.trans hrf'
      injection h2 with h3
      exact absurd h3.symm hip
  · intro a ha; rw [hx] at ha; simp at ha
  · intro l' _ y hy hb
    refine ⟨(Every.ofKeepsP (hS l'.sender).1).1 y hy hb, fun hw a ha => ?_⟩
    have hy' : y ∈ (Y u).main := by
      have := states_eq N hN Y u; rw [← hw] at this; rw [this] at hy; exact hy
    exact hshort y (Or.inl hy') (inBlock_dst hb) a ha
  · intro l' _ y hy hb
    refine ⟨(Every.ofKeepsP (hS l'.sender).1).2.2.1 y hy hb, fun hw a ha => ?_⟩
    have hy' : y ∈ (Y u).bgpBest := by
      have := states_eq N hN Y u; rw [← hw] at this; rw [this] at hy; exact hy
    exact hshort y (Or.inr hy') (inBlock_dst hb) a ha

/-- **CB-edge**: over a link from `u` to `v` along which shortest routes move, `v` gets a
shortest best path once `u` has one and `v` resolves its neighbors. -/
theorem edge_best (u v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (hsu : l.sender = u.val) (hup : (Label.mk (roleOf u) (roleOf v)).up = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : x = #[])
    (hY : ∀ w : Fin N.size, Inv w (Y w)) (hQu : Qbest (roleOf u) (Y u))
    (hQv : Qconn N v (Y v)) : Qbest (roleOf v) (N.system.update v Y x) := by
  have hρv : roleOf v ≠ .e00 := up_ne hup
  refine Eq.mpr (qbest_ne hρv) ?_
  obtain ⟨st, hst, heq⟩ := update_eq N hN v Y x hx
  rw [heq]
  obtain ⟨p, hp, cands, hc, hres⟩ := update_parts N hN v Y x hx hst
  have hrc := rc N hN v
  have hS := inv_states N hN Y hY
  -- The route `u` sends.
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hsu]; exact Array.getElem?_eq_getElem u.isLt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxs' := hxs
  rw [hsu, states_eq N hN Y u] at hxs'
  obtain ⟨r0, hr0, hr0n, hr0B, hr0len, hexpo⟩ := source_route N hN u v hl Y hY hQu hxs'
  have hspec := mem_allLinks N hN v hl
  have hlab : roleOf l.sender = roleOf u := by rw [hsu]
  have hspec' : ({ sender := l.sender, receiver := v, session := l.session, label := ⟨roleOf l.sender, roleOf v⟩ } : LinkSpec Label) ∈ shortTable.links := by
    rw [shortTable_links]
    exact List.mem_filter.mpr ⟨hspec, by rw [hlab]; exact hup⟩
  have hnet : ∀ q, some FatTree.dst = some q → r0.network = q := by
    intro q hq; cases hq; exact hr0n
  have ht := short_vc ⟨l.sender, v, l.session, false, ⟨roleOf l.sender, roleOf v⟩⟩ hspec' r0 hnet
    ⟨by rw [hlab]; exact hr0B, by rw [hlab]; exact hr0len⟩
  obtain ⟨e, he, z, hz, hzn, hznh, az, haz, hazr, hazl⟩ := through_of_triple
    (cu := configAt snapshot l.sender) (cv := configAt snapshot v) (s := l.session) (x := r0)
    (Q := fun z => z.network = FatTree.dst ∧ z.nextHop = .ip l.session.remoteIp ∧
      ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip l.session.remoteIp ∧ a.asPath.length = (roleOf v).d) ht
  have hcu : N.routers[u].config = configAt snapshot l.sender := by
    rw [hsu]; exact config_eq N hN u
  have he' : e ∈ xs := hexpo e (by rw [hcu]; exact he)
  have hres' : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn; rw [hznh]; simp [hQv l hl]
  obtain ⟨yc, hyc, hyck⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e he' z
    (by rw [config_eq N hN v]; exact hz) hres'
  -- Every candidate is in the interface; those heard from `u` are shortest.
  have hshort : ∀ y, (y ∈ (Y u).main ∨ y ∈ (Y u).bgpBest) → y.network = FatTree.dst →
      ∀ a, y.bgp = some a → a.asPath.length = (roleOf u).d := by
    by_cases hue : roleOf u = .e00
    · intro y hy hyn a ha
      have hfit : P u y := by
        rcases hy with hy | hy
        · exact (Every.ofKeepsP (hY u).1).1 y hy (by simp [InBlock, block, hyn])
        · exact (Every.ofKeepsP (hY u).1).2.2.1 y hy (by simp [InBlock, block, hyn])
      have hfit' : Iface .e00 y := hue ▸ hfit
      rcases hfit' with ⟨hbn, -, -⟩ | ⟨a', ha', -, -, -, hlen, -⟩
      · rw [ha] at hbn; cases hbn
      · rw [ha] at ha'; cases ha'; rw [hue]; exact hlen
    · rw [qbest_ne hue] at hQu
      exact hQu.2
  have hfit := cands_edge N hN u v hρv hl hsu hup Y x hx hY hshort hp hc
  have hycd : yc.network = FatTree.dst := by
    have := congrArg Prod.fst hyck; simp only [sourceKey] at this; rw [this, hzn]
  have hQyc := hfit yc hyc (by simp [InBlock, block, hycd])
  have hShort : Short (roleOf v) yc := by
    have h2 := congrArg (fun k => k.2.1) hyck
    simp only [sourceKey, haz, Option.map_some] at h2
    cases hyb : yc.bgp with
    | none => rw [hyb] at h2; cases h2
    | some a =>
      rw [hyb] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      exact ⟨a, hyb, hQyc.2 a hyb (h2.trans hazr)⟩
  -- The selection keeps only shortest routes.
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := by rw [← hres]
  have hsel := selectBgp_dominant_of (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (p := FatTree.dst) (C := IfaceB (roleOf v)) (S := Short (roleOf v))
    (fun c hc hn => (hfit c hc (by simp [InBlock, block, hn])).1)
    (fun c hc => trackable_ne hρv hc) ⟨yc, hyc, hycd, hShort⟩ (dom _ hρv)
  rw [← hbest] at hsel
  -- The main RIB holds the best path.
  have hbase : N.routers[v].base.all (outsideB block ·.network) = true := by
    simp only [Array.all_eq_true', outsideB, Bool.not_eq_true']
    intro y hy
    cases h : block y.network
    · rfl
    · exact absurd (hrc.base y hy h).1 hρv
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (blockRouterP N hN v) hbase (hS _).1
    (by intro l hl; rw [hrc.ospfLinks] at hl; simp at hl)
    (by intro l hl; rw [hrc.isisLinks] at hl; simp at hl)
  obtain ⟨p', hp', -, hmp⟩ := hrc.bgp
  rw [hp] at hp'; cases hp'
  rw [hp] at hmain
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  have hmainBest : ∀ y ∈ st.main, y.network = FatTree.dst → y ∈ st.bgpBest := by
    intro y hy hyn
    rw [hmain] at hy
    rcases Array.mem_append.mp (mem_mainRib hy) with hy | hy
    · exact absurd (by simp [InBlock, block, hyn]) (hoth y hy)
    · exact (Array.mem_filter.mp hy).1
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hyc
    rw [← hbest] at hb
    have hbd : b.network = FatTree.dst := hbn.trans hycd
    have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
    have hbB := (hfit b hbc (by simp [InBlock, block, hbd])).1
    have hbnr : b.nonRouting = false := by
      have h' : ∃ a, b.bgp = some a ∧ Learned (roleOf v) b a := by
        revert hbB; generalize roleOf v = ρ at hρv ⊢
        cases ρ
        · exact absurd rfl hρv
        all_goals exact id
      obtain ⟨a, -, hl⟩ := h'
      exact hl.2.2.1
    obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
      (p := FatTree.dst) ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩),
        hbd, hbnr⟩
    rw [← hmain] at hy'
    refine ⟨y', hmainBest y' hy' hy'n, hy'n, ?_⟩
    rw [hmain] at hy' ⊢
    exact isActive_mainRib hy'
  · intro y hy hyn a ha
    have hyb : y ∈ st.bgpBest := by
      rcases hy with hy | hy
      · exact hmainBest y hy hyn
      · exact hy
    obtain ⟨a', ha', hlen⟩ := hsel y hyb hyn
    rw [ha] at ha'; cases ha'; exact hlen

end

end FatTree.Plain.K20.Sol
