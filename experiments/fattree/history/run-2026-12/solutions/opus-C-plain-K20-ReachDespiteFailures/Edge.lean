import experiments.fattree.runs.trial.Roots

/-!
# The CB-edges: along a shortest-path link, the receiver selects a shortest path
-/

namespace FatTree.Plain.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree Std.WP

attribute [local irreducible] FatTree.Plain.K20.network

/-- A shortest path beats any other route of the interface. -/
theorem dominates (d : Nat) : Dominates (IfaceD d) (SelD d) := by
  dominates_vc [IfaceD, SelD]

theorem local_false {d : Nat} {c : Route} (h : IfaceD d c) :
    (c.bgp.getD {}).isTrackableLocal = false := by
  obtain ⟨a, hb, -, -, -, hm, -⟩ := h
  simp [hb, hm, BgpAttrs.isTrackableLocal]

theorem selD_ifaceD {d : Nat} {r : Route} (h : SelD d r) : IfaceD d r := by
  obtain ⟨a, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨a, hb, h1, h2, h3, h4, h5, h6, by omega, h8, fun _ => h9, h10, h11⟩

theorem routerOk (v : Fin network.size) :
    RouterOk network.routers (fun c => Policy.defaultNames c) (R v) := by
  have hc := step_check
  simp only [Network.stepCheck, Array.all_eq_true'] at hc
  exact routerOk_of (hc _ (Array.getElem_mem _))

/-- A router sends, over a session without add-path, the export of each best path it keeps:
active in its main RIB, or originated when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self))
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · rcases hkeep with hact | ⟨hexp, hrf⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · have : (r.bgp.map (·.receivedFrom) == some ReceivedFrom.self) = true := by
          rw [hrf]; rfl
        simp [hexp, this, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The precondition of the selected routes of a sender. -/
def SelU (du : Nat) (x : Route) : Prop := if du = 0 then Iface0 x else SelD du x

theorem pre_of_selU {du : Nat} {x : Route} (h : SelU du x) (hb : x.bgp ≠ none) :
    if du = 0 then Orig x else SelD du x := by
  unfold SelU at h
  split
  · rename_i h0; rw [if_pos h0] at h
    rcases h with ⟨hb', -⟩ | h
    · exact absurd hb' hb
    · exact h
  · rename_i h0; rw [if_neg h0] at h; exact h


theorem sender_lt {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks) :
    l.sender < network.size := (lf v hl).lt

theorem routers_sender {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks) :
    network.routers[l.sender]? = some (R ⟨l.sender, sender_lt hl⟩) :=
  Array.getElem?_eq_getElem (sender_lt hl)

/-- Along a shortest-path link from a router that selects a shortest path, the receiver has a
shortest path among its candidates. -/
theorem deliver (v : Fin network.size) {l : BgpLink} (hl : l ∈ (R v).bgpLinks)
    (hd : dist v.val = dist l.sender + 1) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) (hu : QSel ⟨l.sender, sender_lt hl⟩ (Y ⟨l.sender, sender_lt hl⟩))
    (hb : QBase v (Y v)) {p : BgpProcess} {cands : Array Route} (hp : (R v).bgp = some p)
    (hc : (R v).bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands) :
    ∃ s ∈ cands, s.network = dst ∧ SelD (dist v.val) s := by
  have F := rf v
  have L := lf v hl
  have hvo : v.val ≠ o := fun h => by have := F.dist0.mpr h; omega
  have hk := routers_sender hl
  have hst : network.states Y l.sender = Y ⟨l.sender, sender_lt hl⟩ := states_lt Y _
  generalize hu' : (⟨l.sender, sender_lt hl⟩ : Fin network.size) = u at hu hk hst
  have hus : u.val = l.sender := by rw [← hu']
  have Fu := rf u
  obtain ⟨pu, hpu, -, -⟩ := Fu.bgp
  -- The route the sender selects, which it sends.
  obtain ⟨r, hr, hrn, hpre, hkeep⟩ : ∃ r ∈ (Y u).bgpBest, r.network = dst ∧
      (if dist l.sender = 0 then Orig r else SelD (dist l.sender) r) ∧
      ((Rib.ofRoutes (Y u).main).isActive r = true ∨
        ((R u).config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self)) := by
    unfold QSel at hu
    split at hu
    · rename_i huo
      obtain ⟨r, hr, hrn, horig⟩ := hu
      have h0 : dist l.sender = 0 := hus ▸ Fu.dist0.mpr huo
      refine ⟨r, hr, hrn, by rw [if_pos h0]; exact horig, Or.inr ⟨Fu.exportRib, ?_⟩⟩
      obtain ⟨a, ha, hrf, -⟩ := horig
      simp [ha, hrf]
    · rename_i huo
      obtain ⟨⟨r, hr, hrn, hact⟩, hall⟩ := hu
      have h0 : dist l.sender ≠ 0 := fun h => huo (Fu.dist0.mp (hus ▸ h))
      refine ⟨r, hr, hrn, ?_, Or.inl hact⟩
      rw [if_neg h0]
      exact hus ▸ hall r (Array.mem_append_right _ hr) hrn
  -- What it sends over the link.
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  rw [hst] at hxs
  obtain ⟨k, hk', hexp⟩ := (routerOk v).bgpLinks l hl
  rw [hk] at hk'; cases hk'
  obtain ⟨o1, ho1⟩ := exportRoute_ok hexp.policies hexp.exportDefined r
  have hrb : r.bgp ≠ none := by
    intro hn
    split at hpre
    · obtain ⟨a, ha, -⟩ := hpre; rw [ha] at hn; cases hn
    · obtain ⟨a, ha, -⟩ := hpre; rw [ha] at hn; cases hn
  have hdel := vc2 hl hd r hrn hpre
  have hcu : (R u).config = configAt snapshot l.sender := by rw [cfg_eq u, hus]
  rw [← hcu, ← cfg_eq v] at hdel
  cases o1 with
  | none =>
    have ht : transfer (R u).config (R v).config l.session r = .ok none := by
      unfold transfer; rw [ho1]; rfl
    obtain ⟨z, hz, -⟩ := of_triple hdel ht
    cases hz
  | some e =>
    obtain ⟨o2, ho2⟩ := importRoute_ok (s := l.session) (routerOk v).policies
      (exportRoute_nextHop ho1)
    have ht : transfer (R u).config (R v).config l.session r = .ok o2 := by
      unfold transfer; rw [ho1]; simp only [bind, Except.bind]; exact ho2
    obtain ⟨z, rfl, hzS, hznh⟩ := of_triple hdel ht
    -- Where it comes from.
    have hrf := vc0 hl r hrn (by
      split
      · rename_i h0; rw [if_pos h0] at hpre; exact hpre
      · rename_i h0; rw [if_neg h0] at hpre; exact selD_ifaceD hpre)
    rw [← hcu, ← cfg_eq v] at hrf
    have hzrf := of_triple hrf ht z rfl
    rw [if_neg (by omega)] at hzrf
    have he : e ∈ xs := exports_mem' hxs hpu L.addp hr hkeep ho1
    have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
      simp [resolvedIn, hznh, hb.1 l hl]
    obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (hst ▸ hxs) e he z ho2 hres
    have hzn : z.network = dst := by
      rw [(LeanBatfish.Reasoning.importRoute_network ho2).1,
        (LeanBatfish.Reasoning.exportRoute_network ho1).1, hrn]
    have hyn : y.network = dst := by
      have := congrArg Prod.fst hyk
      simp only [sourceKey] at this
      rw [this, hzn]
    have hyrf : y.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp) := by
      have := congrArg (fun k => k.2.1) hyk
      simp only [sourceKey] at this
      rw [this, hzrf.2]
    -- Every candidate received from the sender is a shortest path.
    have hfit : Every (FitsP block (fun y => y.bgp.map (·.receivedFrom) =
        some (.ip l.session.remoteIp) → SelD (dist v.val) y)) cands :=
      bgpCandidates_fits (Pold := P v.val)
        (Pk := fun w x => (w = l.sender → SelU (dist l.sender) x) ∧ P w x)
        (M := fun _ _ => False) hc (by rw [F.ann]; simp)
        (by obtain ⟨p', hp', hagg, -⟩ := F.bgp; rw [hp] at hp'; cases hp'; rw [hagg]; simp)
        (fun name mech hnm pol hpol x hx hin y hy hyin => by
          unfold P Iface at hx
          rw [if_neg (by omega)] at hx
          rw [redistribute_bgp (ifaceD_isBgp hx)] at hy
          cases hy)
        (by intro ip s hs; rw [F.ext] at hs; simp at hs) (fun l hl k hk => (lf v hl).addp)
        (fun l hl k hk => by rw [(lf v hl).gen]; simp)
        (fun l' hl' k' hk' x hx hin => by
          rw [sender_eq hl' hk']
          by_cases hs : l'.sender = l.sender
          · have hd' : dist v.val = dist l'.sender + 1 := by rw [hs]; exact hd
            have hxs := hx.1 hs
            rw [← hs] at hxs
            have hxn := dst_of_inBlock hin
            rw [cfg_eq v]
            refine sendFitsP_of_main (cfg_eq ⟨l'.sender, (lf v hl').lt⟩) ?_ ?_
            · by_cases hb : x.bgp = none
              · exact triple_bgp_none hb
              · exact triple_mono (vc1 hl' hd' x hxn (pre_of_selU hxs hb)) fun o h z hz _ => h z hz
            · intro hnb
              unfold SelU at hxs
              split at hxs
              · rename_i h0
                have hg : x.generated = false := by
                  rcases hxs with ⟨-, hg⟩ | ⟨a, -, -, -, -, hg, -⟩ <;> exact hg
                exact ⟨hg, triple_mono (vc4 hl' hd' h0 x hxn hg) fun o h z hz _ => h z hz⟩
              · rw [ifaceD_isBgp (selD_ifaceD hxs)] at hnb; cases hnb
          · refine send_fits_q v hl' _ (fun z h hz => ?_) x hx.2 hin
            rw [if_neg (by omega)] at h
            rw [h.2] at hz
            simp only [Option.some.injEq, ReceivedFrom.ip.injEq] at hz
            exact absurd ((lf v hl').uniq l hl hz) hs)
        (Every.ofKeepsP (hY v)).1 (by simp)
        (fun l' _ x hx hin => by
          refine ⟨fun hs => ?_, (Every.ofKeepsP (states_inv hY l'.sender)).1 x hx hin⟩
          rw [hs, hst] at hx
          unfold SelU
          split
          · rename_i h0
            have huo : u.val = o := Fu.dist0.mp (hus ▸ h0)
            have := (Every.ofKeepsP (hY u)).1 x hx hin
            unfold P Iface at this
            rw [if_pos (hus ▸ h0)] at this
            exact this
          · rename_i h0
            unfold QSel at hu
            rw [if_neg (fun h => h0 (hus ▸ Fu.dist0.mpr h))] at hu
            exact hus ▸ hu.2 x (Array.mem_append_left _ hx) (dst_of_inBlock hin))
        (fun l' _ x hx hin => by
          refine ⟨fun hs => ?_, (Every.ofKeepsP (states_inv hY l'.sender)).2.2.1 x hx hin⟩
          rw [hs, hst] at hx
          unfold SelU
          split
          · rename_i h0
            have := (Every.ofKeepsP (hY u)).2.2.1 x hx hin
            unfold P Iface at this
            rw [if_pos (hus ▸ h0)] at this
            exact this
          · rename_i h0
            unfold QSel at hu
            rw [if_neg (fun h => h0 (hus ▸ Fu.dist0.mpr h))] at hu
            exact hus ▸ hu.2 x (Array.mem_append_right _ hx) (dst_of_inBlock hin))
    exact ⟨y, hy, hyn, hfit y hy (by simp [InBlock, block, hyn]) hyrf⟩


/-- **CB-edge**: along a shortest-path link, once the sender selects a shortest path and the
receiver's main RIB resolves its neighbors, the receiver selects a shortest path. -/
theorem sel_edge (v : Fin network.size) {l : BgpLink} (hl : l ∈ (R v).bgpLinks)
    (hd : dist v.val = dist l.sender + 1) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) (hu : QSel ⟨l.sender, sender_lt hl⟩ (Y ⟨l.sender, sender_lt hl⟩))
    (hb : QBase v (Y v)) : QSel v (network.system.update v Y #[]) := by
  have F := rf v
  have hvo : v.val ≠ o := fun h => by have := F.dist0.mpr h; omega
  have hd0 : dist v.val ≠ 0 := by omega
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  obtain ⟨p, cands, hp, -, hc, hsel, hmain⟩ := step_facts v Y hst
  obtain ⟨s, hs, hsn, hsS⟩ := deliver v hl hd Y hY hu hb hp hc
  have hC : ∀ c ∈ cands, c.network = dst → IfaceD (dist v.val) c := by
    intro c hc' hcn
    have h := bgpCandidates_blockP hp hc (bgpBlock v) (by rw [F.index]; exact hY v) (by simp)
      (fun l _ => states_inv hY l.sender) c hc' (by simp [InBlock, block, hcn])
    rw [F.index] at h
    unfold P Iface at h
    rw [if_neg hd0] at h
    exact h
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).2 := by rw [← hsel]
  have hS : ∀ x ∈ st.bgpBest, x.network = dst → SelD (dist v.val) x := by
    rw [hbest]
    exact selectBgp_dominant_of hC (fun c hc => local_false hc) ⟨s, hs, hsn, hsS⟩ (dominates _)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hs
  rw [← hbest, hsn] at *
  have hbS := hS b hb hbn
  have hbnr : b.nonRouting = false := by obtain ⟨a, -, -, -, -, -, -, h, -⟩ := hbS; exact h
  -- The main RIB holds only best paths for the destination.
  have hmainDst : ∀ y ∈ st.main, y.network = dst → y ∈ st.bgpBest := by
    intro y hy hyn
    rw [hmain] at hy
    rcases Array.mem_append.mp (mem_mainRib hy) with hy | hy
    · exact absurd (F.baseDst y hy hyn).1 hvo
    · exact (Array.mem_filter.mp hy).1
  unfold QSel
  rw [if_neg hvo]
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := (R v).base ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  refine ⟨⟨y, ?_, hyn, ?_⟩, fun r hr hrn => ?_⟩
  · exact hmainDst y (hmain ▸ hy) hyn
  · rw [hmain]; exact isActive_mainRib hy
  · rcases Array.mem_append.mp hr with hr | hr
    · exact hS r (hmainDst r hr hrn) hrn
    · exact hS r hr hrn

end FatTree.Plain.K20.Trial
