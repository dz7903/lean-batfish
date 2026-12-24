import experiments.fattree.runs.trial.Proof

/-!
# The converged predicates and what one update gives them

* `Sel v`: router `v` selects a route for the destination, and every route of its main RIB and
  best paths for it is a shortest one (`Short (dist v)`);
* `Res v`: the addresses router `v` hears its neighbors from resolve in its main RIB;
* `CMain`: the main RIB has `edge0_0`'s connected route for the destination.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Reasoning Std.WP

def Sel (v : Fin network.size) (x : RouterState) : Prop :=
  (∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ r.bgp ≠ none) ∧
    Every (FitsP blk (Short (dist v))) (x.main ++ x.bgpBest)

def Res (v : Fin network.size) (x : RouterState) : Prop :=
  ∀ l ∈ network.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true

def CMain (x : RouterState) : Prop := ∃ c ∈ x.main, c.network = FatTree.dst ∧ Conn c

theorem step_check : network.stepCheck = true := by native_decide

theorem update_eq (v : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st :=
  update_ok network step_check v Y #[] (by simp)

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at hy
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

/-- The main RIB of an update is built from the base routes and others. -/
theorem main_of_step {v : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    ∃ rs, st.main = mainRib rs ∧ ∀ c ∈ network.routers[v].base, c ∈ rs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨_, hmain, fun c hc => ?_⟩
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))

/-! ## CB-roots -/

theorem res_update (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) : Res v (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y
  rw [heq]
  have hinv := inv_step v Y hY hst
  obtain ⟨rs, hmain, hbase⟩ := main_of_step hst
  intro l hl
  obtain ⟨c, hc, hcn, hcnr⟩ := (facts v).res l hl
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c, hbase c hc, rfl, hcnr⟩
  rw [hmain]
  exact resolvable_mainRib hy (hinv.2.tables.1 y (hmain ▸ hy)) (by decide) (hyn.trans hcn)

/-- `edge0_0`. -/
def o : Fin network.size := ⟨12, by rw [hsize]; decide⟩

theorem cmain_update (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) :
    CMain (network.system.update o Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq o Y
  rw [heq]
  have hinv := inv_step o Y hY hst
  obtain ⟨rs, hmain, hbase⟩ := main_of_step hst
  obtain ⟨c, hc, hcn, hcnr⟩ := (facts o).conn rfl
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c, hbase c hc, hcn, hcnr⟩
  have hy' : y ∈ st.main := hmain ▸ hy
  have hi : Iface 0 y := (Every.ofKeepsP hinv.1).1 y hy' (inBlock_iff.mpr hyn)
  refine ⟨y, hy', hyn, ?_⟩
  rcases hi with hi | hi
  · exact hi
  · have := mainRib_nonRouting hy
    rw [hi.2.1] at this; cases this

/-! ## The candidates of an update -/

/-- The candidates of router `v`'s BGP RIB for the destination fit `Q`, when what each neighbor
holds fits `Pk` of it, and what it sends of `Pk` fits `Q` (as triples about the transfers). -/
theorem cands_fit (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    {cands : Array Route}
    (h : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands)
    (Pk : Nat → Route → Prop) (Q : Route → Prop)
    (hQ : ∀ y, v.val = 12 → Own y → Q y)
    (hmain : ∀ l ∈ network.routers[v].bgpLinks,
      Every (FitsP blk (Pk l.sender)) (network.states Y l.sender).main)
    (hbest : ∀ l ∈ network.routers[v].bgpLinks,
      Every (FitsP blk (Pk l.sender)) (network.states Y l.sender).bgpBest)
    (hsend : ∀ l ∈ network.routers[v].bgpLinks, ∀ x, Pk l.sender x → x.network = FatTree.dst →
      Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
        (fun o => ∀ z, o = some z → Q z) (fun _ => True) ∧
      (x.isBgpRoute = false → x.generated = false ∧
        Triple (transferMain (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
          (fun o => ∀ z, o = some z → Q z) (fun _ => True))) :
    Every (FitsP blk Q) cands := by
  have F := facts v
  simp only [Fin.getElem_fin] at *
  obtain ⟨p', hp', _, hagg, _⟩ := F.bgp
  rw [hp] at hp'; cases hp'
  refine bgpCandidates_fits (Pold := Iface (dist v)) (Pk := Pk) (M := fun _ _ => False) h
    (by simp [Array.isEmpty_iff.mp F.ann]) hagg ?_ ?_ ?_ ?_ ?_ ((Every.ofKeepsP (hY v).1).1)
    (by simp) hmain hbest
  · intro name mech hmem pol hpol x hx hin y hy _
    have hp2 : network.routers[v.val].bgp = some p := hp
    exact hQ y (origin_redist v hp2 hmem hpol hx hin hy).1 (origin_redist v hp2 hmem hpol hx hin hy).2
  · intro ip s hs
    simp [Array.isEmpty_iff.mp F.ext] at hs
  · intro l hl k hk
    exact (link_facts hl).2.2.1
  · intro l hl k hk
    exact (link_facts hl).2.2.2.2
  · intro l hl k hk x hx hin
    obtain ⟨ht, hm⟩ := hsend l hl x hx (inBlock_iff.mp hin)
    have hc := cfg_eq v
    simp only [Fin.getElem_fin] at hc
    rw [hc]
    exact sendFitsP_of_main (cu := configAt snapshot l.sender)
      (by rw [sender_router hl hk, cfg_eq]) ht hm

theorem nbr_inv (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    KeepsBlockP blk (Iface (dist l.sender)) (network.states Y l.sender) := by
  have := states_eq Y ⟨l.sender, (link_facts hl).1⟩
  simp only at this
  rw [this]
  exact (hY _).1

theorem conn_ne_bgp {x : Route} (h : Iface 0 x) (hp : x.protocol = .bgp) : Own x := by
  rcases h with h | h
  · rw [h.1] at hp; cases hp
  · exact h

/-- The BGP part of an update: its candidates, and its best paths are their selection. -/
theorem bgp_of_step {v : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) #[] = .ok st)
    {p : BgpProcess} (hp : network.routers[v].bgp = some p) :
    ∃ cands, network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  rw [(facts v).index, states_eq] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨cands, hcands, by rw [← hsel]⟩

theorem sel_o_update (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (hc : CMain (Y o)) : Sel o (network.system.update o Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq o Y
  rw [heq]
  have hinv := inv_step o Y hY hst
  refine ⟨?_, ?_⟩
  · have F := facts o
    obtain ⟨p, hp, _, _, h12p⟩ := F.bgp
    obtain ⟨hrp, _⟩ := h12p rfl
    obtain ⟨cands, hcands, hsel⟩ := bgp_of_step hst hp
    obtain ⟨c, hcm, hcn, hcc⟩ := hc
    have hcfg : network.routers[o].config = configAt snapshot 12 := cfg_eq o
    obtain ⟨pol, hpol⟩ : ∃ pol, (configAt snapshot 12).routingPolicies.find?
        "~BGP_REDISTRIBUTION_POLICY:default~" = some pol := by
      exact Option.isSome_iff_exists.mp (by native_decide)
    have ht := redist_vc p c hcn hcc
    rw [hpol, Option.get!_some] at ht
    obtain ⟨oz, hoz, z, rfl, _⟩ := of_triple_ok ht
    have hzn := redistribute_network hoz
    obtain ⟨y, hy, hyn⟩ := originated_mem hcands (name := p.redistributionPolicy)
      (mech := .redistribute) (pol := pol) (by rw [if_pos F.ebgpRib]; exact List.mem_cons_self)
      (by rw [hrp, hcfg]; simpa using hpol) (x := c) hcm
      (by rw [hcfg]; exact hoz)
    -- The candidates are `edge0_0`'s own routes: what it receives is refused.
    have hfit := cands_fit o Y hY hp hcands (fun w => Iface (dist w))
      (fun z => Iface 0 z ∧ z.protocol = .bgp) (fun y _ hy => ⟨Or.inr hy, hy.1⟩)
      (fun l hl => (Every.ofKeepsP (nbr_inv Y hY hl)).1)
      (fun l hl => (Every.ofKeepsP (nbr_inv Y hY hl)).2.2.1)
      (fun l hl x hx hn => by
        have h12 : l.sender ≠ 12 := by
          have := (link_facts hl).2.1
          intro h; rw [h] at this; exact this rfl
        refine ⟨?_, fun hb => by rw [iface_bgp (dist_pos h12) hx] at hb; cases hb⟩
        have := vc_inv hl hn (pre0_of hx (by
          obtain ⟨D, hD⟩ : ∃ D, dist l.sender = D + 1 := ⟨dist l.sender - 1, by
            have := dist_pos h12; omega⟩
          rw [hD] at hx
          obtain ⟨_, _, a, ha, _⟩ := hx
          rw [ha]; simp))
        exact triple_mono this fun o h z hz => ⟨(h z hz).1, (h z hz).2.1⟩)
    obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hy
    refine ⟨b, hsel ▸ hb, by rw [hbn, hyn, hzn, hcn], ?_⟩
    have hbc := mem_selectBgp (Or.inr hb)
    have hbq := hfit b hbc (inBlock_iff.mpr (by rw [hbn, hyn, hzn, hcn]))
    obtain ⟨_, _, _, a, ha, _⟩ := conn_ne_bgp hbq.1 hbq.2
    rw [ha]; simp
  · intro y hy hin
    have hk := hinv.1.1
    simp only [Every.append] at hk
    simp only [Array.mem_append] at hy
    rcases hy with hy | hy
    · exact short0 (hk.1.1 y hy hin)
    · exact short0 (hk.2 y hy hin)

/-- The routes for the destination of the main RIB of an update are among its best paths. -/
theorem main_sub_best (v : Fin network.size) (hv12 : v.val ≠ 12) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) #[] = .ok st)
    {y : Route} (hy : y ∈ st.main) (hin : InBlock blk y) : y ∈ st.bgpBest := by
  have F := facts v
  obtain ⟨p, hp, hmp, _, _⟩ := F.bgp
  have hbase : network.routers[v].base.all (outsideB blk ·.network) = true := by
    refine Array.all_eq_true'.mpr fun c hc => ?_
    simp only [outsideB, Bool.not_eq_true']
    cases hb : blk c.network
    · rfl
    · exact absurd (F.base c hc hb).1 hv12
  obtain ⟨others, hout, hmain⟩ := step_main_blockP (block := blk) (P := fun i => Iface (dist i))
    (M := fun _ _ _ => False) h (block_router v) hbase
    (by simp only [F.index, states_eq]; exact (hY v).1)
    (by intro l hl; have := F.ospfLinks; simp only [Fin.getElem_fin] at this
        simp [Array.isEmpty_iff.mp this] at hl)
    (by intro l hl; have := F.isisLinks; simp only [Fin.getElem_fin] at this
        simp [Array.isEmpty_iff.mp this] at hl)
  rw [hmain] at hy
  have hy' := mem_mainRib hy
  rcases Array.mem_append.mp hy' with hy' | hy'
  · exact absurd hin (hout y hy')
  · have := (Array.mem_filter.mp hy').1
    rw [hp] at this
    simpa [exposed, hmp] using this

/-- **The CB-edge**: over a link from `u` to `v` one step further from `edge0_0`, once `u`
selects a shortest route and the addresses of `v`'s neighbors resolve, `v` selects a shortest
route too. -/
theorem sel_edge_update (v u : Fin network.size) (l : BgpLink)
    (hl : l ∈ network.routers[v].bgpLinks) (hu : l.sender = u.val)
    (hd : dist v.val = dist u.val + 1) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) (hsu : Sel u (Y u)) (hres : Res v (Y v)) :
    Sel v (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y
  rw [heq]
  have F := facts v
  obtain ⟨p, hp, hmp, _, _⟩ := F.bgp
  obtain ⟨cands, hcands, hsel⟩ := bgp_of_step hst hp
  have hv12 : v.val ≠ 12 := fun h => by rw [h, dist_12] at hd; omega
  have hdv1 : 1 ≤ dist v.val := by omega
  have hdv4 := dist_le v.val
  have hd' : dist v.val = dist l.sender + 1 := by rw [hu]; exact hd
  have hYu : network.states Y l.sender = Y u := by rw [hu]; exact states_eq Y u
  -- Every candidate is in `v`'s interface, and shortest if it came from `u`.
  have hfit := cands_fit v Y hY hp hcands
    (fun w => if w = l.sender then Short (dist w) else Iface (dist w))
    (fun z => Iface (dist v) z ∧
      ((z.bgp.getD {}).receivedFrom = .ip l.session.remoteIp → Short (dist v) z))
    (fun y h12 _ => absurd h12 hv12)
    (fun l' hl' => by
      by_cases hs : l'.sender = l.sender
      · simp only [hs, ↓reduceIte]
        rw [hYu, hu]
        exact fun y hy => hsu.2 y (Array.mem_append_left _ hy)
      · simp only [hs, ↓reduceIte]
        exact (Every.ofKeepsP (nbr_inv Y hY hl')).1)
    (fun l' hl' => by
      by_cases hs : l'.sender = l.sender
      · simp only [hs, ↓reduceIte]
        rw [hYu, hu]
        exact fun y hy => hsu.2 y (Array.mem_append_right _ hy)
      · simp only [hs, ↓reduceIte]
        exact (Every.ofKeepsP (nbr_inv Y hY hl')).2.2.1)
    (fun l' hl' x hx hn => by
      -- What `edge0_0` exports of its connected route.
      have hmain : x.isBgpRoute = false → Iface (dist l'.sender) x → x.generated = false ∧
          Triple (transferMain (configAt snapshot l'.sender) (configAt snapshot v) l'.session x) True
            (fun o => ∀ z, o = some z → Iface (dist v) z ∧
              ((z.bgp.getD {}).receivedFrom = .ip l.session.remoteIp → Short (dist v) z))
            (fun _ => True) := by
        intro hnb hxi
        by_cases h12 : l'.sender = 12
        · rw [h12, dist_12] at hxi
          rcases hxi with hc | hc
          · exact ⟨hc.2.2, triple_mono (vc_main hl' h12 hn hc)
              fun o h z hz => ⟨(h z hz).1.1, fun _ => (h z hz).1⟩⟩
          · rw [own_bgp hc] at hnb; cases hnb
        · rw [iface_bgp (dist_pos h12) hxi] at hnb; cases hnb
      by_cases hs : l'.sender = l.sender
      · simp only [hs, ↓reduceIte] at hx
        have hip : l'.session.remoteIp = l.session.remoteIp := (F.ips l' hl' l hl).mp hs
        refine ⟨?_, fun hnb => hmain hnb (hs ▸ hx.1)⟩
        by_cases hb : x.bgp = none
        · exact triple_bgp_none hb
        · exact triple_weaken (vc_deliver hl' (hs ▸ hd') hn (pre1_of (hs ▸ hx) hb))
            fun z h => ⟨h.1.1, fun _ => h.1⟩
      · simp only [hs, ↓reduceIte] at hx
        refine ⟨?_, fun hnb => hmain hnb hx⟩
        by_cases hb : x.bgp = none
        · exact triple_bgp_none hb
        · refine triple_mono (vc_inv hl' hn (pre0_of hx hb)) fun o h z hz => ⟨(h z hz).1, ?_⟩
          intro hrf
          rw [(h z hz).2.2] at hrf
          injection hrf with hrf
          exact absurd ((F.ips l' hl' l hl).mpr hrf) hs)
  -- `u` sends its selected route, and `v` takes it.
  obtain ⟨r0, hr0, hr0n, hr0b⟩ := hsu.1
  have hr0s : Short (dist u) r0 := hsu.2 r0 (Array.mem_append_right _ hr0) (inBlock_iff.mpr hr0n)
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [getElem?_pos network.routers l.sender (link_facts hl).1]
    simp [hu]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have ht := vc_deliver hl hd' hr0n (pre1_of (hu ▸ hr0s) hr0b)
  obtain ⟨e, he, z, hz, hzS, hzrf, hznh⟩ := through_of_triple ht
  have Fu := facts u
  obtain ⟨pu, hpu, _, _, _⟩ := Fu.bgp
  have hex : e ∈ xs := by
    rw [hYu] at hxs
    refine exports_mem_adv hxs hpu (link_facts hl).2.2.1 (link_facts hl).2.2.2.1 hr0 ?_
    rw [cfg_eq u, ← hu]
    exact he
  have hz' : Bgp.importRoute network.routers[v].config l.session e = .ok (some z) := by
    rw [cfg_eq v]; exact hz
  have hzres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [hres l hl]
  obtain ⟨y, hy, hky⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hex z hz' hzres
  have hzn : z.network = FatTree.dst := by
    rw [(importRoute_network hz').1, (exportRoute_network he).1, hr0n]
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hky
    simp only [sourceKey] at this
    rw [this, hzn]
  have hyS : Short (dist v) y := by
    refine (hfit y hy (inBlock_iff.mpr hyn)).2 ?_
    have := congrArg (fun k => k.2.1) hky
    simp only [sourceKey] at this
    obtain ⟨D, hD⟩ : ∃ D, dist v.val = D + 1 := ⟨dist v.val - 1, by omega⟩
    have hzi := hzS.1
    rw [hD] at hzi
    obtain ⟨_, _, a, ha, _⟩ := hzi
    rw [ha] at this hzrf
    simp only [Option.getD_some] at hzrf
    cases hyb : y.bgp with
    | none => rw [hyb] at this; cases this
    | some b =>
      rw [hyb] at this
      simp only [Option.map_some, Option.some.injEq] at this
      simp [this, hzrf]
  -- The selection: a shortest route beats every other.
  have hall := selectBgp_dominant_of (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (p := FatTree.dst) (C := Iface (dist v)) (S := Short (dist v))
    (fun c hc hn => (hfit c hc (inBlock_iff.mpr hn)).1) (fun c hc => iface_local hdv1 hc)
    ⟨y, hy, hyn, hyS⟩ (dominates (dist v) hdv1 hdv4)
  have hbest : ∀ b ∈ st.bgpBest, b.network = FatTree.dst → Short (dist v) b := by
    intro b hb hbn
    rw [hsel] at hb
    exact hall b hb hbn
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hsel] at hb
  refine ⟨⟨b, hb, hbn.trans hyn, ?_⟩, ?_⟩
  · obtain ⟨D, hD⟩ : ∃ D, dist v.val = D + 1 := ⟨dist v.val - 1, by omega⟩
    have hbi := (hbest b hb (hbn.trans hyn)).1
    rw [hD] at hbi
    obtain ⟨_, _, a, ha, _⟩ := hbi
    rw [ha]; simp
  · intro x hx hin
    rcases Array.mem_append.mp hx with hx | hx
    · exact hbest x (main_sub_best v hv12 Y hY hst hx hin) (inBlock_iff.mp hin)
    · exact hbest x hx (inBlock_iff.mp hin)

end FatTree.Plain.K4.Sol
