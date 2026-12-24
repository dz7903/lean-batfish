import experiments.fattree.runs.trial.Inv

/-!
# The CB-roots: the main RIB resolves the links, and `edge0_0` selects its own route
-/

namespace FatTree.Plain.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree Std.WP

attribute [local irreducible] FatTree.Plain.K20.network

/-! ## Converged predicates -/

/-- The main RIB resolves the address of every BGP neighbor, and at `edge0_0` holds the
connected route for the destination. -/
def QBase (v : Fin network.size) (x : RouterState) : Prop :=
  (∀ l ∈ (R v).bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (v.val = o → ∃ y ∈ x.main, y.network = dst ∧ y.protocol = .connected ∧ y.bgp = none ∧
     y.generated = false ∧ y.metric = 0 ∧ y.tag = -1 ∧
     y.nextHop = .iface "GigabitEthernet1/0" none)

/-- The router selects a shortest path for the destination: at `edge0_0` its own route;
elsewhere an active best path, and every route it holds for the destination in its main RIB
and best paths is a shortest path. -/
def QSel (v : Fin network.size) (x : RouterState) : Prop :=
  if v.val = o then ∃ r ∈ x.bgpBest, r.network = dst ∧ Orig r
  else (∃ r ∈ x.bgpBest, r.network = dst ∧ (Rib.ofRoutes x.main).isActive r = true) ∧
    ∀ r ∈ x.main ++ x.bgpBest, r.network = dst → SelD (dist v.val) r

/-! ## Arrays -/

/-- A fold that keeps, for every route it saw and every route it started from, a route of the
same prefix. -/
theorem fold_cover (f : Array Route → Route → Array Route)
    (hf : ∀ acc r, (∃ y ∈ f acc r, y.network = r.network) ∧
      ∀ z ∈ acc, ∃ y ∈ f acc r, y.network = z.network) :
    ∀ (l : List Route) (acc : Array Route) (x : Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) → ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc x h; simpa using h
  | cons a as ih =>
    intro acc x h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ((hf acc x).1)
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := (hf acc a).2 y hy
      exact Or.inr ⟨y', hy', hn.trans hyx⟩

theorem localBest_cover {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine fold_cover _ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc r
  dsimp only
  split
  · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hnet : acc[i].network = r.network := hpi.1
    have hget : acc[i]! = acc[i] := getElem!_pos acc i hlt
    split
    · refine ⟨⟨r, ?_, rfl⟩, fun z hz => ?_⟩
      · rw [Array.set!_eq_setIfInBounds]
        exact Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        rw [Array.set!_eq_setIfInBounds]
        by_cases hij : i = j
        · subst hij
          exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, by simp [hlt], by simp⟩, hnet.symm⟩
        · exact ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simp [hj],
            Array.getElem_setIfInBounds_ne hj hij⟩, rfl⟩
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hnet⟩, fun z hz => ⟨z, hz, rfl⟩⟩

/-! ## The main RIB after an update -/

/-- The only routes of distance 0 in the main RIB are base routes. -/
theorem main_admin0 (v : Fin network.size) (Y : Fin network.size → RouterState) {st : RouterState}
    (h : (R v).step network.routers (network.states Y) #[] = .ok st) :
    ∀ y ∈ st.main, y.admin = 0 → y ∈ (R v).base := by
  have F := rf v
  obtain ⟨p, cands, hp, -, hc, hsel, hmain⟩ := step_facts v Y h
  obtain ⟨p', hp', hagg, -⟩ := F.bgp
  rw [hp] at hp'; cases hp'
  intro y hy h0
  rw [hmain] at hy
  have hy := mem_mainRib hy
  rcases Array.mem_append.mp hy with hy | hy
  · exact hy
  · obtain ⟨hyb, hnr⟩ := Array.mem_filter.mp hy
    have hyb' : y ∈ (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
      rw [← hsel]; exact hyb
    have hyc := mem_selectBgp (Or.inr hyb')
    have := bgpCandidates_admin hc F.keepsAdmin F.ann hagg (m := 1)
      (by intro e he; rw [F.ext] at he; simp at he) (fun l hl => (lf v hl).admin) y hyc
      (by simpa using hnr)
    omega

/-- A base route of distance 0 has a route of its prefix of distance 0 in the main RIB. -/
theorem main_has (v : Fin network.size) (Y : Fin network.size → RouterState) {st : RouterState}
    (h : (R v).step network.routers (network.states Y) #[] = .ok st) {c : Route}
    (hc : c ∈ (R v).base) (hnr : c.nonRouting = false) (ha : c.admin = 0) (hm : c.metric = 0) :
    ∃ y ∈ st.main, y.network = c.network ∧ y.admin = 0 := by
  obtain ⟨p, cands, hp, -, -, -, hmain⟩ := step_facts v Y h
  rw [hmain]
  have hc' : c ∈ ((R v).base ++ st.bgpBest.filter (!·.nonRouting)).filter (!·.nonRouting) :=
    Array.mem_filter.mpr ⟨Array.mem_append_left _ hc, by simp [hnr]⟩
  obtain ⟨y, hy, hyn, hpref⟩ := bestBy_least (key := Rib.mainPreference) hc'
  refine ⟨y, hy, hyn, ?_⟩
  simp only [Rib.mainPreference, ha, hm, Rib.morePreferred, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, Bool.and_eq_false_imp, beq_iff_eq] at hpref
  omega

/-- **CB-root**: after any update, the main RIB resolves the neighbors' addresses. -/
theorem base_root (v : Fin network.size) (Y : Fin network.size → RouterState) :
    QBase v (network.system.update v Y #[]) := by
  have F := rf v
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  obtain ⟨p, cands, hp, -, -, -, hmain⟩ := step_facts v Y hst
  refine ⟨fun l hl => ?_, fun ho => ?_⟩
  · obtain ⟨c, hc, hnet, hnr, ha, hm⟩ := (lf v hl).conn
    obtain ⟨y, hy, hyn, hya⟩ := main_has v Y hst hc hnr ha hm
    have hyb := main_admin0 v Y hst y hy hya
    have hf := F.baseFwd y hyb hya
    rw [hmain] at hy ⊢
    exact resolvable_mainRib hy hf c.network.len.isLt (by rw [hyn]; exact hnet)
  · obtain ⟨c, hc, hcn, ha, hm, hnr⟩ := F.baseO ho
    obtain ⟨y, hy, hyn, hya⟩ := main_has v Y hst hc hnr ha hm
    have hyb := main_admin0 v Y hst y hy hya
    obtain ⟨-, h1, h2, h3, h4, h5, -, -, h6⟩ := F.baseDst y hyb (hyn.trans hcn)
    exact ⟨y, hy, hyn.trans hcn, h1, h2, h3, h4, h5, h6⟩


/-! ## `edge0_0` selects its own route -/

/-- What a neighbor sends of a route of its interface satisfies `Q`, when the postcondition of
kind `0` implies it. -/
theorem send_fits_q (v : Fin network.size) {l : BgpLink} (hl : l ∈ (R v).bgpLinks)
    (Q : Route → Prop)
    (hQ : ∀ z, (if dist v.val = 0 then False else
      IfaceD (dist v.val) z ∧ z.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp)) → Q z)
    (x : Route) (hx : P l.sender x) (hin : InBlock block x) :
    SendFitsP block Q (R ⟨l.sender, (lf v hl).lt⟩) l.session.reverse (R v).config l.session x := by
  have hxn := dst_of_inBlock hin
  rw [cfg_eq v]
  refine sendFitsP_of_main (cfg_eq ⟨l.sender, (lf v hl).lt⟩) ?_ ?_
  · by_cases hb : x.bgp = none
    · exact triple_bgp_none hb
    · exact triple_mono (vc0 hl x hxn (pre_of_iface hx hb)) fun o h z hz => hQ z (h z hz)
  · intro hnb
    have hg := iface_generated hx
    refine ⟨hg, ?_⟩
    unfold P Iface at hx
    split at hx
    · rename_i h0
      exact triple_mono (vc3 hl h0 x hxn hg) fun o h z hz => hQ z (h z hz)
    · rw [ifaceD_isBgp hx] at hnb; cases hnb

theorem find_o : ((configAt snapshot o).routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by native_decide

/-- At `edge0_0`, redistribution originates routes. -/
theorem origination_o (v : Fin network.size) (hvo : v.val = o) : ∀ p, (R v).bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination (R v).config p →
    ∀ pol, name.bind (R v).config.routingPolicies.find? = some pol →
    ∀ x, P v.val x → InBlock block x →
      FitsOptP block Orig (Bgp.redistribute (R v).config p pol mech x) := by
  have F := rf v
  intro p hp name mech hnm pol hpol x hx hin y hy hyin
  by_cases hbgp : x.isBgpRoute = true
  · rw [redistribute_bgp hbgp] at hy; cases hy
  · unfold P Iface at hx
    rw [if_pos (F.dist0.mpr hvo)] at hx
    rcases hx with ⟨hb, hg⟩ | horig
    · obtain ⟨vv, hvv⟩ := v
      simp only at hvo
      subst hvo
      rw [bgp_o hvv] at hp
      cases hp
      unfold bgpOrigination at hnm
      rw [F.exportRib] at hnm
      rw [cfg_eq] at hpol hy
      simp only [↓reduceIte, p0_policies, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff,
        or_false] at hnm
      rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Option.bind_some] at hpol
        exact of_triple (vcOrig pol hpol x (dst_of_inBlock hin) hb hg) hy y rfl
      · simp at hpol
    · rw [orig_isBgp horig] at hbgp; exact absurd rfl hbgp

/-- **CB-root**: once its main RIB holds its connected route, `edge0_0` selects the route it
originates. -/
theorem sel_root_o (v : Fin network.size) (hvo : v.val = o) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) (hb : QBase v (Y v)) : QSel v (network.system.update v Y #[]) := by
  have F := rf v
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  obtain ⟨p, cands, hp, -, hc, hsel, -⟩ := step_facts v Y hst
  unfold QSel
  rw [if_pos hvo]
  obtain ⟨p', hp', hagg, -⟩ := F.bgp
  rw [hp] at hp'; cases hp'
  -- Every candidate is an originated route.
  have hfit : Every (FitsP block Orig) cands :=
    bgpCandidates_fits (Pold := P v.val) (Pk := P) (M := fun _ _ => False) hc
      (by rw [F.ann]; simp) (by rw [hagg]; simp) (origination_o v hvo p hp)
      (by intro ip s hs; rw [F.ext] at hs; simp at hs) (fun l hl k hk => (lf v hl).addp)
      (fun l hl k hk => by rw [(lf v hl).gen]; simp)
      (fun l hl k hk x hx hin => by
        rw [sender_eq hl hk]
        exact send_fits_q v hl Orig (fun z h => by rw [if_pos (F.dist0.mpr hvo)] at h; exact h.elim)
          x hx hin)
      (Every.ofKeepsP (hY v)).1 (by simp)
      (fun l _ => (Every.ofKeepsP (states_inv hY l.sender)).1)
      (fun l _ => (Every.ofKeepsP (states_inv hY l.sender)).2.2.1)
  -- Some candidate is for the destination: the route originated from the connected route.
  obtain ⟨y, hy, hyn, hyp, hyb, hyg, hym, hyt, hynh⟩ := hb.2 hvo
  obtain ⟨vv, hvv⟩ := v
  simp only at hvo
  subst hvo
  rw [bgp_o hvv] at hp
  cases hp
  have hc2 := hc
  unfold Router.bgpCandidates at hc2
  obtain ⟨originated, horig, hc2⟩ := bind_ok hc2
  obtain ⟨announced, -, hc2⟩ := bind_ok hc2
  obtain ⟨received, -, hc2⟩ := bind_ok hc2
  obtain ⟨external, -, hc2⟩ := bind_ok hc2
  obtain ⟨aggs, -, hc2⟩ := bind_ok hc2
  simp only [pure, Except.pure, Except.ok.injEq] at hc2
  have hpolmem : (p0.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if (R ⟨o, hvv⟩).config.exportBgpFromBgpRib then
        [(p0.redistributionPolicy, OriginMechanism.redistribute),
         (p0.independentNetworkPolicy, OriginMechanism.network)]
      else [(p0.redistributionPolicy, OriginMechanism.redistribute)]) := by
    rw [F.exportRib]; simp
  obtain ⟨zs, hzs0⟩ := collect_each horig hpolmem
  have hzs := hzs0
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp find_o
  simp only [p0_policies.1, Option.bind_some, cfg_eq, hpol] at hzs
  obtain ⟨ws, hws⟩ := collect_each hzs (Array.mem_toList_iff.mpr hy)
  have ht := vcOrigSome pol hpol y hyn hyb hyg hyp hym hyt hynh
  obtain ⟨o1, ho1⟩ : ∃ o1, Bgp.redistribute (configAt snapshot o) p0 pol .redistribute y = .ok o1 := by
    cases hr : Bgp.redistribute (configAt snapshot o) p0 pol .redistribute y with
    | ok o1 => exact ⟨o1, rfl⟩
    | error e => simp [hr, bind, Except.bind] at hws
  obtain ⟨z, rfl, hz⟩ := of_triple ht ho1
  have hzw : z ∈ ws := by
    simp [ho1, bind, Except.bind, pure, Except.pure] at hws
    rw [← hws]; simp
  have hzo : z ∈ originated := by
    exact collect_mem horig hpolmem hzs0 (collect_mem hzs (Array.mem_toList_iff.mpr hy) hws hzw)
  have hzn : z.network = dst := by rw [LeanBatfish.Reasoning.redistribute_network ho1, hyn]
  obtain ⟨y1, hy1, hy1n⟩ := localBest_cover (p := p0) hzo
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
    (Array.mem_append_left aggs (Array.mem_append_left _ hy1) :
      y1 ∈ localBest p0 originated ++ _ ++ aggs)
  rw [hc2] at hy2
  have hy2n : y2.network = dst := by
    have := congrArg Prod.fst hy2k
    simp only [sourceKey] at this
    rw [this, hy1n, hzn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p0)
    (main := Rib.ofRoutes (Y ⟨o, hvv⟩).main) (old := (Y ⟨o, hvv⟩).bgp) hy2
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p0) (Rib.ofRoutes (Y ⟨o, hvv⟩).main)
      (Y ⟨o, hvv⟩).bgp cands).2 := by rw [← hsel]
  refine ⟨b, hbest ▸ hb, hbn.trans hy2n, ?_⟩
  exact hfit b (mem_selectBgp (Or.inr hb)) (by simp [InBlock, block, hbn, hy2n])

end FatTree.Plain.K20.Trial
