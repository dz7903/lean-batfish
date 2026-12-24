import experiments.fattree.runs.trial.Edge

/-!
# The CB-roots: the neighbors' addresses resolve; the origin's connected route; the origin's
own route for the destination
-/

namespace FatTree.Irregular.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

/-! ## `localBest` keeps a route of each prefix -/

theorem setIfInBounds_mem {xs : Array Route} {i : Nat} {r w : Route} (hi : i < xs.size)
    (hw : w ∈ xs) (hnet : xs[i].network = r.network) :
    ∃ w' ∈ xs.setIfInBounds i r, w'.network = w.network := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
  by_cases hij : i = j
  · subst hij
    exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩, hnet.symm⟩
  · exact ⟨xs[j], Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp [hj, hij]⟩, rfl⟩

theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    let mech := (r.bgp.map (·.originMechanism)).getD .learned
    let acc' := match acc.findIdx? (fun o => o.network == r.network &&
        (o.bgp.map (·.originMechanism)).getD .learned == mech) with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    (∀ w ∈ acc, ∃ w' ∈ acc', w'.network = w.network) ∧ ∃ w' ∈ acc', w'.network = r.network := by
  intro mech acc'
  simp only [acc']
  split
  · exact ⟨fun w hw => ⟨w, Array.mem_push_of_mem _ hw, rfl⟩, r, Array.mem_push_self, rfl⟩
  · rename_i i hi
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hget : acc[i]! = acc[i] := by simp [getElem!_pos acc i hlt]
    split
    · simp only [Array.set!_eq_setIfInBounds]
      refine ⟨fun w hw => setIfInBounds_mem hlt hw hp.1, r,
        Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩, rfl⟩
    · exact ⟨fun w hw => ⟨w, hw, rfl⟩, acc[i], Array.getElem_mem hlt, hp.1⟩

theorem foldl_localBest (p : BgpProcess) : ∀ (l : List Route) (acc : Array Route),
    (∀ w ∈ acc, ∃ w' ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? (fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech) with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
      w'.network = w.network) ∧
    ∀ r ∈ l, ∃ w' ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? (fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech) with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
      w'.network = r.network
  | [], acc => ⟨fun w hw => ⟨w, hw, rfl⟩, fun r hr => by simp at hr⟩
  | r :: l, acc => by
    obtain ⟨h1, h2⟩ := localBest_step p acc r
    obtain ⟨ih1, ih2⟩ := foldl_localBest p l _
    refine ⟨fun w hw => ?_, fun r' hr' => ?_⟩
    · obtain ⟨w', hw', hn⟩ := h1 w hw
      obtain ⟨w'', hw'', hn'⟩ := ih1 w' hw'
      exact ⟨w'', hw'', hn'.trans hn⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · obtain ⟨w', hw', hn⟩ := h2
        obtain ⟨w'', hw'', hn'⟩ := ih1 w' hw'
        exact ⟨w'', hw'', hn'.trans hn⟩
      · exact ih2 r' hr'

theorem localBest_nonempty (p : BgpProcess) {rs : Array Route} {r : Route} (hr : r ∈ rs) :
    ∃ w ∈ localBest p rs, w.network = r.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  exact (foldl_localBest p rs.toList #[]).2 r (Array.mem_toList_iff.mpr hr)


/-! ## The origin's candidates -/

theorem origin_cand {r : Router} {p : BgpProcess} {X : Nat → RouterState} {old : RouterState}
    {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates network.routers p X old oldMain input = .ok cands)
    (hexp : r.config.exportBgpFromBgpRib = true) {name : String}
    (hname : p.redistributionPolicy = some name) {pol : RoutingPolicy}
    (hpol : r.config.routingPolicies.find? name = some pol) {x : Route} (hx : x ∈ old.main)
    {z : Route} (hz : Bgp.redistribute r.config p pol .redistribute x = .ok (some z)) :
    ∃ c ∈ cands, c.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simp [hexp]
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs' := hzs
  simp only [hname, Option.bind_some, hpol] at hzs'
  have hzin : z ∈ originated := by
    refine collect_mem horig hmem hzs ?_
    refine collect_mem hzs' (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx) ?_ (by simp)
    simp [hz, bind, Except.bind, pure, Except.pure]
  obtain ⟨w, hw, hwn⟩ := localBest_nonempty p hzin
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (rs := localBest p originated ++ (announced ++ received ++ external).filter (fun x =>
      match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (x := w) (by simp [hw])
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hck
  simp only [sourceKey] at this
  rw [this, hwn]

theorem origin_pol : ∃ pol, (configAt snapshot originIdx).routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~" = some pol := by
  have : ((configAt snapshot originIdx).routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by native_decide
  exact Option.isSome_iff_exists.mp this

theorem origination_out (i : Fin network.size) (hi : i.val = originIdx) (p : BgpProcess)
    (hp : network.routers[i].bgp = some p) :
    ∀ name mech, (name, mech) ∈ bgpOrigination network.routers[i].config p →
    ∀ pol, name.bind network.routers[i].config.routingPolicies.find? = some pol →
    ∀ x, P i x → InBlock blk x →
      FitsOptP blk OriginOut (Bgp.redistribute network.routers[i].config p pol mech x) := by
  intro name mech hnm pol hpol x hx hin
  have ho : clsOf i = .o := (cls_o_iff i).mpr hi
  by_cases hb : InB (clsOf i) x
  · rw [redistribute_bgpRoute (isBgp_of_inB hb)]
    intro y hy; cases hy
  · have hx' : x.bgp = none ∧ x.generated = false := by
      unfold P at hx; rw [ho] at hx hb; simp only [Iface] at hx
      exact hx.resolve_right hb
    obtain ⟨hnp, hrp⟩ := origin_bgp i hi p hp
    have hexp := (ok_parts i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hrp, cfg_eq i] at hpol
      simp only [Option.bind_some] at hpol
      rw [show (i : Nat) = originIdx from hi] at hpol
      have hnet : x.network = FatTree.dst := by simpa [blk, InBlock] using hin
      have ht := origin_redistribute p pol .redistribute hpol x hnet hx'.1 hx'.2
      intro y hy _
      rw [cfg_eq i, show (i : Nat) = originIdx from hi] at hy
      exact of_triple ht hy y rfl
    · rw [hnp] at hpol; simp at hpol

theorem mem_toOrigin (v : Fin network.size) (hvo : clsOf v = .o) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v.val, session := l.session
       label := ⟨clsOf l.sender, clsOf v⟩ } : LinkSpec Lbl) ∈ toOriginTable.links := by
  simp only [toOriginTable, List.mem_filter]
  exact ⟨mem_allLinks v hl, by simp [hvo]⟩

/-- Every candidate of the origin for the destination is its own route. -/
theorem origin_cands_fit (o : Fin network.size) (ho : o.val = originIdx) (Y : Fin network.size → RouterState)
    (hY : ∀ w : Fin network.size, KeepsBlockP blk (P w) (Y w)) (p : BgpProcess)
    (hp : network.routers[o].bgp = some p) {cands : Array Route}
    (h : network.routers[o].bgpCandidates network.routers p (network.states Y)
      (network.states Y network.routers[o].index)
      (Rib.ofRoutes (network.states Y network.routers[o].index).main) #[] = .ok cands) :
    Every (FitsP blk OriginOut) cands := by
  have hco : clsOf o = .o := (cls_o_iff o).mpr ho
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hann, hbgp, hext, -, hlinks⟩ := ok_parts o
  rw [hp] at hbgp
  simp only [Bool.and_eq_true] at hbgp
  rw [Array.all_eq_true'] at hlinks
  refine bgpCandidates_fits (Pold := P o) (Pk := P) (M := fun _ _ => False) h hann hbgp.1
    (origination_out o ho p hp) ?_ ?_ ?_ ?_ ?_ (by simp) ?_ ?_
  · intro ip s hs
    simp only [Array.isEmpty_iff] at hext
    rw [hext] at hs; simp at hs
  · intro l hl k _
    have := hlinks l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1.1.1
  · intro l hl k _
    have := hlinks l hl
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.2
  · intro l hl k hk x hx hin
    obtain ⟨hlt, hne⟩ := sender_lt o hl
    have hk' : network.routers[l.sender] = k := by
      rw [Array.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
    have hcu : k.config = configAt snapshot l.sender := hk' ▸ cfg_eq ⟨l.sender, hlt⟩
    have hso : clsOf l.sender ≠ .o := by
      intro h
      exact hne (((cls_o_iff ⟨l.sender, hlt⟩).mp h).trans ho.symm)
    have hb : InB (clsOf l.sender) x := inB_of_iface (v := ⟨l.sender, hlt⟩) hso hx
    have hnet : x.network = FatTree.dst := by simpa [blk, InBlock] using hin
    have hvc := toOrigin_vc _ (mem_toOrigin o hco hl) x (fun q hq => by
      simp only [toOriginTable, Option.some.injEq] at hq; rw [hnet, hq]) hb
    rw [cfg_eq o]
    refine sendFitsP_of_bgp hcu (isBgp_of_inB hb) (triple_mono hvc fun o h z hz => ?_)
    have h' : o = none := h
    rw [h'] at hz; cases hz
  · exact (Every.ofKeepsP (by rw [idx_eq]; exact states_keeps Y hY o)).1
  · exact fun l _ => (Every.ofKeepsP (states_keeps Y hY l.sender)).1
  · exact fun l _ => (Every.ofKeepsP (states_keeps Y hY l.sender)).2.2.1


/-! ## The roots -/

theorem root_conn (o : Fin network.size) (ho : o.val = originIdx) (Y : Fin network.size → RouterState)
    (x : Input) (hx : FatTree.Quiet network o x) : Conn (network.system.update o Y x) := by
  obtain ⟨st, hst, heq⟩ := upd o Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨y, hy, hn, ha, hm, hnr, hb, hg, hpr⟩ := origin_base o ho
  refine ⟨y, ?_, hn, hb, hg, hpr⟩
  rw [hmain]
  refine mem_mainRib_of_min ?_ hnr ha hm
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy))))

theorem root_sel (o : Fin network.size) (ho : o.val = originIdx) (Y : Fin network.size → RouterState)
    (x : Input) (hx : FatTree.Quiet network o x)
    (hY : ∀ w : Fin network.size, KeepsBlockP blk (P w) (Y w)) (hconn : Conn (Y o)) :
    Sel o (network.system.update o Y x) := by
  have hco : clsOf o = .o := (cls_o_iff o).mpr ho
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, hst, heq⟩ := upd o Y #[] hx
  rw [heq]
  obtain ⟨p, hp, -⟩ := bgp_some o
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc', hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨-, hrp⟩ := origin_bgp o ho p hp
  obtain ⟨pol, hpol⟩ := origin_pol
  obtain ⟨y0, hy0, hn0, hb0, hg0, hp0⟩ := hconn
  have ht := origin_redistribute_some p pol .redistribute hpol y0 hn0 hb0 hg0 hp0
  obtain ⟨res, hres, z, rfl, hz⟩ := of_triple_ok ht
  have hpol' : network.routers[o].config.routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~" = some pol := by
    rw [cfg_eq o, show (o : Nat) = originIdx from ho]; exact hpol
  have hres' : Bgp.redistribute network.routers[o].config p pol .redistribute y0 = .ok (some z) := by
    rw [cfg_eq o, show (o : Nat) = originIdx from ho]; exact hres
  have hy0' : y0 ∈ (network.states Y network.routers[o].index).main := by
    rw [idx_eq, states_fin]; exact hy0
  obtain ⟨c, hc, hcn⟩ := origin_cand hc' (ok_parts o).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrp hpol'
    hy0' hres'
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[o].index).main)
    (old := (network.states Y network.routers[o].index).bgp) hc
  have hbest := congrArg Prod.snd hsel
  simp only at hbest
  have hfit := origin_cands_fit o ho Y hY p hp hc' b (mem_selectBgp (Or.inr hb))
  have hbn' : b.network = FatTree.dst := by
    rw [hbn, hcn, Reasoning.redistribute_network hres', hn0]
  have hout := hfit (by simp [InBlock, blk, hbn'])
  rw [← hbest] at hb
  exact ⟨b, hb, hbn', hco ▸ hout.1, Or.inl ⟨hco, hout.2⟩⟩

end FatTree.Irregular.K20.Proof
