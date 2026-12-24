import experiments.fattree.runs.trial.Conn

/-!
# The root `sel` at `edge0_0`: it originates the destination
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
  LeanBatfish.Reasoning Std.WP

/-- One step of `localBest` keeps a route of each network it had, and one of the new route's. -/
theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    let f := fun (acc : Array Route) (r : Route) =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    (∀ w ∈ acc, ∃ w' ∈ f acc r, w'.network = w.network) ∧ ∃ w' ∈ f acc r, w'.network = r.network := by
  intro f
  simp only [f]
  split
  · exact ⟨fun w hw => ⟨w, Array.mem_push_of_mem _ hw, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := getElem!_pos acc i hlt
    split
    · rw [Array.set!_eq_setIfInBounds]
      have hlt' : i < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hlt
      have hr : r ∈ acc.setIfInBounds i r := by
        have := Array.getElem_mem hlt'
        rwa [Array.getElem_setIfInBounds_self hlt'] at this
      refine ⟨fun w hw => ?_, ⟨r, hr, rfl⟩⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
      by_cases hij : i = j
      · subst hij; exact ⟨r, hr, hpi.1.symm⟩
      · refine ⟨acc[j], ?_, rfl⟩
        have hj' : j < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hj
        rw [← Array.getElem_setIfInBounds_ne hj hij]
        exact Array.getElem_mem hj'
    · exact ⟨fun w hw => ⟨w, hw, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩

theorem localBest_network {p : BgpProcess} {rs : Array Route} {z : Route} (hz : z ∈ rs) :
    ∃ w ∈ localBest p rs, w.network = z.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have key : ∀ (l : List Route) (acc : Array Route) (S : Prefix → Prop),
      (∀ q, S q → ∃ w ∈ acc, w.network = q) →
      ∀ q, (S q ∨ ∃ z ∈ l, z.network = q) → ∃ w ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        w.network = q := by
    intro l
    induction l with
    | nil => intro acc S hS q hq; simp at hq; exact hS q hq
    | cons r l ih =>
      intro acc S hS q hq
      simp only [List.foldl_cons]
      refine ih _ (fun q => S q ∨ q = r.network) ?_ q ?_
      · intro q hq'
        obtain ⟨h1, h2⟩ := localBest_step p acc r
        rcases hq' with hq' | rfl
        · obtain ⟨w, hw, rfl⟩ := hS q hq'
          exact h1 w hw
        · exact h2
      · rcases hq with hq | ⟨z, hz, rfl⟩
        · exact Or.inl (Or.inl hq)
        · simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨z, hz, rfl⟩
  exact key rs.toList #[] (fun _ => False) (fun _ h => h.elim) z.network
    (Or.inr ⟨z, Array.mem_toList_iff.mpr hz, rfl⟩)

/-- What `selectBgp` selects is a candidate. -/
theorem best_mem_cands {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {b : Route}
    (hb : b ∈ (selectBgp st main old cands).2) : b ∈ cands := by
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 b hb
  exact (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).1

/-- A route the router originates from its main RIB gives a candidate for its network. -/
theorem originated_cand {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hexp : r.config.exportBgpFromBgpRib = true) {name : Option String}
    (hnm : (name, OriginMechanism.redistribute) ∈
      [(p.redistributionPolicy, OriginMechanism.redistribute),
       (p.independentNetworkPolicy, OriginMechanism.network)])
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol .redistribute x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp only [hexp, ↓reduceIte] at horig
  obtain ⟨zs, hzs⟩ := collect_each horig hnm
  have hzo : z ∈ originated := by
    refine collect_mem horig hnm hzs ?_
    simp only [] at hzs
    split at hzs
    · rename_i hn; rw [hn] at hpol; cases hpol
    · rename_i pol' hp'
      rw [hp'] at hpol; cases hpol
      exact collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[z])
        (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨w, hw, hwn⟩ := localBest_network (p := p) hzo
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hw))
  exact ⟨y, hy, (congrArg Prod.fst hyk).trans hwn⟩


theorem redist12_some : (NameMap.find? (configAt snapshot 12).routingPolicies
    "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by native_decide

/-- Redistribution at `edge0_0` gives routes with BGP attributes of its interface. -/
theorem origination_fitsB (name : Option String) (mech : OriginMechanism)
    (hnm : (name, mech) ∈ bgpOrigination network.routers[i12].config proc12) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[i12].config.routingPolicies.find? = some pol) (x : Route)
    (hx : Iface 0 x) (hin : InBlock blk x) :
    FitsOptP blk (IfaceBgp 0) (Bgp.redistribute network.routers[i12].config proc12 pol mech x) := by
  rcases hx with ⟨_, hb, _⟩ | hx
  · simp only [bgpOrigination, export_ok i12, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [proc12_redist.1] at hpol
      rw [config_eq] at hpol ⊢
      have ht := orig_keeps proc12 proc12_fields.1 proc12_fields.2 pol (by simpa [i12] using hpol)
        x (net_of_inBlock hin) hb
      intro y hy _
      exact of_triple ht hy y rfl
    · rw [proc12_redist.2] at hpol
      cases hpol
  · intro y hy
    rw [redistribute_bgp (isBgp_of_ifaceBgp hx)] at hy
    cases hy

theorem sel_root' (Y : Fin n → RouterState) (x : Input) (hx : Open network i12 x)
    (hY : ∀ w, KeepsBlockP blk (Iface (role w.val)) (Y w))
    (hown : ∃ c ∈ (Y i12).main, c.network = FatTree.dst ∧ c.bgp = none ∧
      c.protocol = .connected ∧ c.generated = false) :
    ∃ r ∈ (network.system.update i12 Y x).bgpBest, r.network = FatTree.dst ∧ IfaceBgp 0 r := by
  obtain ⟨c, hc, hcn, hcb, hcp, _⟩ := hown
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok i12 Y x (open_nextHop hx)
  rw [hup]
  obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands proc12_eq hbgpStep
  have hidx : network.routers[i12].index = i12.val := index_eq i12
  have hold : network.states Y network.routers[i12].index = Y i12 := by rw [hidx, states_eq]
  -- The connected route is redistributed.
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp redist12_some
  have ht := orig_delivers proc12 proc12_fields.1 proc12_fields.2 pol hpol c hcn hcb hcp
  obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok ht
  have hpol' : proc12.redistributionPolicy.bind network.routers[i12].config.routingPolicies.find?
      = some pol := by
    rw [proc12_redist.1, config_eq]; simpa [i12] using hpol
  have ho' : Bgp.redistribute network.routers[i12].config proc12 pol .redistribute c =
      .ok (some z) := by rw [config_eq]; simpa [i12] using ho
  obtain ⟨y, hy, hyn⟩ := originated_cand hcands (export_ok i12) (by simp) hpol'
    (by rw [hold]; exact hc) ho'
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings proc12)
    (main := Rib.ofRoutes (network.states Y network.routers[i12].index).main)
    (old := (network.states Y network.routers[i12].index).bgp) hy
  have hbest : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  have hbnet : b.network = FatTree.dst := by rw [hbn, hyn, redistribute_network ho', hcn]
  refine ⟨b, hbest, hbnet, ?_⟩
  -- Every candidate has BGP attributes of the interface.
  have hfits := bgpCandidates_fits (block := blk) (Q := IfaceBgp 0) (Pold := Iface 0) (Pk := P)
    (M := fun _ _ => True) hcands (ann_ok i12) (bgp_some i12 |>.elim fun q hq => by
      rw [proc12_eq] at hq; obtain ⟨hq1, hq2⟩ := hq; cases hq1; exact hq2)
    (fun name mech hnm pol hpol x hx hin => origination_fitsB name mech hnm pol hpol x hx hin)
    (fun ip s hs x _ hin => by
      have hrej := Array.all_eq_true'.mp (ext_ok i12) (ip, s) hs
      intro y hy
      exact absurd hy (import_none_of_rejects hrej (net_of_inBlock hin)))
    (fun l hl k _ => by
      have := Array.all_eq_true'.mp (links_ok i12) l hl
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.1)
    (fun l hl k _ => by
      have := Array.all_eq_true'.mp (links_ok i12) l hl
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.2)
    (fun l hl k hk x hx hin => send_fitsB i12 hl hk x hx hin)
    (by rw [hold]; exact (Every.ofKeepsP (hY i12)).1)
    (fun _ _ _ => trivial)
    (fun l hl => by
      have hlt := sender_lt i12 l hl
      rw [show l.sender = (⟨l.sender, hlt⟩ : Fin n).val from rfl, states_eq]
      exact (Every.ofKeepsP (hY _)).1)
    (fun l hl => by
      have hlt := sender_lt i12 l hl
      rw [show l.sender = (⟨l.sender, hlt⟩ : Fin n).val from rfl, states_eq]
      exact (Every.ofKeepsP (hY _)).2.2.1)
  exact hfits b (best_mem_cands hb) (by show blk b.network = true; rw [hbnet]; simp [blk])

end FatTree.Open.K4.Trial
